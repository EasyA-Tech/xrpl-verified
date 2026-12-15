import CommonFlight
import Signing

/-! Return and bit effects of checkValidity at one transaction ID.
    A caller supplies the fresh cryptographic and local results. -/
namespace XRPL.FlightValidity
open CommonFlight

structure Observation where
  cleanup34 : Bool := false
  counterparty : Bool := false
  sigBad : Bool := false
  sigGood : Bool := false
  oldBad : Bool := false
  oldGood : Bool := false
  localBad : Bool := false
  localGood : Bool := false
  signatureOK : Bool := false
  localOK : Bool := false
  deriving Repr

def old (tx : Tx) (o : Observation) : Bool :=
  !o.cleanup34 && (tx.sponsorSig.isSome || o.counterparty)

def cached (bad good : Bool) : Option Bool :=
  if bad then some false else if good then some true else none

def project (o : Observation) : Signing.Cache
  | true => cached o.oldBad o.oldGood
  | false => cached o.sigBad o.sigGood

def writeSig (o : Observation) (prior ok : Bool) : Observation :=
  if prior then
    if ok then {o with oldGood := true} else {o with oldBad := true}
  else if ok then {o with sigGood := true} else {o with sigBad := true}

def localCheck (o : Observation) : Validity × Observation :=
  if o.localBad then (.sigGoodOnly, o)
  else if o.localGood then (.valid, o)
  else if o.localOK then (.valid, {o with localGood := true})
  else (.sigGoodOnly, {o with localBad := true})

def evaluate (tx : Tx) (o : Observation) : Validity × Observation :=
  if inner tx.flags then (.sigBad, {o with sigBad := true})
  else match project o (old tx o) with
    | some false => (.sigBad,o)
    | some true => localCheck o
    | none =>
      if o.signatureOK then localCheck (writeSig o (old tx o) true)
      else (.sigBad,writeSig o (old tx o) false)

def check (tx : Tx) (o : Observation) : Validity := (evaluate tx o).1

def pass (prior : Option Bool) (fresh : Bool) := prior.getD fresh


theorem pass_iff (bad good fresh : Bool) :
    pass (cached bad good) fresh = true ↔ bad = false ∧ (good = true ∨ fresh = true) := by
  cases bad <;> cases good <;> simp [pass,cached]

theorem local_behavior (o : Observation) :
    (localCheck o).1 ≠ .sigBad ∧
    ((localCheck o).1 = .valid ↔ o.localBad = false ∧ (o.localGood = true ∨ o.localOK = true)) ∧
    project (localCheck o).2 = project o := by
  cases a : o.localBad <;> cases b : o.localGood <;> cases c : o.localOK <;>
    simp [localCheck,a,b,c] <;> funext s <;> cases s <;> rfl

theorem stored (o : Observation) (slot b s : Bool) (miss : project o slot = none) :
    project (writeSig o slot b) s = if s = slot then some b else project o s := by
  cases slot <;> cases b <;> cases s <;>
    simp [project,writeSig,cached,choose_iff] at miss ⊢
  all_goals simp [miss.1]

theorem result (tx : Tx) (o : Observation) : check tx o ≠ .sigBad ↔
    inner tx.flags = false ∧ pass (project o (old tx o)) o.signatureOK = true := by
  unfold check evaluate
  cases h : inner tx.flags
  · cases c : project o (old tx o) with
    | none => cases e : o.signatureOK <;> simp [pass,(local_behavior _).1]
    | some b => cases b <;> simp [pass,(local_behavior _).1]
  · simp

theorem complete (tx : Tx) (o : Observation) : check tx o = .valid ↔
    check tx o ≠ .sigBad ∧ o.localBad = false ∧ (o.localGood = true ∨ o.localOK = true) := by
  unfold check evaluate
  cases h : inner tx.flags
  · cases c : project o (old tx o) with
    | none =>
      cases e : o.signatureOK <;> cases v : old tx o <;>
        simp [(local_behavior _).1,(local_behavior _).2.1,writeSig]
    | some b => cases b <;> simp [(local_behavior _).1,(local_behavior _).2.1]
  · simp

theorem ordinary (tx : Tx) (o : Observation) (inside : inner tx.flags = false)
    (slot : old tx o = false) :
    check tx o ≠ .sigBad ↔ o.sigBad = false ∧ (o.sigGood = true ∨ o.signatureOK = true) := by
  simp [result,slot,project,pass_iff,inside]




theorem preserve_slot (tx : Tx) (o : Observation) : old tx (localCheck o).2 = old tx o := by
  unfold localCheck
  repeat' first | rfl | split

theorem preserve_written (tx : Tx) (o : Observation) (s b : Bool) :
    old tx (writeSig o s b) = old tx o := by
  unfold writeSig
  split <;> split <;> rfl

theorem stable_local (o : Observation) :
    localCheck (localCheck o).2 = localCheck o := by
  cases a : o.localBad <;> cases b : o.localGood <;> cases c : o.localOK <;>
    simp [localCheck,a,b,c]

theorem repeat_result (tx : Tx) (o : Observation) :
    evaluate tx (evaluate tx o).2 = evaluate tx o := by
  unfold evaluate
  cases i : inner tx.flags
  · simp only [Bool.false_eq_true,if_false]
    cases c : project o (old tx o) with
    | some b =>
      cases b
      · simp [c]
      · simp only [preserve_slot,(local_behavior _).2.2,c]
        exact stable_local o
    | none =>
      cases e : o.signatureOK
      · simp only [Bool.false_eq_true,if_false,preserve_written,stored _ _ _ _ c,if_true]
      · simp only [if_true,preserve_slot,(local_behavior _).2.2,preserve_written,stored _ _ _ _ c]
        exact stable_local _
  · rfl


/-- Signature read and write projection agrees with Signing.check even if
    the supplied cache is incoherent. -/
theorem refines (tx : Tx) (o : Observation) (xs : List Signing.Request)
    (v : Signing.Verifier) (ordinaryTx : inner tx.flags = false)
    (roles : old tx o = Signing.slot xs o.cleanup34)
    (fresh : o.signatureOK = Signing.verdict xs v o.cleanup34) :
    Signing.check xs v (project o) o.cleanup34 =
      (decide (check tx o ≠ .sigBad), project (evaluate tx o).2) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [Signing.check,← roles,← fresh,decide_eq_true_eq,result,ordinaryTx,true_and]
    cases project o (old tx o) <;> rfl
  · simp only [Signing.check,← roles,← fresh,evaluate,ordinaryTx,Bool.false_eq_true,if_false]
    cases c : project o (old tx o) with
    | some b => cases b <;> simp [(local_behavior _).2.2]
    | none =>
      cases ok : o.signatureOK <;> simp only [Bool.false_eq_true,if_false,if_true,
        (local_behavior _).2.2] <;> funext s <;> exact (stored o _ _ s c).symm

theorem sound_step (tx : Tx) (o : Observation) (xs : List Signing.Request)
    (v : Signing.Verifier) (ordinaryTx : inner tx.flags = false)
    (roles : old tx o = Signing.slot xs o.cleanup34)
    (fresh : o.signatureOK = Signing.verdict xs v o.cleanup34)
    (sound : Signing.sound xs v (project o)) :
    (check tx o ≠ .sigBad ↔ o.signatureOK = true) ∧
    Signing.sound xs v (project (evaluate tx o).2) := by
  have h := Signing.check_sound xs v (project o) o.cleanup34 sound
  rw [refines tx o xs v ordinaryTx roles fresh,← fresh] at h
  exact ⟨by rw [← h.1]; simp,h.2⟩

theorem payment (p : PaymentPacket.Packet) (zero : Bool) (o : Observation)
    (absent : o.counterparty = false) :
    check (paymentTx p zero) o ≠ .sigBad ↔
      o.sigBad = false ∧ (o.sigGood = true ∨ o.signatureOK = true) := by
  apply ordinary
  · simp [inner,paymentTx]
  · simp [old,paymentTx,absent]

theorem invoke_payment {p : PaymentPacket.Packet} (v : PaymentPacket.Valid p)
    (network : Nat) (zero cleanup32 cleanup35 : Bool) (weak : List Nat → Bool)
    (o : Observation) (absent : o.counterparty = false) (specific : Int) :
    invoke (paymentCtx network cleanup32 cleanup35 weak (check (paymentTx p zero) o))
      (paymentTx p zero) specific = 0 ↔
      network ≤ 1024 ∧ zero = false ∧ (cleanup35 = true → weak p.key = false) ∧
      specific = 0 ∧ o.sigBad = false ∧ (o.sigGood = true ∨ o.signatureOK = true) := by
  rw [invoke_payment_iff v,payment p zero o absent]



def Coherent (o : Observation) : Prop :=
  (o.sigBad = true → o.signatureOK = false) ∧ (o.sigGood = true → o.signatureOK = true)

theorem fresh_payment (p : PaymentPacket.Packet) (zero : Bool) (o : Observation)
    (absent : o.counterparty = false) (sound : Coherent o) :
    check (paymentTx p zero) o ≠ .sigBad ↔ o.signatureOK = true := by
  rw [payment p zero o absent]
  constructor
  · rintro ⟨_,a|b⟩
    · exact sound.2 a
    · exact b
  · intro h
    refine ⟨?_,.inr h⟩
    cases e : o.sigBad
    · rfl
    · exact (Bool.false_ne_true ((sound.1 e).symm.trans h)).elim

theorem empty_sound (o : Observation) (bad : o.sigBad = false) (good : o.sigGood = false) :
    Coherent o := by simp [Coherent,bad,good]

theorem direct_fresh {p : PaymentPacket.Packet} (v : PaymentPacket.Valid p)
    (network : Nat) (zero cleanup32 cleanup35 : Bool) (weak : List Nat → Bool)
    (o : Observation) (absent : o.counterparty = false) (sound : Coherent o)
    (specific : Int) :
    invoke (paymentCtx network cleanup32 cleanup35 weak (check (paymentTx p zero) o))
      (paymentTx p zero) specific = 0 ↔
      network ≤ 1024 ∧ zero = false ∧ (cleanup35 = true → weak p.key = false) ∧
      specific = 0 ∧ o.signatureOK = true := by
  rw [invoke_payment_iff v,fresh_payment p zero o absent sound]

#print axioms result
#print axioms complete
#print axioms repeat_result
#print axioms refines
#print axioms sound_step
#print axioms direct_fresh


end XRPL.FlightValidity
