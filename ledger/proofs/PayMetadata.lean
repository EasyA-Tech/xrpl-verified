import PayRows
import RootEffects

/-! Byte capacity of direct Payment metadata, including both reset routes. -/
namespace XRPL.PayMetadata
open PaymentPacket (Packet)
open RootCodec (Row)
open RootEffects (paymentChanges resetChanges)
open SHAMap (Key Digest)
open Footprint (Change raw nodes)
open InvariantView (Context Attempt)
open ProtocolExecution (Request execute inputs)
open ProtocolInputs (Data)
open GuardRoute (Stage)

def tooLarge (i code : Nat) (cs : List Change) := decide (918744 < (raw i code cs).length)

theorem fit_iff (i code : Nat) (cs : List Change) :
    tooLarge i code cs = false ↔ (nodes cs).length ≤ 918733 := by
  simp [tooLarge,raw,Metadata.size_iff]

theorem flags (i code : Nat) (src dst : Key) (a b : Row) (p : Packet)
    (fee : Int) (id : Digest) (height : Nat) :
    tooLarge i code (paymentChanges src dst a b p id height) = false ∧
    tooLarge i code (resetChanges src a p fee id height) = false := by
  have pay := RootEffects.payment_size i code src dst a b p id height
  have reset := RootEffects.reset_size i code src a p fee id height
  simp only [tooLarge,decide_eq_false_iff_not]
  omega

/-- Fixed-width encodings give a bound even before checking whether a
    particular index and result are representable. -/
theorem both (i code : Nat) (src dst : Key) (a b : Row) (p : Packet)
    (fee : Int) (id : Digest) (height : Nat) :
    let pay := paymentChanges src dst a b p id height
    let claim := resetChanges src a p fee id height
    pay.length ≤ 5200 ∧ claim.length ≤ 5200 ∧
    (raw i code pay).length ≤ 291 ∧ (raw i code claim).length ≤ 151 ∧
    (nodes pay).length ≤ 280 ∧ (nodes claim).length ≤ 140 ∧
    tooLarge i code pay = false ∧ tooLarge i code claim = false := by
  have pay := RootEffects.payment_size i code src dst a b p id height
  have reset := RootEffects.reset_size i code src a p fee id height
  refine ⟨?_,?_,pay,reset,?_,?_,flags ..⟩
  · rw [(RootEffects.payment_ordinary ..).1]
    decide
  · rw [(RootEffects.reset_ordinary ..).1]
    decide
  · rw [raw,Metadata.length_encode] at pay
    omega
  · rw [raw,Metadata.length_encode] at reset
    omega

structure Profile where
  src : Key
  dst : Key
  sender : Row
  recipient : Row
  packet : Packet
  id : Digest
  height : Nat
  index : Nat

def changes (v : Profile) (code fee : Int) : List Change :=
  if code = 0 then paymentChanges v.src v.dst v.sender v.recipient v.packet v.id v.height
  else resetChanges v.src v.sender v.packet fee v.id v.height

def encoded (v : Profile) (code fee : Int) := raw v.index code.toNat (changes v code fee)

theorem bound (v : Profile) (code fee : Int) :
    (encoded v code fee).length ≤ if code = 0 then 291 else 151 := by
  unfold encoded changes
  split
  · exact RootEffects.payment_size ..
  · exact RootEffects.reset_size ..

theorem fits (v : Profile) (code fee : Int) :
    tooLarge v.index code.toNat (changes v code fee) = false := by
  have size := bound v code fee
  change decide (918744 < (encoded v code fee).length) = false
  rw [decide_eq_false_iff_not]
  split at size <;> omega

theorem decode (v : Profile) {code : Int} (fee : Int) (i : v.index < 2^32)
    (range : 0 ≤ code ∧ code < 256) :
    Metadata.decode (encoded v code fee) =
      some (v.index,code.toNat,nodes (changes v code fee)) ∧
    (encoded v code fee).length ≤ 918744 := by
  have hi : code.toNat < 256 := by omega
  exact ⟨Metadata.roundtrip _ _ _ i hi, Nat.le_of_not_lt (of_decide_eq_false (fits v code fee))⟩

def plan (x : Context) (d : Data) (q : Request) := ProtocolView.model x d (inputs q)
def config (x : Context) (d : Data) (q : Request) := InvariantCommit.config x (plan x d q)

def candidate (x : Context) (d : Data) (q : Request) :=
  InvariantFallback.checked (plan x d q).entry (config x d q)

/-- Take the candidate after the first pass, including any invariant reset.
    The second measurement is for the hypothetical plain 145 fee claim. -/
def measure (x : Context) (d : Data) (q : Request) (v : Profile) : Request :=
  let c := candidate x d q
  let fee := (config x d q).metadataReset.fee
  {q with
    firstLarge := tooLarge v.index c.code.toNat (changes v c.code c.fee)
    secondLarge := tooLarge v.index 145 (changes v 145 fee)}

theorem candidate_same (x : Context) (d : Data) (q : Request) (v : Profile) :
    candidate x d (measure x d q v) = candidate x d q ∧
    (config x d (measure x d q v)).metadataReset = (config x d q).metadataReset :=
  ⟨rfl,rfl⟩

theorem measured (x : Context) (d : Data) (q : Request) (v : Profile) :
    measure x d q v = {q with firstLarge := false,secondLarge := false} := by
  have retry (fee : Int) : tooLarge v.index 145 (changes v 145 fee) = false := fits v 145 fee
  simp only [measure,fits,retry]

theorem first_measure (x : Context) (d : Data) (q : Request) (v : Profile) :
    let m := measure x d q v
    let c := candidate x d m
    m.firstLarge = decide (918744 < (encoded v c.code c.fee).length) ∧
    m.secondLarge = decide (918744 < (encoded v 145 (config x d m).metadataReset.fee).length) :=
  by
    dsimp only
    have small (code fee : Int) : decide (918744 < (encoded v code fee).length) = false :=
      fits v code fee
    rw [measured,small,small]
    exact ⟨rfl,rfl⟩

theorem outcome (x : Context) (d : Data) (q : Request) (v : Profile) :
    execute x d (measure x d q v) =
      execute x d {q with firstLarge := false,secondLarge := false} := by
  rw [measured]

theorem no_retry (x : Context) (d : Data) (q : Request) (v : Profile) :
    let m := measure x d q v
    let g := config x d m
    InvariantFallback.metadataReached (plan x d m).entry g = false ∧
    InvariantFallback.afterApply g (candidate x d m) =
      InvariantFallback.finish m.dry (candidate x d m) ∧
    ProtocolExecution.round x d m ≠ .large := by
  dsimp only
  rw [measured]
  let u : Request := {q with firstLarge := false,secondLarge := false}
  have off : (config x d u).firstLarge = false := rfl
  refine ⟨?_,?_,?_⟩
  · change InvariantFallback.metadataReached (plan x d u).entry (config x d u) = false
    simp [InvariantFallback.metadataReached,off]
  · rfl
  · change GuardRoute.round x (plan x d u) ≠ .large
    rw [GuardRoute.round,show (plan x d u).firstLarge = false from rfl]
    simp only [Bool.false_eq_true,if_false]
    split <;> decide

section Visited

/-- The pre-apply count includes modified cells which might not emit a
    metadata node when the complete old and new values compare equal. -/
def affected (t : Attempt) := StateTable.size t.table (StateTable.domain t.ops [])

theorem affected_eq (x : Context) (t : Attempt) :
    affected t = (PayRows.events x t).length := by
  rw [affected,← StateTable.visit_size x.base,← StateTable.event_changes,List.length_map]
  rfl

def modifications (x : Context) (t : Attempt) (z : PayRows.Roots) (id : Digest) (height : Nat)
    (emits : Key → Bool) : List Change :=
  ((PayRows.events x t).filter fun kc => emits kc.1).map fun kc =>
    RootEffects.change kc.1 (z.old kc.1) (RootEffects.thread (z.new kc.1) id height)

/-- A separate bound directly over the state-table keys. The two rows
    can differ in every field here. No sorting assumption on the keys. -/
theorem table {t : Attempt} (x : Context) (z : PayRows.Roots) (id : Digest)
    (height i code : Nat) (emits : Key → Bool) (small : affected t ≤ 2) :
    let cs := modifications x t z id height emits
    affected t ≤ 5200 ∧ cs.length ≤ affected t ∧
    (raw i code cs).length ≤ 355 ∧ tooLarge i code cs = false := by
  have le : (modifications x t z id height emits).length ≤ affected t := by
    rw [affected_eq x,modifications,List.length_map]
    exact List.length_filter_le ..
  have bound := (Footprint.payment_bounds i code (Nat.le_trans le small)).1
  exact ⟨by omega,le,bound,decide_eq_false (by omega)⟩

theorem enter {t : Attempt} (small : affected t ≤ 2) (rc fee : Int)
    (hard retry : Bool) (r : InvariantFallback.Reset) :
    InvariantFallback.enter rc fee (affected t) hard retry r =
      InvariantFallback.enter rc fee 0 hard retry r := by
  have no : ¬affected t > 5200 := by omega
  simp [InvariantFallback.enter,no]

end Visited

end XRPL.PayMetadata
