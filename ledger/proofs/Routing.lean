import Settlement

/-! Three direct XRP local results, closed ledger, successful preclaim,
    journal size at most 5200. Fail-hard, retry and dry-run flags are off.
    All extra invariant, persistence, and metadata observations are inputs. -/
namespace XRPL.Routing

open PaymentPacket AccountJournal Pipeline Settlement
open scoped Classical
noncomputable section

inductive Local where
  | success
  | unfunded
  | denied
  deriving DecidableEq

def Local.code : Local → Int
  | .success => 0
  | .unfunded => 104
  | .denied => 139

structure Flags where
  soft : Bool
  hard : Bool
  firstLarge : Bool
  lastLarge : Bool
  protoFail : Bool
  resetFail : Bool
  persistFail : Bool
  hasMeta : Bool

inductive Decision where
  | payment
  | persist
  | invariant
  | oversize
  | exclude (code : Int) (attempts : Nat)
  deriving DecidableEq

def Decision.code (l : Local) : Decision → Int
  | .payment => 0
  | .persist => l.code
  | .invariant => 147
  | .oversize => 145
  | .exclude c _ => c

def Decision.kind : Decision → Nat
  | .payment => 1
  | .persist => 2
  | .invariant | .oversize => 3
  | .exclude .. => 0

def Decision.attempts : Decision → Nat
  | .exclude _ n => n
  | .oversize => 2
  | _ => 1

def Decision.applied (d : Decision) : Bool := d.kind != 0

def Decision.metadata (d : Decision) (f : Flags) : Nat :=
  if d.applied && f.hasMeta then d.attempts else 0

def Decision.burn (d : Decision) (requested available : Int) : Int :=
  match d with
  | .payment => requested
  | .exclude .. => 0
  | _ => min requested available

/-- Order of branch tests in the restricted operator, including failure
    priority when several externally supplied observations are true. -/
def select (l : Local) (f : Flags) : Decision :=
  if l ≠ .success ∧ f.persistFail then .exclude (-192) 0
  else if f.hard then .exclude (-182) 0
  else if f.soft && f.resetFail then .exclude (-192) 0
  else if f.soft && f.protoFail then .exclude (-182) 0
  else if f.firstLarge then
    if f.resetFail then .exclude (-192) 1
    else if f.protoFail then .exclude (-182) 1
    else if f.lastLarge then .exclude (-181) 2
    else .oversize
  else if f.soft then .invariant
  else if l = .success then .payment
  else .persist

/-- Independent predicate form of the restricted operator contract. -/
def eligible (l : Local) (f : Flags) : Bool := decide (l = .success) || !f.persistFail
def resetOK (f : Flags) : Bool := !(f.resetFail || f.protoFail)
def first (l : Local) (f : Flags) : Bool :=
  eligible l f && !f.hard && (!f.soft || resetOK f)
def second (l : Local) (f : Flags) : Bool :=
  first l f && f.firstLarge && resetOK f
def fits (l : Local) (f : Flags) : Bool :=
  (first l f && !f.firstLarge) || (second l f && !f.lastLarge)

def contractCode (l : Local) (f : Flags) : Int :=
  if !eligible l f then -192
  else if f.hard then -182
  else if (f.soft || f.firstLarge) && !resetOK f then
    if f.resetFail then -192 else -182
  else if f.firstLarge then
    if f.lastLarge then -181 else 145
  else if f.soft then 147 else l.code

def contractKind (l : Local) (f : Flags) : Nat :=
  if fits l f then
    if f.soft || f.firstLarge then 3 else if l = .success then 1 else 2
  else 0

def contractMeta (l : Local) (f : Flags) : Nat :=
  if fits l f && f.hasMeta then if second l f then 2 else 1 else 0

/-- The four committing cases are stated separately to expose all overrides. -/
def ordinary (l : Local) (f : Flags) : Bool :=
  decide (l = .success) && !f.hard && !f.soft && !f.firstLarge
def persistent (l : Local) (f : Flags) : Bool :=
  decide (l ≠ .success) && !f.persistFail && !f.hard && !f.soft && !f.firstLarge
def softReplacement (l : Local) (f : Flags) : Bool :=
  eligible l f && !f.hard && f.soft && resetOK f && !f.firstLarge
def sizeReplacement (l : Local) (f : Flags) : Bool :=
  eligible l f && !f.hard && f.firstLarge && resetOK f && !f.lastLarge

def matchesContract (l : Local) (f : Flags) : Bool :=
  let d := select l f
  decide (Decision.code l d = contractCode l f) &&
  decide (d.applied = fits l f) &&
  decide (d.kind = contractKind l f) &&
  decide (d.attempts = (first l f).toNat + (second l f).toNat) &&
  decide (d.metadata f = contractMeta l f) &&
  decide (decide (d = .payment) = ordinary l f) &&
  decide (decide (d = .persist) = persistent l f) &&
  decide (decide (d = .invariant) = softReplacement l f) &&
  decide (decide (d = .oversize) = sizeReplacement l f)

set_option maxHeartbeats 1000000 in
theorem all_flags (l : Local) (f : Flags) : matchesContract l f = true := by
  obtain ⟨a,b,c,d,e,g,h,i⟩ := f
  cases l <;> revert a b c d e g h i <;> decide

theorem contract (l : Local) (f : Flags) :
    let d := select l f
    Decision.code l d = contractCode l f ∧ d.applied = fits l f ∧
    d.kind = contractKind l f ∧ d.attempts = (first l f).toNat + (second l f).toNat ∧
    d.metadata f = contractMeta l f := by
  have h := all_flags l f
  simp only [matchesContract,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,m⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨a,b,c,d,m⟩

theorem paths (l : Local) (f : Flags) :
    (select l f = .payment ↔ ordinary l f = true) ∧
    (select l f = .persist ↔ persistent l f = true) ∧
    (select l f = .invariant ↔ softReplacement l f = true) ∧
    (select l f = .oversize ↔ sizeReplacement l f = true) := by
  have h := all_flags l f
  simp only [matchesContract,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩ := h
  rw [← a,← b,← c,← d]
  simp

def contractBurn (l : Local) (f : Flags) (requested available : Int) : Int :=
  if fits l f then
    if contractKind l f ≠ 1 ∧ requested > available then available else requested
  else 0

theorem burn_contract (l : Local) (f : Flags) (requested available : Int) :
    (select l f).burn requested available = contractBurn l f requested available := by
  obtain ⟨_,apply,kind,_⟩ := contract l f
  unfold contractBurn
  rw [← apply,← kind]
  cases select l f <;> simp [Decision.burn,Decision.applied,Decision.kind] <;>
    split <;> omega

/-- Restricted native branch. In this model failed deposit authorization
    is the no-permission code. The first check uses the pre-fee balance. -/
def localResult (e : Policy) (s : State) (p : Packet) (a b : Account) : Local :=
  if a.balance < p.amount + max (e.reserve s.tree p.src) p.fee then .unfunded
  else if e.pseudo s.tree p.dst || !(allowed e s p b) then .denied
  else .success

structure Inputs (e : Policy) (s : State) (bs : List Nat) (p : Packet) (a b : Account) : Prop where
  ready : FeeOnly.Ready e s bs p a
  apart : e.key p.src ≠ e.key p.dst
  dest : readAt e s (e.key p.dst) = some b
  untagged : e.needsTag s.tree p.dst = false
  nonnegative : 0 ≤ b.balance
  covered : a.balance + b.balance ≤ s.supply

variable {e : Policy} {s t : State} {bs : List Nat} {p : Packet} {a b : Account}

theorem local_success :
    localResult e s p a b = .success ↔
      p.amount + max (e.reserve s.tree p.src) p.fee ≤ a.balance ∧
      e.pseudo s.tree p.dst = false ∧ allowed e s p b = true := by
  unfold localResult
  split
  · rename_i lt
    simp [show ¬p.amount + max (e.reserve s.tree p.src) p.fee ≤ a.balance by omega]
  · rename_i ge
    simp [show p.amount + max (e.reserve s.tree p.src) p.fee ≤ a.balance by omega]

theorem step_iff_success (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) :
    localResult e s p a b = .success ↔ ∃ t, step e s bs = some (p,t) := by
  rw [local_success]
  constructor
  · rintro ⟨funds,ordinaryDst,access⟩
    have c := h.ready.checks
    have pass : gate e s p a b :=
      ⟨h.apart,c.signature,c.authorized,c.seqEq,c.fits,h.untagged,ordinaryDst,access,
        funds,h.nonnegative,h.covered,c.upper⟩
    rw [h.ready.wire]
    exact can_apply codec ok h.ready.valid h.ready.source h.dest pass
  · rintro ⟨t,run⟩
    obtain ⟨x,y,ap⟩ := (step_iff ..).mp run
    obtain rfl := Option.some.inj (ap.source.symm.trans h.ready.source)
    obtain rfl := Option.some.inj (ap.dest.symm.trans h.dest)
    obtain ⟨_,_,_,_,_,_,pseudo,access,funds,_⟩ := ap.checks
    exact ⟨funds,pseudo,access⟩

def Decision.route (tentative : State) : Decision → Settlement.Route
  | .payment => .payment
  | .exclude .. => .discard
  | _ => .reset tentative none

def routed (bs : List Nat) (d : Decision) (tentative : State) : Attempt :=
  ⟨bs,Decision.route tentative d⟩

def predicted (p : Packet) (a : Account) : Decision → Option Receipt
  | .payment => some (.paid p)
  | .exclude .. => none
  | _ => some (.charged p (min p.fee a.balance))

theorem outcome (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) (f : Flags) (tentative : State) :
    let d := select (localResult e s p a b) f
    (attempt e s (routed bs d tentative)).map Prod.fst = predicted p a d := by
  have charge :
      (attempt e s ⟨bs,.reset tentative none⟩).map Prod.fst =
        some (.charged p (min p.fee a.balance)) := by
    obtain ⟨out,done,packet,claim⟩ := FeeOnly.can_reset codec ok h.ready tentative
    have cost := (FeeOnly.limits claim).1
    rw [packet] at cost
    simp [attempt,done,packet,cost]
  dsimp only
  cases hd : select (localResult e s p a b) f with
  | payment =>
    have orig := (paths ..).1.mp hd
    simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq] at orig
    obtain ⟨u,hu⟩ := (step_iff_success codec ok h).mp orig.1.1.1
    simp [attempt,routed,Decision.route,hu,predicted]
  | persist | invariant | oversize => exact charge
  | exclude _ _ => rfl

theorem fst_some {v : Option (Receipt × State)} {r : Receipt} :
    (∃ u, v = some (r,u)) ↔ v.map Prod.fst = some r := by
  cases v with
  | none => simp
  | some pair =>
    obtain ⟨q,u⟩ := pair
    simp

theorem paid_iff (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) (f : Flags) (tentative : State) :
    let l := localResult e s p a b
    (∃ u, attempt e s (routed bs (select l f) tentative) = some (.paid p,u)) ↔
      ordinary l f = true := by
  dsimp only
  rw [fst_some,outcome codec ok h,← (paths ..).1]
  cases select (localResult e s p a b) f <;> simp [predicted]

theorem charged_iff (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) (f : Flags) (tentative : State) :
    let l := localResult e s p a b
    (∃ u, attempt e s (routed bs (select l f) tentative) =
      some (.charged p (min p.fee a.balance),u)) ↔
      persistent l f = true ∨ softReplacement l f = true ∨ sizeReplacement l f = true := by
  dsimp only
  rw [fst_some,outcome codec ok h,← (paths ..).2.1,← (paths ..).2.2.1,← (paths ..).2.2.2]
  cases select (localResult e s p a b) f <;> simp [predicted]

theorem exclusion_iff (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) (f : Flags) (tentative : State) :
    let l := localResult e s p a b
    attempt e s (routed bs (select l f) tentative) = none ↔ fits l f = false := by
  have law (v : Option (Receipt × State)) : v = none ↔ v.map Prod.fst = none := by
    cases v <;> simp
  dsimp only
  rw [law,outcome codec ok h,← (contract ..).2.1]
  cases select (localResult e s p a b) f <;> simp [predicted,Decision.applied,Decision.kind]

theorem burn_observed (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) (f : Flags) (tentative : State) :
    let l := localResult e s p a b
    let result := settle e s [routed bs (select l f) tentative]
    result.2.supply + contractBurn l f p.fee a.balance = s.supply ∧
    (result.1.map Settlement.fee).sum = contractBurn l f p.fee a.balance := by
  have obs := outcome codec ok h f tentative
  dsimp only at obs ⊢
  rw [← burn_contract]
  generalize select (localResult e s p a b) f = d at *
  have pred : ((predicted p a d).map Settlement.fee).getD 0 = d.burn p.fee a.balance := by
    cases d <;> rfl
  rw [← obs] at pred
  cases run : attempt e s (routed bs d tentative) with
  | none =>
    rw [run] at pred
    change 0 = _ at pred
    simp [settle,run,← pred]
  | some pair =>
    obtain ⟨q,u⟩ := pair
    rw [run] at pred
    change Settlement.fee q = _ at pred
    have law := (Settlement.terms (commit_of_attempt run)).2.2.1
    simp [settle,run,← pred,law]

theorem local_code (e : Policy) (s : State) (p : Packet) (a b : Account) :
    (localResult e s p a b).code =
      if a.balance < p.amount + max (e.reserve s.tree p.src) p.fee then 104
      else if e.pseudo s.tree p.dst || !(allowed e s p b) then 139 else 0 := by
  unfold localResult
  split <;> first | rfl | split <;> rfl

theorem inputs_of_payment (h : Applied e s bs p t a b) : Inputs e s bs p a b := by
  obtain ⟨apart,_,_,_,_,tag,_,_,_,lo,covered,_⟩ := h.checks
  exact ⟨FeeOnly.payment_ready h,apart,h.dest,tag,lo,covered⟩

/-- An unsupported context gives none. An explicit exclusion is a decision
    with no committed receipt. Neither infers the release's preclaim result. -/
def dispatch (e : Policy) (s : State) (bs : List Nat) (f : Flags) : Option Decision := do
  let p ← PaymentPacket.decode bs
  let a ← readAt e s (e.key p.src)
  let b ← readAt e s (e.key p.dst)
  if Inputs e s bs p a b then some (select (localResult e s p a b) f) else none

def runBytes (e : Policy) (s : State) (bs : List Nat) (f : Flags) (tentative : State) :=
  (dispatch e s bs f).bind fun d => attempt e s (routed bs d tentative)

theorem dispatch_iff (e : Policy) (s : State) (bs : List Nat) (f : Flags) (d : Decision) :
    dispatch e s bs f = some d ↔
      ∃ p a b, Inputs e s bs p a b ∧ d = select (localResult e s p a b) f := by
  constructor
  · intro run
    simp only [dispatch,Option.bind_eq_bind,Option.bind_eq_some] at run
    obtain ⟨p,_,a,_,b,_,ok⟩ := run
    split at ok
    · exact ⟨p,a,b,by assumption,(Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨p,a,b,h,rfl⟩
    have dec := (decode_iff ..).mpr ⟨h.ready.valid,h.ready.wire⟩
    simp only [dispatch,dec,Option.bind_eq_bind,Option.some_bind,h.ready.source,h.dest,if_pos h]

theorem routed_commit (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Inputs e s bs p a b) (f : Flags) (tentative : State) :
    let l := localResult e s p a b
    let d := select l f
    dispatch e s bs f = some d ∧
    (runBytes e s bs f tentative).map Prod.fst = predicted p a d ∧
    ((∃ r u, runBytes e s bs f tentative = some (r,u) ∧ Commit e s bs r u) ↔
      fits l f = true) := by
  let l := localResult e s p a b
  have route : dispatch e s bs f = some (select l f) :=
    (dispatch_iff ..).mpr ⟨p,a,b,h,rfl⟩
  refine ⟨route,?_,?_⟩
  · simp only [runBytes,route,Option.bind_some]
    exact outcome codec ok h f tentative
  · simp only [runBytes,route,Option.bind_some]
    have excl := exclusion_iff codec ok h f tentative
    change attempt e s (routed bs (select l f) tentative) = none ↔ fits l f = false at excl
    cases run : attempt e s (routed bs (select l f) tentative) with
    | none =>
      rw [excl.mp run]
      simp [run]
    | some pair =>
      obtain ⟨r,u⟩ := pair
      have got : fits l f = true := by
        cases hg : fits l f with
        | true => rfl
        | false =>
          have bad := excl.mpr hg
          rw [run] at bad
          contradiction
      exact iff_of_true ⟨r,u,run,commit_of_attempt run⟩ got

theorem commit_of_runBytes {f : Flags} {tentative u : State} {r : Receipt}
    (run : runBytes e s bs f tentative = some (r,u)) : Settlement.Commit e s bs r u := by
  obtain ⟨d,_,done⟩ := Option.bind_eq_some.mp run
  exact commit_of_attempt (x := routed bs d tentative) done

theorem runBytes_independent (e : Policy) (s : State) (bs : List Nat) (f : Flags)
    (t u : State) : runBytes e s bs f t = runBytes e s bs f u := by
  unfold runBytes
  cases dispatch e s bs f with
  | none => rfl
  | some d => cases d <;> rfl

end

#print axioms all_flags
#print axioms contract
#print axioms paths
#print axioms burn_contract
#print axioms step_iff_success
#print axioms outcome
#print axioms paid_iff
#print axioms charged_iff
#print axioms exclusion_iff
#print axioms burn_observed
#print axioms dispatch_iff
#print axioms routed_commit
#print axioms commit_of_runBytes
#print axioms runBytes_independent

end XRPL.Routing
