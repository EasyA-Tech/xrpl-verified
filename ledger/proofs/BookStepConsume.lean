import BookStepGate

/-! Attempted operations inside tryConsumeOffer. Results of the ledger hooks
    are observations at the point of the call in the provisional sandbox. -/
namespace XRPL.BookStepConsume
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2)
open OfferCreate (Asset)
open BookStep (Amounts Call Offer)

inductive Event
  | invariant (net : Amounts)
  | ensure (asset : Asset) (owner : Nat)
  | receive (asset : Asset) (fromAccount toAccount units : Nat)
  | pay (asset : Asset) (fromAccount toAccount units : Nat)
  | debit (asset : Asset) (units : Nat)
  | consume (net : Amounts)
  deriving DecidableEq, Repr

inductive Status
  | ok
  | flow (code : Int)
  | overflow
  deriving DecidableEq, Repr

structure Facts where
  invariant : Option Bool
  create : Option Int
  receive : Option Int
  pay : Option Int
  debit : Bool
  consume : Bool
  deriving DecidableEq, Repr

structure Result where
  status : Status
  tried : List Event
  deriving DecidableEq, Repr

def code : Option Int → Status
  | none => .overflow
  | some z => if z = 0 then .ok else .flow z

def invoke (f : Facts) : Event → Status
  | .invariant _ => match f.invariant with
    | none => .overflow
    | some true => .ok
    | some false => .flow 147
  | .ensure .. => code f.create
  | .receive .. => code f.receive
  | .pay .. => code f.pay
  | .debit .. => if f.debit then .ok else .overflow
  | .consume .. => if f.consume then .ok else .overflow

def plan (b : StepPolicy.Book) (o : Offer) (a : Call) : List Event :=
  [.invariant a.offer] ++
  (if b.input.token then [.ensure b.input o.owner] else []) ++
  [.receive b.input b.input.issuer o.owner a.offer.pay,
   .pay b.output o.owner b.output.issuer a.gives] ++
  (if b.output.token && o.owner == b.output.issuer then [.debit b.output a.offer.get] else []) ++
  [.consume a.offer]

def attempt (f : Facts) : List Event → Result
  | [] => ⟨.ok,[]⟩
  | e::es =>
    let s := invoke f e
    if s = .ok then
      let z := attempt f es
      ⟨z.status,e::z.tried⟩
    else ⟨s,[e]⟩

def wrap (r : Rules) (s : Status) :=
  if s = .overflow ∧ enabled r featureMPTokensV2.id = true then Status.flow 144 else s

def run (r : Rules) (f : Facts) (b : StepPolicy.Book) (o : Offer) (a : Call) : Result :=
  let z := attempt f (plan b o a)
  {z with status := wrap r z.status}

variable {r : Rules} {f : Facts} {b : StepPolicy.Book} {o : Offer} {a : Call}
  {es : List Event} {s : Status}

theorem wrapped : wrap r s = .ok ↔ s = .ok := by
  cases s <;> simp [wrap]
  split <;> simp

theorem sent {n : Option Int} : code n = .ok ↔ n = some 0 := by
  cases n <;> simp [code]

theorem attempted (f : Facts) (es : List Event) :
    (attempt f es).status = .ok ↔ ∀ e ∈ es, invoke f e = .ok := by
  induction es with
  | nil => simp [attempt]
  | cons e es ih => by_cases h : invoke f e = .ok <;> simp [attempt,h,ih]

theorem complete (ok : (attempt f es).status = .ok) : (attempt f es).tried = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := (List.forall_mem_cons.mp ((attempted _ _).mp ok)).1
    simp [attempt,h] at ok ⊢
    exact ih ok

theorem failure (bad : (attempt f es).status ≠ .ok) :
    ∃ before e after, es = before ++ e::after ∧
      (∀ i ∈ before, invoke f i = .ok) ∧
      (attempt f es).tried = before ++ [e] ∧ (attempt f es).status = invoke f e := by
  induction es with
  | nil => exact (bad rfl).elim
  | cons e es ih =>
    by_cases hit : invoke f e = .ok
    · simp [attempt,hit] at bad
      obtain ⟨pre,x,tail,eq,yes,tried,st⟩ := ih bad
      exact ⟨e::pre,x,tail,congrArg (e::·) eq,List.forall_mem_cons.mpr ⟨hit,yes⟩,
        by simp [attempt,hit,tried],by simp [attempt,hit,st]⟩
    · exact ⟨[],e,es,rfl,by simp,by simp [attempt,hit],by simp [attempt,hit]⟩

theorem invariant_ok {net : Amounts} :
    invoke f (.invariant net) = .ok ↔ f.invariant = some true := by
  cases h : f.invariant with
  | none => simp [invoke,h]
  | some bit => cases bit <;> simp [invoke,h]

theorem success :
    (run r f b o a).status = .ok ↔ f.invariant = some true ∧
      (b.input.token = true → f.create = some 0) ∧
      f.receive = some 0 ∧ f.pay = some 0 ∧
      (b.output.token = true → o.owner = b.output.issuer → f.debit = true) ∧
      f.consume = true := by
  simp only [run,wrapped,attempted,plan,List.forall_mem_append,List.forall_mem_cons,
    invariant_ok]
  cases tin : b.input.token <;> cases tout : b.output.token <;>
    by_cases own : o.owner = b.output.issuer <;> cases d : f.debit <;> cases z : f.consume <;>
      simp [own,invoke,sent,and_assoc,d,z]

theorem finished (ok : (run r f b o a).status = .ok) :
    (run r f b o a).tried = plan b o a := complete (wrapped.mp ok)

theorem stopped (bad : (run r f b o a).status ≠ .ok) :
    ∃ before e after, plan b o a = before ++ e::after ∧
      (∀ i ∈ before, invoke f i = .ok) ∧
      (run r f b o a).tried = before ++ [e] ∧
      (run r f b o a).status = wrap r (invoke f e) := by
  obtain ⟨pre,e,tail,eq,yes,tried,st⟩ := failure
    (f:=f) (es:=plan b o a) (fun ok => bad (wrapped.mpr ok))
  exact ⟨pre,e,tail,eq,yes,tried,congrArg (wrap r) st⟩

theorem failed_check (h : f.invariant = some false) :
    run r f b o a = ⟨.flow 147,[.invariant a.offer]⟩ := by
  simp [run,plan,attempt,invoke,h,wrap]

theorem raw_overflow : (run r f b o a).status = .overflow ↔
    (attempt f (plan b o a)).status = .overflow ∧ enabled r featureMPTokensV2.id = false := by
  cases h : enabled r featureMPTokensV2.id <;> cases st : (attempt f (plan b o a)).status <;>
    simp [run,wrap,h,st]

theorem converted (h : enabled r featureMPTokensV2.id = true)
    (overflow : (attempt f (plan b o a)).status = .overflow) :
    (run r f b o a).status = .flow 144 := by simp [run,wrap,h,overflow]

theorem propagated (h : (run r f b o a).status = .overflow) (state : BookStep.State) :
    (BookStep.exception r state o true).more = false := by
  have legacy := (raw_overflow.mp h).2
  simp [BookStep.exception,legacy]

/-- The current feature in Offer.h is read in the transaction rules context. -/
def within (r : Rules) (o : Offer) (a : Call) :=
  !enabled r AmendmentTable.fixAMMv1_3.id ||
    decide (a.offer.pay ≤ o.amount.pay ∧ a.offer.get ≤ o.amount.get)

def order (r : Rules) (f : Facts) (o : Offer) (a : Call) :=
  {f with invariant := some (within r o a)}

theorem exceeded :
    within r o a = false ↔ enabled r AmendmentTable.fixAMMv1_3.id = true ∧
      (a.offer.pay > o.amount.pay ∨ a.offer.get > o.amount.get) := by
  simp [within]
  omega

theorem checked (h : enabled r AmendmentTable.fixAMMv1_3.id = true)
    (ok : (run r (order r f o a) b o a).status = .ok) :
    a.offer.pay ≤ o.amount.pay ∧ a.offer.get ≤ o.amount.get := by
  simpa [order,within,h] using (success.mp ok).1

theorem excessive (h : enabled r AmendmentTable.fixAMMv1_3.id = true)
    (too : a.offer.pay > o.amount.pay ∨ a.offer.get > o.amount.get) :
    run r (order r f o a) b o a = ⟨.flow 147,[.invariant a.offer]⟩ := by
  apply failed_check
  exact congrArg some (exceeded.mpr ⟨h,too⟩)

end XRPL.BookStepConsume
