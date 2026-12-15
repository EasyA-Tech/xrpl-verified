import XrpEndpoint
import RouteBuild
import StepPolicyCheck

/-! XRP step construction with the preceding path's shared seen sets. -/
namespace XRPL.XrpEndpointPath
open FlowInterface (Query xrp)
open StepPolicyCheck (Seen add)
open XrpEndpoint (Context Freeze build accounts checkFreeze make code duplicate)

structure Facts where
  existsAccount : Bool
  line : Bool
  token : Bool
  freeze : Freeze
  deriving DecidableEq, Repr

def context (q : Query) (first last : Bool) (account : Nat) (f : Facts) (s : Seen) : Context :=
  let (src,dst) := if last then (0,account) else (account,0)
  ⟨account,first,last,q.mode != .payment,q.deliver.token,f.line,f.token,f.existsAccount,
   checkFreeze src dst f.freeze,decide (xrp ∈ s.direct0),decide (xrp ∈ s.direct1)⟩

def mark (last : Bool) (s : Seen) : Seen :=
  if last then {s with direct0 := add xrp s.direct0}
  else {s with direct1 := add xrp s.direct1}

def check (q : Query) (first last : Bool) (account : Nat) (f : Facts) (s : Seen) : Int × Seen :=
  let z := make (context q first last account f s)
  (z.code,if z.code = 0 then mark last s else s)

def adapter (prior : Query → Bool → List RouteBuild.Step → Seen)
    (facts : Query → Bool → List RouteBuild.Step → Bool → Nat → Facts)
    (other : RouteBuild.Make) : RouteBuild.Make := fun q d xs last step =>
  match step with
  | .xrp a _ => (check q xs.isEmpty last a (facts q d xs last a) (prior q d xs)).1
  | _ => other q d xs last step

variable {q : Query} {first last : Bool} {account : Nat} {f : Facts} {s : Seen}

theorem ok :
    (check q first last account f s).1 = 0 ↔
    account ≠ 0 ∧ f.existsAccount = true ∧ (first = true ∨ last = true) ∧
    checkFreeze (if last then 0 else account) (if last then account else 0) f.freeze = 0 ∧
    xrp ∉ (if last then s.direct0 else s.direct1) := by
  simp only [check,XrpEndpoint.success,XrpEndpoint.code_ok]
  cases last <;> simp [context,duplicate]

theorem seen {k : OfferCreate.Asset} (yes : (check q first last account f s).1 = 0) :
    let z := (check q first last account f s).2
    z.books = s.books ∧
    (k ∈ z.direct0 ↔ (last = true ∧ k = xrp) ∨ k ∈ s.direct0) ∧
    (k ∈ z.direct1 ↔ (last = false ∧ k = xrp) ∨ k ∈ s.direct1) := by
  simp only [check] at yes ⊢
  rw [if_pos yes]
  cases last <;> simp [mark,StepPolicyCheck.add_iff]

theorem failure (no : (check q first last account f s).1 ≠ 0) :
    (check q first last account f s).2 = s := by
  simp only [check] at no ⊢
  rw [if_neg no]

theorem account_pair : accounts (build (context q first last account f s)) =
    RouteBuild.accounts (.xrp account last) := by cases last <;> rfl

theorem crossing : (build (context q first last account f s)).adjustment = -1 ↔
    q.mode ≠ .payment ∧ first = true ∧ (if q.deliver.token then f.token else f.line) = false := by
  rw [XrpEndpoint.adjustment_iff]
  simp [context,XrpEndpoint.existsAsset]

theorem invoke (prior : Query → Bool → List RouteBuild.Step → Seen)
    (facts : Query → Bool → List RouteBuild.Step → Bool → Nat → Facts)
    (other : RouteBuild.Make) (d : Bool) (xs : List RouteBuild.Step) :
    let z := check q xs.isEmpty last account (facts q d xs last account) (prior q d xs)
    RouteBuild.consume q (adapter prior facts other) d xs [(last,some (.xrp account last))] =
      if z.1 = 0 then ⟨0,xs ++ [.xrp account last]⟩ else ⟨z.1,[]⟩ := by
  simp [RouteBuild.consume,adapter]

end XRPL.XrpEndpointPath
