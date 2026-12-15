import MptEndpointCheck
import RouteBuild

/-! Build endpoint context from the strand prefix and query. -/
namespace XRPL.MptEndpointPath
open FlowInterface (Query)
open RouteBuild (Step)
open StepPolicyCheck (Seen)
open MptEndpoint (Context Facts asset)

def book : Step → Option OfferCreate.Asset
  | .book _ out => some out
  | _ => none

def context (q : Query) (xs : List Step) (last : Bool) (src dst sequence issuer : Nat) : Context :=
  ⟨src,dst,sequence,issuer,q.source,q.destination,q.deliver,xs.isEmpty,last,
    !xs.isEmpty,xs.getLast?.bind book,q.mode != .payment⟩

def check (q : Query) (xs : List Step) (last : Bool) (src dst sequence issuer : Nat)
    (f : Facts) (s : Seen) : Int × Seen :=
  MptEndpoint.check (context q xs last src dst sequence issuer) f s

abbrev Inspect := Query → Bool → List Step → Bool → Nat → Nat → Nat → Nat → Facts

def adapter (prior : Query → Bool → List Step → Seen) (facts : Inspect)
    (other : RouteBuild.Make) : RouteBuild.Make := fun q d xs last step =>
  match step with
  | .mpt a b n i => (check q xs last a b n i (facts q d xs last a b n i) (prior q d xs)).1
  | _ => other q d xs last step

def identity (c : Context) := (c.crossing,Step.mpt c.src c.dst c.sequence c.issuer)

def equal (a b : Context) :=
  a.crossing == b.crossing && a.src == b.src && a.dst == b.dst && asset a == asset b

variable {q : Query} {xs : List Step} {last : Bool} {a b n i : Nat} {f : Facts} {s : Seen}

theorem eq_iff (x y : Context) : equal x y = true ↔ identity x = identity y := by
  simp [equal,identity,asset,and_assoc]

theorem account_pair : identity (context q xs last a b n i) =
    (q.mode != .payment,Step.mpt a b n i) ∧
    RouteBuild.accounts (.mpt a b n i) = (a,b) := ⟨rfl,rfl⟩

theorem ok : (check q xs last a b n i f s).1 = 0 ↔
    MptEndpointCheck.Ready (context q xs last a b n i) f s := MptEndpointCheck.ok

theorem seen {k : OfferCreate.Asset} (yes : (check q xs last a b n i f s).1 = 0) :
    let z := (check q xs last a b n i f s).2
    z.books = s.books ∧
    (k ∈ z.direct0 ↔ (xs.isEmpty = true ∧ k = .mpt n i) ∨ k ∈ s.direct0) ∧
    (k ∈ z.direct1 ↔ (last = true ∧ k = .mpt n i) ∨ k ∈ s.direct1) :=
  MptEndpointCheck.seen yes

theorem noninitial (yes : (check q xs last a b n i f s).1 = 0) (ne : xs ≠ []) :
    last = true := (ok.mp yes).2.2.2.1.resolve_left (by simp [context,ne])

theorem payment (yes : (check q xs last a b n i f s).1 = 0) (pay : q.mode = .payment) :
    MptEndpointCheck.Pay (context q xs last a b n i) f :=
  (ok.mp yes).2.2.2.2.2 (by simp [context,pay])

theorem invoke (prior : Query → Bool → List Step → Seen) (facts : Inspect)
    (other : RouteBuild.Make) (d : Bool) :
    let z := check q xs last a b n i (facts q d xs last a b n i) (prior q d xs)
    RouteBuild.consume q (adapter prior facts other) d xs [(last,some (.mpt a b n i))] =
      if z.1 = 0 then ⟨0,xs ++ [.mpt a b n i]⟩ else ⟨z.1,[]⟩ := by
  simp [RouteBuild.consume,adapter]

end XRPL.MptEndpointPath
