import PathExamples

/-! The STPathElement comparison after construction, with an arbitrary
    deterministic digest of the account, asset value, and issuer. -/
namespace XRPL.PathCompare
open FlowInterface (Element PathAsset)
open PathField

abbrev Values := Nat × PathAsset × Nat
def values (x : Element) : Values :=
  (x.account.getD 0,x.asset.getD (.currency 0),x.issuer.getD 0)

def equal (digest : Values → Nat) (x y : Element) :=
  x.account.isSome == y.account.isSome &&
  digest (values x) == digest (values y) && values x == values y

def key (x : Element) := (x.account.isSome,values x)

theorem compare (digest : Values → Nat) (x y : Element) :
    equal digest x y = true ↔ key x = key y := by
  simp only [equal,key,beq_iff_eq,Bool.and_eq_true,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,congrArg digest h.2⟩,h.2⟩⟩

theorem independent (f g : Values → Nat) (x y : Element) : equal f x y = equal g x y := by
  apply Bool.eq_iff_iff.mpr
  rw [compare,compare]

theorem trimmed (x : Option Nat) : (trim x).getD 0 = x.getD 0 := by
  rw [trim];split <;> simp_all

theorem unchanged (x : Element) : values (construct x) = values x := by
  simp [values,construct,trimmed]

theorem accountFlag (x : Element) :
    (construct x).account.isSome = decide (x.account.getD 0 ≠ 0) := by
  rcases x with ⟨_|n,_,_⟩
  · rfl
  by_cases h : n = 0 <;> simp [construct,trim,h]

theorem observed (f : Values → Nat) (x y : Element) :
    equal f (construct x) (construct y) = true ↔ values x = values y := by
  rw [compare,key,key,Prod.mk.injEq,unchanged,unchanged,accountFlag,accountFlag]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have u : x.account.getD 0 = y.account.getD 0 := congrArg Prod.fst h
  rw [u]

theorem same_value (f : Values → Nat) :
    let a := RouteBuild.account 84
    let b : Element := ⟨some 84,some (.currency 0),none⟩
    equal f (construct a) (construct b) = true ∧
      encode [[a]] ≠ encode [[b]] ∧ RouteBuild.legal false a ≠ RouteBuild.legal false b := by
  dsimp only
  rw [observed]
  exact ⟨rfl,by decide,by decide⟩

def allEqual (f : Values → Nat) : List Element → List Element → Bool
  | [],[] => true
  | x :: xs,y :: ys => equal f (construct x) (construct y) && allEqual f xs ys
  | _,_ => false

theorem paths (f : Values → Nat) (p q : List Element) :
    allEqual f p q = true ↔
      p.map values = q.map values := by
  induction p generalizing q with
  | nil => cases q <;> simp [allEqual]
  | cons a p ih => cases q <;> simp [allEqual,observed,ih]

end XRPL.PathCompare
