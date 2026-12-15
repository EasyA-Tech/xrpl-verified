import StepNear
import StepCache

/-! BookStep.cpp 1605–1642 with mixed XRP, MPT and IOU cache fields.
The next cache is the observed result of fwdImp, absent on FlowException. -/
namespace XRPL.StepNearCache
open StepNear (Amount checkNear)
open BookStep (Amounts)

inductive Kind
  | xrp
  | mpt
  | iou
  deriving DecidableEq, Repr

def Value : Kind → Type
  | .xrp | .mpt => Nat
  | .iou => Amount

def empty : (k : Kind) → Value k
  | .xrp | .mpt => (0 : Nat)
  | .iou => StepNear.zero

def near : (k : Kind) → Value k → Value k → Bool
  | .xrp | .mpt => fun (a b : Nat) => a == b
  | .iou => checkNear

abbrev Cache (i o : Kind) := Value i × Value o

variable {i o : Kind}

def check (old next : Option (Cache i o)) : Bool × Value o :=
  match old,next with
  | some x,some y => (near i x.1 y.1 && near o x.2 y.2,y.2)
  | _,_ => (false,empty o)

theorem near_refl (a : Value i) : near i a a = true := by
  cases i
  · exact beq_self_eq_true _
  · exact beq_self_eq_true _
  · exact StepNear.same _

theorem same (a : Cache i o) : check (some a) (some a) = (true,a.2) := by
  simp [check,near_refl]

theorem success {old next : Option (Cache i o)} :
    (check old next).1 = true ↔ ∃ x y, old = some x ∧ next = some y ∧
      near i x.1 y.1 = true ∧ near o x.2 y.2 = true := by
  cases old <;> cases next <;> simp [check]

theorem report (x y : Cache i o) : (check (some x) (some y)).2 = y.2 := rfl

theorem absent (next : Option (Cache i o)) :
    check none next = (false,empty o) := by cases next <;> rfl

theorem failed (old : Option (Cache i o)) :
    check old none = (false,empty o) := by cases old <;> rfl

def embed : (i : Kind) → Nat → Value i
  | .xrp | .mpt => id
  | .iou => fun n => ⟨n,0⟩

def pair (i o : Kind) (a : Amounts) : Cache i o := (embed i a.pay,embed o a.get)

theorem integral (hi : i ≠ .iou) (ho : o ≠ .iou) (x y : Option Amounts) :
    check (x.map (pair i o)) (y.map (pair i o)) =
    Prod.map id (embed o) (StepCache.check x y) := by
  cases i <;> cases o <;> try contradiction
  all_goals cases x <;> cases y <;> rfl

theorem mixed {x y : Amount} {p q : Nat} (hx : StepNear.Bounded x)
    (hy : StepNear.Bounded y) (h : -20 ≤ y.exponent) :
    (check (i := .xrp) (o := .iou) (some (p,x)) (some (q,y))).1 = true ↔
    p = q ∧ (x.exponent-y.exponent).natAbs ≤ 1 ∧
      (1000*StepNear.diff x y ≤ StepNear.den x y ∨
        1000*StepNear.diff x y = StepNear.den x y + 1 ∧ 2^63 ≤ 1192*StepNear.den x y) := by
  simp only [check,near,Bool.and_eq_true,beq_iff_eq,StepNear.sharp hx hy h]

end XRPL.StepNearCache
