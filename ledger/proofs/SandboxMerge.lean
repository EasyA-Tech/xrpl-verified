import SandboxOwners

namespace XRPL.SandboxMerge
open Sandbox

theorem right_none (f : α → α → α) (x : Option α) : lift f x none = x := by
  cases x <;> rfl

theorem lift_assoc (f : α → α → α) (h : ∀ x y z, f (f x y) z = f x (f y z))
    (x y z : Option α) : lift f (lift f x y) z = lift f x (lift f y z) := by
  cases x <;> cases y <;> cases z <;> simp [lift,h]

theorem holder_assoc (x y z : Adjustment) :
    holder (holder x y) z = holder x (holder y z) := by simp [holder,Nat.add_assoc]

theorem line_assoc (x y z : IOU) :
    line (line x y) z = line x (line y z) := by simp [line,Nat.add_assoc]

theorem issuer_assoc (x y z : Issuer) :
    issuer (issuer x y) z = issuer x (issuer y z) := by
  simp [issuer,Nat.add_assoc,lift_assoc holder holder_assoc]

theorem left (x : Table) : combine {} x = x := rfl

theorem right (x : Table) : combine x {} = x := by
  simp [combine,right_none]

theorem assoc (x y z : Table) :
    combine (combine x y) z = combine x (combine y z) := by
  simp [combine,lift_assoc line line_assoc,lift_assoc issuer issuer_assoc,
    lift_assoc top SandboxOwners.assoc]

theorem accumulate (x : Table) (xs : List Event) :
    xs.foldl (fun t e => combine t (record e)) x = combine x (layer xs) := by
  induction xs generalizing x with
  | nil => exact (right _).symm
  | cons e es ih =>
    unfold layer
    rw [List.foldl_cons,List.foldl_cons,left,ih,ih (record e),assoc]

theorem split_layer (xs ys : List Event) :
    layer (xs ++ ys) = combine (layer xs) (layer ys) := by
  unfold layer
  rw [List.foldl_append,accumulate _ ys]
  rfl

theorem one (e : Event) : layer [e] = record e := rfl

def projects (q : Table → Option Adjustment) :=
  ∀ p c, q (combine p c) = lift holder (q p) (q c)

theorem lines (a b c : Nat) : projects (fun s => adjust s a b c) := by
  intro x y
  simp only [adjust,combine]
  cases x.lines (key a b c) <;> cases y.lines (key a b c) <;>
    by_cases h : a < b <;> simp [lift,holder,line,h]

theorem tokens (a : Nat) (t : Token) : projects (fun s => token s a t) := by
  intro x y
  simp only [token,combine]
  cases x.tokens t <;> cases y.tokens t <;>
    by_cases h : a = t.issuer <;> simp [lift,holder,issuer,h,right_none]
  exact (right_none holder _).symm

theorem own (t : Token) : projects (fun s => selfIssue s t) := by
  intro x y
  simp only [selfIssue,combine]
  cases x.tokens t <;> cases y.tokens t <;> simp [lift,issuer,holder]

theorem owner_apply (p c : Table) (xs : List Table) (a : Nat) (cur : Counts) :
    owner (combine p c :: xs) a cur = owner (c :: p :: xs) a cur := by
  unfold owner
  cases hp : p.counts a <;> cases hc : c.counts a <;> simp [combine,lift,hp,hc]
  rename_i i j
  rw [SandboxOwners.assoc, SandboxOwners.commute i j]

theorem owner_flat (pre post : List Table) (p c : Table) (a : Nat) (cur : Counts) :
    owner (pre ++ combine p c :: post) a cur = owner (pre ++ c :: p :: post) a cur := by
  unfold owner
  rw [List.foldl_append,List.foldl_append]
  exact owner_apply p c post a _

end XRPL.SandboxMerge
