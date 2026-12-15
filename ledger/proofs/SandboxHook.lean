import SandboxRecord

namespace XRPL.SandboxHook
open Sandbox SandboxMerge
abbrev Query := Table → Option Adjustment

def fold (q : Query) (xs : List Table) (z : Total) := xs.foldl (fun x s => add x (q s)) z
def bill (q : Query) (xs : List Table) :=
  ((xs.filterMap q).map Adjustment.debit).sum

def Higher (x y : Total) :=
  x.delta = y.delta ∧ x.last = y.last ∧ x.lowest ≤ y.lowest

variable {q : Query} {x y : Total} {xs ys : List Table}

theorem charge (q : Query) (xs : List Table) (x : Total) :
    (fold q xs x).delta = x.delta + bill q xs := by
  induction xs generalizing x with
  | nil => simp [fold,bill]
  | cons t ts ih =>
    unfold fold bill at *
    rw [List.foldl_cons,ih]
    cases h : q t <;> simp [h,add,Nat.add_assoc]

theorem cap (q : Query) (xs : List Table) (x : Total) (n : Int) :
    n ≤ (fold q xs x).lowest ↔ n ≤ x.lowest ∧
      ∀ s ∈ xs, ∀ v, q s = some v → n ≤ v.original := by
  induction xs generalizing x with
  | nil => simp [fold]
  | cons t ts ih =>
    unfold fold at *
    rw [List.foldl_cons,ih]
    cases h : q t <;> simp [h,add,Int.le_min,and_assoc]
    exact ⟨fun v => ⟨v.2.1,v.1,v.2.2⟩,fun v => ⟨v.2.1,v.1,v.2.2⟩⟩

theorem last (q : Query) (xs : List Table) (x : Total) :
    (fold q xs x).last = (((xs.filterMap q).getLast?).map Adjustment.original).getD x.last := by
  induction xs generalizing x with
  | nil => rfl
  | cons t ts ih =>
    unfold fold at *
    rw [List.foldl_cons,ih]
    cases h : q t <;> simp only [h,add,List.filterMap_cons]
    cases ts.filterMap q <;> rfl

theorem monotone (h : Higher x y) (q : Query) (xs : List Table) :
    Higher (fold q xs x) (fold q xs y) := by
  obtain ⟨u,v,w⟩ := h
  have c := (cap q xs x (fold q xs x).lowest).mp (Int.le_refl _)
  exact ⟨by rw [charge,charge,u],by rw [last,last,v],
    (cap q xs y _).mpr ⟨Int.le_trans c.1 w,c.2⟩⟩

theorem merged (h : projects q) (p c : Table) (x : Total) :
    Higher (add (add x (q c)) (q p)) (add x (q (combine p c))) := by
  rw [h]
  cases q p <;> cases q c <;> simp [lift,holder,add,Higher] <;> omega

theorem apply_at (h : projects q) (p c : Table) (xs ys : List Table) (n : Int) :
    Higher (total (xs ++ c :: p :: ys) q n) (total (xs ++ combine p c :: ys) q n) := by
  unfold total
  rw [List.foldl_append,List.foldl_append]
  exact monotone (merged h p c _) q ys

theorem relaxation (h : Higher x y) (n : Int) :
    available n x ≤ available n y ∧
    (available n x = available n y ↔ available n y ≤ x.lowest) := by
  unfold available
  unfold Higher at h
  omega

theorem iou_apply (p c : Table) (xs ys : List Table) (a b k : Nat) (n : Int) :
    iou (xs ++ c :: p :: ys) a b k n ≤ iou (xs ++ combine p c :: ys) a b k n := by
  have h := (relaxation (apply_at (lines a b k) p c xs ys n) n).1
  unfold iou
  dsimp only
  split <;> omega

theorem mpt_apply (p c : Table) (xs ys : List Table) (a : Nat) (t : Token) (n : Int) :
    mpt (xs ++ c :: p :: ys) a t n ≤ mpt (xs ++ combine p c :: ys) a t n := by
  have h := (relaxation (apply_at (tokens a t) p c xs ys n) n).1
  exact Int.toNat_le_toNat h

theorem self_apply (p c : Table) (xs ys : List Table) (t : Token) (n : Int) :
    self (xs ++ c :: p :: ys) t n = self (xs ++ combine p c :: ys) t n := by
  obtain ⟨u,v,_⟩ := apply_at (own t) p c xs ys n
  simp only [self,u,v]

theorem lower (q : Query) (xs : List Table) (n : Int) :
    let v := available n (total xs q n)
    v ≤ n ∧ ∀ s ∈ xs, ∀ d, q s = some d → v ≤ d.original := by
  have u := hook_bound n (total xs q n)
  exact ⟨u.1,((cap q xs _ _).mp u.2.2).2⟩

theorem xrp_bound (xs : List Table) (a k : Nat) (n : Int) :
    0 ≤ iou xs a 0 k n ∧ iou xs a 0 k n ≤ max 0 n := by
  have h := (lower (fun s => adjust s a 0 k) xs n).1
  simp only [iou,if_true]
  omega

theorem mpt_bound (xs : List Table) (a : Nat) (t : Token) (n : Int) :
    mpt xs a t n ≤ n.toNat :=
  Int.toNat_le_toNat (lower (fun s => token s a t) xs n).1

end XRPL.SandboxHook
