import SandboxHook

/-! Layer consistency is a condition on a single account observation.
Empty layers do not change its balance. Net inflows can be arbitrary. -/
namespace XRPL.SandboxBalance
open Sandbox SandboxMerge SandboxHook
variable {q : Query} {xs ys : List Table} {now initial : Int}

def Consistent (q : Query) : List Table → Int → Int → Prop
  | [],n,i => n = i
  | s :: ss,n,i => match q s with
    | none => Consistent q ss n i
    | some v => v.original - v.debit ≤ n ∧ Consistent q ss v.original i

theorem walk (h : Consistent q xs now initial) (z : Total)
    (start : z.last = now) (limit : now - z.delta ≤ z.lowest) :
    let u := fold q xs z
    u.last = initial ∧ initial - u.delta ≤ u.lowest ∧
      initial - u.delta ≤ now - z.delta := by
  induction xs generalizing z now with
  | nil =>
    rw [Consistent] at h
    subst now
    exact ⟨start,limit,Int.le_refl _⟩
  | cons s ss ih =>
    rw [Consistent] at h
    unfold fold
    rw [List.foldl_cons]
    cases e : q s with
    | none =>
      rw [e] at h
      exact ih h z start limit
    | some v =>
      rw [e] at h
      obtain ⟨ok,rest⟩ := h
      have next := ih rest (add z (some v)) rfl (by simp only [add]; omega)
      simp only [add] at next
      exact ⟨next.1,next.2.1,Int.le_trans next.2.2 (by omega)⟩

theorem exact_debits (h : Consistent q xs now initial) :
    let z := total xs q now
    z.last = initial ∧ z.delta = bill q xs ∧
    available now z = initial - bill q xs := by
  have a := walk h ⟨0,now,now⟩ rfl (by simp)
  have b := charge q xs ⟨0,now,now⟩
  simp only [Nat.zero_add] at b
  change (total xs q now).delta = bill q xs at b
  have v : initial - (total xs q now).delta ≤ (total xs q now).lowest := a.2.1
  have w : initial - (total xs q now).delta ≤ now - (0 : Nat) := a.2.2
  refine ⟨a.1,b,?_⟩
  have z : (total xs q now).last = initial := a.1
  unfold available
  omega

theorem iou_no_reuse {a b c : Nat} (h : Consistent (fun s => adjust s a b c) xs now initial) :
    let out := initial - bill (fun s => adjust s a b c) xs
    iou xs a b c now = if b = 0 then max 0 out else out := by
  simp only [iou,(exact_debits h).2.2]

theorem mpt_no_reuse {a : Nat} {t : Token} (h : Consistent (fun s => token s a t) xs now initial) :
    mpt xs a t now = (initial - bill (fun s => token s a t) xs).toNat := by
  simp only [mpt,(exact_debits h).2.2]

theorem stable (f : projects q) (p c : Table) (xs ys : List Table)
    (h : Consistent q (xs ++ c :: p :: ys) now initial) :
    available now (total (xs ++ combine p c :: ys) q now) =
      available now (total (xs ++ c :: p :: ys) q now) := by
  have order := apply_at f p c xs ys now
  have low := (relaxation order now).1
  have high := (hook_bound now (total (xs ++ combine p c :: ys) q now)).2.1
  obtain ⟨eq,d,v⟩ := exact_debits h
  rw [← order.1,← order.2.1,eq,d,← v] at high
  exact Int.le_antisymm high low

theorem iou_stable {a b k : Nat} (p c : Table)
    (h : Consistent (fun s => adjust s a b k) (xs ++ c :: p :: ys) now initial) :
    iou (xs ++ combine p c :: ys) a b k now = iou (xs ++ c :: p :: ys) a b k now := by
  simp only [iou,stable (lines a b k) p c xs ys h]

theorem mpt_stable {a : Nat} {t : Token} (p c : Table)
    (h : Consistent (fun s => token s a t) (xs ++ c :: p :: ys) now initial) :
    mpt (xs ++ combine p c :: ys) a t now = mpt (xs ++ c :: p :: ys) a t now := by
  simp only [mpt,stable (tokens a t) p c xs ys h]

theorem consistency_preserved (f : projects q) (p c : Table)
    (h : Consistent q (xs ++ c :: p :: ys) now initial) :
    Consistent q (xs ++ combine p c :: ys) now initial := by
  induction xs generalizing now with
  | nil =>
    simp only [List.nil_append,Consistent,f p c] at h ⊢
    cases a : q p <;> cases b : q c <;> simp [a,b,lift,holder] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact ⟨by omega,h.2.2⟩
  | cons t ts ih =>
    rw [List.cons_append,Consistent] at h ⊢
    cases a : q t <;> rw [a] at h
    · exact ih h
    · exact ⟨h.1,ih h.2⟩

end XRPL.SandboxBalance
