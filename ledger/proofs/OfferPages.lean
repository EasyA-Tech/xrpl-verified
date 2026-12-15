import OfferDetach

/-! Project each directory page to its sequence of indexes. An unallocated
    page and a retained empty page both read as the empty list. -/
namespace XRPL.OfferPages
open OfferCancel

abbrev Pages := Ref → List Nat
def empty : Pages := fun _ => []
def Sound (s : Pages) := ∀ p, (s p).Nodup ∧ (s p).length ≤ 32

def remove : OfferDetach.Remove Pages := fun s p i =>
  (fun q => if q = p then (s q).erase i else s q, decide (i ∈ s p))

def put : Ref → List Nat → Nat → List Nat
  | .book .., l, i => l ++ [i]
  | .owner .., l, i => (i::l).mergeSort

def add (s : Pages) (p : Ref) (i : Nat) : Pages :=
  fun q => if q = p then put p (s q) i else s q

def insert (s : Pages) (i : Nat) : List Ref → Pages
  | [] => s
  | p::ps => insert (add s p i) i ps

def delete (s : Pages) (i : Nat) (ps : List Ref) : Pages :=
  fun q => if q ∈ ps then (s q).erase i else s q

def Ready (s : Pages) (i : Nat) (ps : List Ref) :=
  ps.Nodup ∧ ∀ p ∈ ps, i ∉ s p ∧ (s p).length < 32

def Present (s : Pages) (i : Nat) (ps : List Ref) :=
  ps.Nodup ∧ ∀ p ∈ ps, i ∈ s p

variable {s t : Pages} {p q : Ref} {ps : List Ref} {i j : Nat}

theorem initial : Sound empty := by simp [Sound,empty]

theorem placed (p : Ref) (l : List Nat) (i : Nat) : (put p l i).Perm (i::l) := by
  cases p with
  | owner => exact List.mergeSort_perm _ _
  | book => exact List.perm_append_singleton _ _

theorem sorted (a k : Nat) (l : List Nat) (i : Nat) :
    (put (.owner a k) l i).Pairwise (· ≤ ·) := by
  have sort := List.sorted_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (by simp; omega) (by simp; omega) (i::l)
  simpa only [decide_eq_true_eq] using sort

theorem single (s : Pages) (i : Nat) (p q : Ref) :
    j ∈ add s p i q ↔ j ∈ s q ∨ (q = p ∧ j = i) := by
  unfold add
  split
  · next eq => simp [(placed _ _ _).mem_iff,eq,or_comm]
  · next ne => simp [ne]

theorem added (s : Pages) (i : Nat) (ps : List Ref) (q : Ref) :
    j ∈ insert s i ps q ↔ j ∈ s q ∨ (q ∈ ps ∧ j = i) := by
  induction ps generalizing s with
  | nil => simp [insert]
  | cons p ps ih =>
    rw [insert,ih,single,List.mem_cons]
    simp only [or_and_right,or_assoc]

theorem other (away : q ∉ ps) : insert s i ps q = s q := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    have ne : q ≠ p := fun h => away (List.mem_cons.mpr (.inl h))
    have tail : q ∉ ps := fun h => away (List.mem_cons_of_mem _ h)
    rw [insert,ih tail,add,if_neg ne]

theorem order (unique : ps.Nodup) (mem : q ∈ ps) :
    insert s i ps q = put q (s q) i := by
  induction ps generalizing s with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp unique
    rw [insert]
    rcases List.mem_cons.mp mem with rfl|h
    · rw [other no,add,if_pos rfl]
    have ne : q ≠ p := fun eq => no (eq ▸ h)
    rw [ih nd h,add,if_neg ne]

theorem appended {d k : Nat} (unique : ps.Nodup) (mem : Ref.book d k ∈ ps) :
    insert s i ps (.book d k) = s (.book d k) ++ [i] := order unique mem

theorem insertion (good : Sound s) (valid : Ready s i ps) : Sound (insert s i ps) := by
  intro q
  by_cases h : q ∈ ps
  · rw [order valid.1 h]
    have eq := placed q (s q) i
    rw [eq.nodup_iff,eq.length_eq]
    exact ⟨List.nodup_cons.mpr ⟨(valid.2 q h).1,(good q).1⟩,(valid.2 q h).2⟩
  rw [other h]
  exact good q

theorem present (valid : Ready s i ps) : Present (insert s i ps) i ps :=
  ⟨valid.1,fun _ h => (added _ _ _ _).mpr (.inr ⟨h,rfl⟩)⟩

theorem erased (good : Sound s) :
    j ∈ delete s i ps q ↔ j ∈ s q ∧ ¬ (q ∈ ps ∧ j = i) := by
  unfold delete
  by_cases mem : q ∈ ps
  · rw [if_pos mem,(good q).1.erase_eq_filter]
    simp [mem]
  simp [mem]

theorem subsequence (s : Pages) (i : Nat) (ps : List Ref) (q : Ref) :
    (delete s i ps q).Sublist (s q) := by
  unfold delete
  split
  · exact List.erase_sublist
  exact List.Sublist.refl _

theorem deletion (good : Sound s) (i : Nat) (ps : List Ref) : Sound (delete s i ps) := by
  intro q
  have h := subsequence s i ps q
  exact ⟨h.nodup (good q).1,Nat.le_trans h.length_le (good q).2⟩

theorem delete_cons (no : p ∉ ps) :
    delete (remove s p i).1 i ps = delete s i (p::ps) := by
  funext q
  by_cases eq : q = p
  · simp [delete,remove,eq,no]
  simp [delete,remove,eq]

theorem erase_run (h : Present s i ps) :
    OfferDetach.run remove s i ps = some (delete s i ps) := by
  induction ps generalizing s with
  | nil => simp [OfferDetach.run,show delete s i [] = s by funext q; simp [delete]]
  | cons p ps ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h.1
    apply OfferDetach.run_cons.mpr
    refine ⟨by simp [remove,h.2 p List.mem_cons_self],?_⟩
    rw [← delete_cons no]
    apply ih
    refine ⟨nd,fun q m => ?_⟩
    have ne : q ≠ p := fun eq => no (eq ▸ m)
    simpa [remove,ne] using h.2 q (List.mem_cons_of_mem _ m)

theorem required (good : Sound s) (done : OfferDetach.run remove s i ps = some t) :
    Present s i ps := by
  induction ps generalizing s with
  | nil => simp [Present]
  | cons p ps ih =>
    obtain ⟨yes,tail⟩ := OfferDetach.run_cons.mp done
    have pass : i ∈ s p := of_decide_eq_true yes
    have ok : Sound (remove s p i).1 := by
      have eq : (remove s p i).1 = delete s i [p] := by funext q; simp [delete,remove]
      rw [eq]
      exact deletion good _ _
    obtain ⟨nd,all⟩ := ih ok tail
    have no : p ∉ ps := by
      intro h
      have bad := all p h
      simp only [remove,if_true] at bad
      exact (good p).1.not_mem_erase bad
    refine ⟨List.nodup_cons.mpr ⟨no,nd⟩,fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|h
    · exact pass
    have ne : q ≠ p := fun eq => no (eq ▸ h)
    simpa [remove,ne] using all q h

theorem exact_delete {r : Row} (good : Sound s) :
    (OfferDetach.result remove s r).code = 0 ↔ Present s r.index (refs r) := by
  rw [OfferDetach.result_iff]
  exact ⟨required good,fun ok => by
    have success := erase_run ok
    rw [(OfferDetach.result_success success).2]
    exact success⟩

theorem book_inverse {d k : Nat} (valid : Ready s i ps) :
    delete (insert s i ps) i ps (.book d k) = s (.book d k) := by
  by_cases mem : Ref.book d k ∈ ps
  · rw [delete,if_pos mem,appended valid.1 mem,List.erase_append_right _ (valid.2 _ mem).1]
    simp
  rw [delete,if_neg mem,other mem]


end XRPL.OfferPages
