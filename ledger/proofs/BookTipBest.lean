import BookTip

/-! The iterator considers every currently visible successor in the open
    interval, including empty directories and failed page observations. -/
namespace XRPL.BookTipBest
open BookTip

def Position (v : View) (ks : List Nat) (k d i : Nat) :=
  k ∈ ks ∧ v.first k = .hit d i ∧ ∀ j ∈ ks, Nonempty v j → k ≤ j

def Located (s : Cursor) (v : View) (k d i : Nat) :=
  Position v (candidates s v) k d i ∧ (step s v).tip = pick s v k d i

variable {s : Cursor} {v : View} {r : Option Nat} {ks : List Nat}
  {k d i : Nat}

theorem scan_hit (h : v.first k = .hit d i) :
    scan v r s (k::ks) = ⟨true,pick s v k d i,[k],r⟩ := by rw [scan,h]

theorem scan_skip (h : ¬ Nonempty v k) :
    scan v r s (k::ks) =
      let out := scan v r (advance s k (v.first k)) ks
      {out with tried := k::out.tried} := by
  cases hx : v.first k with
  | absent => simp [scan,hx]
  | empty => simp [scan,hx]
  | hit d i => exact False.elim (h ⟨d,i,hx⟩)

theorem pick_clear (s : Cursor) (v : View) (k d i : Nat) :
    pick (clear s) v k d i = pick s v k d i := by simp [pick,(clear_book s).2]

theorem scan_found :
    (scan v r s ks).found = true ↔ ∃ j ∈ ks, Nonempty v j := by
  induction ks generalizing s with
  | nil => simp [scan]
  | cons k ks ih =>
    by_cases h : Nonempty v k
    · obtain ⟨d,i,eq⟩ := h
      rw [scan_hit eq]
      exact ⟨fun _ => ⟨k,List.mem_cons_self,⟨d,i,eq⟩⟩,fun _ => rfl⟩
    · rw [scan_skip h]
      simp [ih,h]

theorem found_iff : (step s v).found = true ↔ ∃ k ∈ candidates s v, Nonempty v k :=
  scan_found

theorem unavailable : (step s v).found = false ↔
    ∀ k ∈ v.keys, s.book < k → k < s.limit → ¬ Nonempty v k := by
  rw [Bool.eq_false_iff,Ne,found_iff]
  simp only [eligible_iff,not_exists,not_and,and_imp]

theorem first_hit (ok : ks.Pairwise (· < ·)) (h : (scan v r s ks).found = true) :
    ∃ k d i, Position v ks k d i ∧ (scan v r s ks).tip = pick s v k d i := by
  induction ks generalizing s with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨small,sorted⟩ := List.pairwise_cons.mp ok
    by_cases head : Nonempty v k
    · obtain ⟨d,i,hit⟩ := head
      rw [scan_hit hit]
      refine ⟨k,d,i,⟨List.mem_cons_self,hit,?_⟩,rfl⟩
      intro j mem _
      rcases List.mem_cons.mp mem with rfl | hj
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (small j hj)
    · rw [scan_skip head] at h ⊢
      obtain ⟨a,b,c,⟨mem,hit,best⟩,eq⟩ := ih sorted h
      refine ⟨a,b,c,⟨List.mem_cons_of_mem _ mem,hit,?_⟩,eq⟩
      intro j hj seen
      rcases List.mem_cons.mp hj with rfl | hj
      · contradiction
      exact best j hj seen

theorem best (sv : Sorted v) (h : (step s v).found = true) :
    ∃ k d i, Located s v k d i := by
  have ok : (candidates s v).Pairwise (· < ·) := List.Pairwise.filter _ sv
  obtain ⟨k,d,i,good,eq⟩ := first_hit ok h
  rw [pick_clear] at eq
  exact ⟨k,d,i,good,eq⟩

theorem unique {a b c : Nat} (x : Located s v k d i) (y : Located s v a b c) :
    k = a ∧ d = b ∧ i = c := by
  obtain ⟨⟨hk,hit,least⟩,_⟩ := x
  obtain ⟨⟨ha,found,minimal⟩,_⟩ := y
  have same := Nat.le_antisymm (least a ha ⟨b,c,found⟩) (minimal k hk ⟨d,i,hit⟩)
  subst a
  exact ⟨rfl,Head.hit.inj (hit.symm.trans found)⟩

theorem selected (ok : Located s v k d i) :
    s.book < k ∧ k < s.limit ∧ (step s v).tip.valid = true ∧
    (step s v).tip.book + 1 = k ∧ (step s v).tip.limit = s.limit ∧
    (step s v).tip.dir = d ∧ (step s v).tip.index = i ∧
    (step s v).tip.entry = v.peek i ∧ (step s v).tip.quality = k % 2^64 := by
  obtain ⟨_,lo,hi⟩ := eligible_iff.mp ok.1.1
  rw [ok.2]
  exact ⟨lo,hi,rfl,Nat.sub_add_cancel (by omega),rfl,rfl,rfl,rfl,rfl⟩

theorem erase_next (ok : Located s v k d i) (u : View) :
    (step (step s v).tip u).erased = if v.peek i then some i else none := by
  rw [erased,ok.2]
  rfl

end XRPL.BookTipBest
