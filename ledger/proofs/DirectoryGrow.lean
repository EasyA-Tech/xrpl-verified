import DirectoryLinks
import CommonStages

/-! Selection of the last page or a fresh numeric successor and preservation of links. -/
namespace XRPL.DirectoryGrow
open DirectoryChain
open DirectoryLinks (linked)
variable {fixed : Bool} {d : Dir} {s t : State} {p q i j : Nat}

def usable (s : State) (p : Nat) :=
  (s.indexes p).length < 32 ∧ p < 2^64 ∧
  (p = 0 ∨ p ∈ s.pages ∨ ∀ q ∈ s.pages, q < p)

theorem maximum (ok : Valid s) :
    (back s.pages = 0 ∨ back s.pages ∈ s.pages) ∧ back s.pages < 2^64 ∧
    ∀ q ∈ s.pages, q ≤ back s.pages := by
  cases e : s.pages.getLast? with
  | none =>
    have h := List.getLast?_eq_none_iff.mp e
    simp [back,h]
  | some m =>
    have hit := List.mem_of_getLast? e
    have small := (ok.width _ hit).2
    obtain ⟨xs,h⟩ := List.getLast?_eq_some_iff.mp e
    have ordered := ok.ordered
    rw [h,List.pairwise_append] at ordered
    simp only [back,e,Option.getD_some]
    refine ⟨.inr hit,small,?_⟩
    intro q hq
    rw [h,List.mem_append,List.mem_singleton] at hq
    rcases hq with mem|rfl
    · exact Nat.le_of_lt (ordered.2.2 q mem m (by simp))
    · exact Nat.le_refl _

theorem word_limit (n : Nat) (bounded : n < 2^64) :
    n+1 < limit fixed ↔ ((n+1) % 2^64 ≠ 0 ∧
      (fixed = false → (n+1) % 2^64 < 262144)) := by
  cases fixed <;> simp [limit] <;> omega

theorem full_iff : choose fixed s = none ↔
    s.alive = true ∧ 32 ≤ (s.indexes (back s.pages)).length ∧ limit fixed ≤ back s.pages+1 := by
  simp [choose,CommonStages.ite_eq_iff,Nat.not_lt]

theorem last_open (ok : Valid s) (room : (s.indexes (back s.pages)).length < 32) :
    choose fixed s = some (back s.pages) := by
  cases h : s.alive <;> simp [choose,h,room]
  simp [back,(ok.absent h).1]

theorem selected (ok : Valid s) (pick : choose fixed s = some p) : usable s p := by
  obtain ⟨hit,width,last⟩ := maximum ok
  unfold choose at pick
  dsimp only at pick
  split at pick
  · next off =>
    cases pick
    have h := ok.absent (by simpa using off)
    simp [usable,h.2]
  · split at pick
    · next space =>
      cases pick
      exact ⟨space,width,hit.imp_right Or.inl⟩
    · split at pick
      · next fits =>
        cases pick
        have absent : back s.pages+1 ∉ s.pages :=
          fun h => (Nat.not_succ_le_self _) (last _ h)
        have vacant : s.indexes (back s.pages+1) = [] :=
          Decidable.byContradiction (fun h => absent ((ok.present _ (by omega)).mpr h))
        refine ⟨by simp [vacant],?_,.inr (.inr (fun q h => Nat.lt_succ_of_le (last _ h)))⟩
        cases fixed <;> simp [limit] at fits <;> omega
      · contradiction

theorem successful : add fixed d s i = .ok p t ↔
    choose fixed s = some p ∧ i ∉ s.indexes p ∧ t = DirectoryChain.insert d s p i := by
  cases h : choose fixed s with
  | none => simp [add,h]
  | some n =>
    by_cases eq : n = p
    · subst n
      by_cases mem : i ∈ s.indexes p <;> simp [add,h,mem,eq_comm (a := t)]
    · by_cases mem : i ∈ s.indexes n <;> simp [add,h,mem,eq]

theorem valid (ok : Valid s) (pick : choose fixed s = some p)
    (fresh : i ∉ s.indexes p) : Valid (DirectoryChain.insert d s p i) := by
  obtain ⟨space,width,bound⟩ := selected ok pick
  have perm := OfferPages.placed (d.ref p) (s.indexes p) i
  have filled : OfferPages.put (d.ref p) (s.indexes p) i ≠ [] := by
    have h := perm.length_eq
    intro bad
    rw [bad] at h
    simp at h
  constructor
  · simp [DirectoryChain.insert]
  · simp only [DirectoryChain.insert]
    split
    · exact ok.ordered
    next new =>
      have high := (bound.resolve_left (fun h => new (.inl h))).resolve_left
        (fun h => new (.inr h))
      simpa [List.pairwise_append,ok.ordered] using high
  · intro q mem
    simp only [DirectoryChain.insert] at mem
    split at mem
    · exact ok.width q mem
    next new =>
      rw [List.mem_append,List.mem_singleton] at mem
      rcases mem with h|rfl
      · exact ok.width _ h
      · exact ⟨Nat.pos_of_ne_zero (fun h => new (.inl h)),width⟩
  · intro q nz
    by_cases eq : q = p
    · subst q
      simp only [DirectoryChain.insert,DirectoryChain.write,if_true]
      split
      · next h => exact iff_of_true (h.resolve_left nz) filled
      · simp [filled]
    · simp only [DirectoryChain.insert,DirectoryChain.write,if_neg eq]
      split <;> simp [eq,ok.present q nz]
  · intro q
    by_cases eq : q = p
    · subst q
      simp only [DirectoryChain.insert,DirectoryChain.write,if_true]
      exact ⟨perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,(ok.capacity p).1⟩),
        by rw [perm.length_eq,List.length_cons];omega⟩
    · simpa [DirectoryChain.insert,DirectoryChain.write,eq] using ok.capacity q

theorem added (ok : Valid s) (h : add fixed d s i = .ok p t) : Valid t := by
  obtain ⟨pick,fresh,rfl⟩ := successful.mp h
  exact valid ok pick fresh

theorem contents (h : add fixed d s i = .ok p t) (q : Nat) :
    t.indexes q = if q = p then OfferPages.put (d.ref p) (s.indexes p) i else s.indexes q := by
  rw [(successful.mp h).2.2]
  rfl

theorem found (h : add fixed d s i = .ok p t) :
    j ∈ t.indexes q ↔ j ∈ s.indexes q ∨ (q = p ∧ j = i) := by
  rw [contents h]
  split
  · next same => simp [(OfferPages.placed _ _ _).mem_iff,same,or_comm]
  · next diff => simp [diff]

theorem retrieved (ok : Valid s) (h : add fixed d s i = .ok p t) :
    j ∈ DirectoryLinks.entries t ↔ j ∈ DirectoryLinks.entries s ∨ j = i := by
  rw [DirectoryLinks.complete (added ok h),DirectoryLinks.complete ok]
  simp only [found h]
  constructor
  · rintro ⟨q,old|new⟩
    · exact .inl ⟨q,old⟩
    · exact .inr new.2
  · rintro (⟨q,old⟩|eq)
    · exact ⟨q,.inl old⟩
    · exact ⟨p,.inr ⟨rfl,eq⟩⟩

theorem separate (old : Separate s) (absent : ∀ q, i ∉ s.indexes q)
    (h : add fixed d s i = .ok p t) : Separate t := by
  intro j q r a b
  rcases (found h).mp a with oldA|⟨rfl,rfl⟩ <;>
    rcases (found h).mp b with oldB|⟨rfl,same⟩
  · exact old j q r oldA oldB
  · rw [same] at oldA
    exact (absent _ oldA).elim
  · exact (absent _ oldB).elim
  · rfl

theorem new_page (ok : Valid s) (h : add fixed d s i = .ok p t)
    (full : (s.indexes (back s.pages)).length = 32) :
    p = back s.pages + 1 ∧ t.pages = s.pages ++ [p] ∧
    linked t (back s.pages) p ∧ linked t p 0 ∧ t.indexes p = [i] := by
  obtain ⟨pick,fresh,eq⟩ := successful.mp h
  have root : s.alive = true := by
    cases seen : s.alive with
    | true => rfl
    | false =>
      obtain ⟨nil,empty⟩ := ok.absent seen
      simp [nil,back,empty] at full
  simp only [choose,root,Bool.not_true,Bool.false_eq_true,if_false,full,
    Nat.lt_irrefl] at pick
  split at pick
  case isFalse => contradiction
  have id := (Option.some.inj pick).symm
  have nz : p ≠ 0 := by omega
  have absent : p ∉ s.pages := fun hit => by have := (maximum ok).2.2 _ hit;omega
  have vacant : s.indexes p = [] :=
    Decidable.byContradiction (fun bad => absent ((ok.present _ nz).mpr bad))
  have pages : t.pages = s.pages ++ [p] := by simp [eq,DirectoryChain.insert,nz,absent]
  have placed := added ok h
  have last := DirectoryLinks.across (xs := s.pages ++ [p]) (ys := []) placed
    (by simpa using pages)
  refine ⟨id,pages,DirectoryLinks.across placed pages,?_,?_⟩
  · simpa [back,front] using last
  · rw [contents h,if_pos rfl,vacant]
    simpa using OfferPages.placed (d.ref p) [] i

theorem existing_page (ok : Valid s) (h : add fixed d s i = .ok p t)
    (room : (s.indexes (back s.pages)).length < 32) :
    p = back s.pages ∧ t.pages = s.pages ∧ t.alive = true := by
  obtain ⟨pick,_,eq⟩ := successful.mp h
  rw [last_open ok room] at pick
  have page := (Option.some.inj pick).symm
  refine ⟨page,?_,by rw [eq];rfl⟩
  rw [eq,page]
  simp [DirectoryChain.insert,(maximum ok).1]

theorem amendment (r : Activation.Rules) :
    limit (Activation.enabled r AmendmentTable.fixDirectoryLimit.id) =
      if Activation.enabled r AmendmentTable.fixDirectoryLimit.id then 2^64 else 262144 := rfl

theorem at_legacy_boundary (root : s.alive = true) (tail : back s.pages = 262143)
    (full : (s.indexes 262143).length = 32) :
    choose false s = none ∧ choose true s = some 262144 := by
  simp [choose,root,tail,full,limit]

theorem overflow (root : s.alive = true) (tail : back s.pages = 2^64-1)
    (full : (s.indexes (2^64-1)).length = 32) :
    choose fixed s = none := by
  cases fixed <;> simp [choose,root,tail,full,limit]


end XRPL.DirectoryGrow
