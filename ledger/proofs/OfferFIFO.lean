import OfferHistory

/-! At each individual book page the surviving entries retain chronological
    arrival order, including the open-side page of a hybrid order. -/
namespace XRPL.OfferFIFO
open OfferState OfferCall OfferBook
open OfferCancel (Ref refs bookRef)
open OfferIndex (number)

noncomputable def arrived (s : State) (a : Event) (q : Ref) : List Nat :=
  match put s a with
  | none => []
  | some e => if q ∈ refs (order e).row then [number (index e)] else []

noncomputable def arrivals (s : State) (q : Ref) : List Event → List Nat
  | [] => []
  | a::es => arrived s a q ++ arrivals (step s a) q es

variable {s : State} {D : Scope} {es : List Event} {a : Event}
  {q : Ref} {i : Nat}

theorem incoming : i ∈ arrived s a q ↔
    ∃ e, a = .create e ∧ Created s e ∧ q ∈ refs (order e).row ∧ i = number (index e) := by
  constructor
  · intro h
    unfold arrived at h
    split at h
    · contradiction
    · next e p =>
      split at h
      · next mem =>
        obtain ⟨eq,good⟩ := created_iff.mp p
        exact ⟨e,eq,good,mem,List.mem_singleton.mp h⟩
      contradiction
  · rintro ⟨e,eq,y,h,ni⟩
    have hit : put s a = some e := created_iff.mpr ⟨eq,y⟩
    rw [arrived,hit]
    exact show i ∈ (if q ∈ refs (order e).row then [number (index e)] else []) from
      by rw [if_pos h]; exact List.mem_singleton.mpr ni

theorem single (good : Sound D s) (ad : OK D s a) (d k : Nat) :
    ((step s a).pages (.book d k)).Sublist (s.pages (.book d k) ++ arrived s a (.book d k)) := by
  have shrunk := (prestate good ad.1).2.2 (Ref.book d k)
  cases h : put s a with
  | none => simpa only [step,arrived,h,List.append_nil] using shrunk
  | some e =>
    obtain ⟨_,_,apart,_,_⟩ := ad.2 e h
    have nd : (refs (order e).row).Nodup := OfferBuild.unique apart
    rw [step,arrived,h]
    change (OfferPages.insert (base s a).pages (number (index e)) (refs (order e).row)
        (.book d k)).Sublist (_ ++ if Ref.book d k ∈ refs (order e).row then _ else _)
    by_cases mem : Ref.book d k ∈ refs (order e).row
    · rw [OfferPages.appended nd mem,if_pos mem]
      exact shrunk.append_right _
    rw [OfferPages.other mem,if_neg mem,List.append_nil]
    exact shrunk

theorem order (good : Sound D s) (ad : Ready D s es) (d k : Nat) :
    ((run s es).pages (.book d k)).Sublist (s.pages (.book d k) ++ arrivals s (.book d k) es) := by
  induction es generalizing s with
  | nil => simp [run,arrivals]
  | cons a es ih =>
    rw [arrivals,← List.append_assoc]
    exact (ih (preserved good ad.1) ad.2).trans ((single good ad.1 d k).append_right _)

theorem filter_sublist {ys xs : List Nat} (sub : ys.Sublist xs) (nd : xs.Nodup) :
    xs.filter (fun i => ys.contains i) = ys := by
  induction sub with
  | slnil => rfl
  | @cons l m a sub ih =>
    obtain ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    have off : a ∉ l := fun h => notin (sub.subset h)
    have skip : l.contains a ≠ true := fun eq => off (List.contains_iff_mem.mp eq)
    rw [List.filter_cons,if_neg skip,ih uniq]
  | @cons₂ l m a sub ih =>
    obtain ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    have same : m.filter (fun i => (a::l).contains i) = m.filter (fun i => l.contains i) := by
      apply List.filter_congr
      intro i hi
      have ne : a ≠ i := fun eq => notin (eq.symm ▸ hi)
      simp [List.contains_cons,ne,Ne.symm ne]
    simp only [List.filter_cons,show (a::l).contains a = true by simp,if_true,same,ih uniq]

theorem fifo (good : Sound D s) (ad : Ready D s es) {d k : Nat}
    (distinct : (s.pages (.book d k) ++ arrivals s (.book d k) es).Nodup) :
    (s.pages (.book d k) ++ arrivals s (.book d k) es).filter
      (fun i => ((run s es).pages (.book d k)).contains i) = (run s es).pages (.book d k) :=
  filter_sublist (order good ad d k) distinct


end XRPL.OfferFIFO
