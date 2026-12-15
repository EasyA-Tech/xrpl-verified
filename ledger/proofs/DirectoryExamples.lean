import DirectoryOrder

/-! Valid directories at both page limits, plus non-consecutive links. -/
namespace XRPL.DirectoryExamples
open DirectoryChain

def sparse (n : Nat) : State :=
  ⟨true,[n],fun p => if p = n then List.range 32 else []⟩

theorem valid_sparse {n : Nat} (room : 0 < n ∧ n < 2^64) : Valid (sparse n) := by
  constructor
  · simp [sparse]
  · simp [sparse]
  · simpa [sparse]
  · intro p _
    by_cases h : p = n <;> simp [sparse,h]
  · intro p
    by_cases h : p = n <;> simp [sparse,h,List.nodup_range]

theorem sparse_unique (n : Nat) : Separate (sparse n) := by
  intro i p q hp hq
  by_cases h : p = n <;> by_cases k : q = n <;> simp_all [sparse]

theorem old_full :
    Valid (sparse 262143) ∧
    add false (.book 5) (sparse 262143) 32 = .full ∧
    add true (.book 5) (sparse 262143) 32 =
      .ok 262144 (DirectoryChain.insert (.book 5) (sparse 262143) 262144 32) := by
  refine ⟨valid_sparse (by decide),?_,?_⟩
  · rw [add,(DirectoryGrow.at_legacy_boundary (s := sparse 262143) rfl rfl
      (by simp [sparse])).1]
  · exact DirectoryGrow.successful.mpr
      ⟨(DirectoryGrow.at_legacy_boundary rfl rfl (by simp [sparse])).2,by simp [sparse],rfl⟩

theorem at_end (fixed : Bool) :
    Valid (sparse (2^64-1)) ∧ add fixed (.owner 7) (sparse (2^64-1)) 32 = .full := by
  refine ⟨valid_sparse (by decide),?_⟩
  rw [add,DirectoryGrow.overflow (s := sparse (2^64-1)) rfl rfl (by simp [sparse])]

def gap : State := ⟨true,[3,7,12],fun p =>
  if p = 3 then [40] else if p = 7 then [25] else if p = 12 then [14,72] else []⟩

theorem valid_gap : Valid gap := by
  constructor
  · simp [gap]
  · decide
  · decide
  · intro p _
    by_cases h : p = 3 <;> by_cases k : p = 7 <;> by_cases j : p = 12 <;>
      simp [gap,h,k,j]
  · intro p
    by_cases h : p = 3 <;> by_cases k : p = 7 <;> by_cases j : p = 12 <;>
      simp [gap,h,k,j]

theorem splice :
    let s := (remove gap 7 25 false).1
    Valid s ∧ s.pages = [3,12] ∧ DirectoryLinks.linked s 3 12 ∧
    DirectoryLinks.entries s = [40,14,72] ∧ choose true s = some 12 := by
  exact ⟨DirectoryShrink.valid valid_gap,rfl,⟨rfl,rfl⟩,rfl,rfl⟩

theorem owner_sorted :
    (DirectoryChain.insert (.owner 42) gap 12 11).indexes 12 = [11,14,72] ∧
    (DirectoryChain.insert (.book 42) gap 12 11).indexes 12 = [14,72,11] := by
  refine ⟨?_,rfl⟩
  change OfferPages.put (.owner 42 12) [14,72] 11 = _
  rw [← DirectoryOrder.lower_bound 42 12 _ [14,72] (by decide) (.refl _)]
  rfl

theorem retained_empty :
    let s := (remove (DirectoryChain.insert (.book 42) empty 0 11) 0 11 true).1
    s.alive = true ∧ s.pages = [] ∧ s.indexes 0 = [] ∧
    (emptyDirDelete s).2 = true ∧ (emptyDirDelete s).1.alive = false := by decide

theorem reports :
    (emptyDirDelete gap).2 = true ∧ (emptyDirDelete gap).1.alive = true ∧
    (emptyDirDelete (sparse 7)).2 = false ∧ (emptyDirDelete (sparse 7)).1.alive = true :=
  ⟨rfl,rfl,rfl,rfl⟩


end XRPL.DirectoryExamples
