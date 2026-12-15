import StepBounds

/-! A full callback trace respects the specified budget. Running totals
    match the selected amounts, including after a cache adjustment. -/
namespace XRPL.StepLedger
open StepPass
open StepTotal (fits tally valid plus)
open BookStep (Call Math Amounts)
variable {m : Math} {c : Config} {s : State} {a : Item} {xs : List Item}

def Good (c : Config) (s : State) :=
  valid s.total ∧ StepPass.measure c.direction s.total ≤ c.target ∧
  s.total = tally s.taken ∧ (s.error ≠ none → s.more = false)

def project (x : Call) := (x.key,x.inRate,x.outRate)
def trace (s : State) := s.taken.reverse.map project

theorem start (c : Config) : Good c {} := by
  refine ⟨by unfold valid fits; decide,?_,rfl,fun h => (h rfl).elim⟩
  cases c.direction <;> exact Nat.zero_le _

theorem used (ok : Good c s) (cap : fits c.target) (a : Item) :
    Good c (step m c s a) ∧
    (trace (step m c s a) = trace s ∨ trace (step m c s a) = trace s ++ [project a.call]) ∧
    s.total.pay ≤ (step m c s a).total.pay ∧ s.total.get ≤ (step m c s a).total.get := by
  rw [step]
  split
  · next more =>
    have clear : s.error = none := by
      cases eq : s.error with
      | none => rfl
      | some why =>
        have no := ok.2.2.2 (by rw [eq]; simp)
        exact (Bool.false_ne_true (no.symm.trans more)).elim
    cases hit : action m c s.total a with
    | done =>
      exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,fun _ => rfl⟩,.inl rfl,Nat.le_refl _,Nat.le_refl _⟩
    | failed why =>
      rw [advance]
      split
      · exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩,.inl rfl,Nat.le_refl _,Nat.le_refl _⟩
      exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,fun _ => rfl⟩,.inl rfl,Nat.le_refl _,Nat.le_refl _⟩
    | take u =>
      obtain ⟨same,safe,bound,_⟩ := StepBounds.next cap ok.2.1 hit
      refine ⟨⟨safe,bound,?_,fun h => (h clear).elim⟩,.inr ?_,Nat.le_add_right ..,Nat.le_add_right ..⟩
      · rw [advance]
        simp only [StepTotal.extend,ok.2.2.1]
      simp [trace,advance,project,same.1,same.2.1,same.2.2]
  exact ⟨ok,.inl rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem history (ok : Good c s) (cap : fits c.target) (xs : List Item) :
    Good c (run m c s xs) ∧
    (trace (run m c s xs)).Sublist (trace s ++ xs.map (fun z => project z.call)) ∧
    s.total.pay ≤ (run m c s xs).total.pay ∧ s.total.get ≤ (run m c s xs).total.get := by
  induction xs generalizing s with
  | nil => simp [run,ok]
  | cons x xs ih =>
    obtain ⟨now,h,left,right⟩ := used (m := m) ok cap x
    obtain ⟨done,tail,pay,get⟩ := ih now
    refine ⟨done,?_,Nat.le_trans left pay,Nat.le_trans right get⟩
    rw [List.map_cons]
    rcases h with same|plus'
    · rw [same] at tail
      exact tail.trans (List.Sublist.append_left (List.Sublist.cons _ (.refl _)) _)
    rw [plus',List.append_assoc,List.singleton_append] at tail
    exact tail

theorem bounded (cap : fits c.target) (xs : List Item) :
    let res := run m c {} xs
    res.total = tally res.taken ∧ valid res.total ∧
    StepPass.measure c.direction res.total ≤ c.target ∧
    (trace res).Sublist (xs.map (fun z => project z.call)) := by
  obtain ⟨ok,seq,_⟩ := history (m := m) (start c) cap xs
  exact ⟨ok.2.2.1,ok.1,ok.2.1,seq⟩

end XRPL.StepLedger
