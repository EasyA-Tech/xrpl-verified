import FlowRound

/-! The loop takes the first eligible stop in the ranked queue.
    A dry reranking candidate also stops the scan before later fills. -/
namespace XRPL.FlowPriority
open FlowRound
variable {c : Context} {xs tail before : List Nat} {i : Nat}

def skipped (c : Context) (xs : List Nat) := ∀ j ∈ xs, judge c j = .skip

theorem prefix_scan (early : skipped c before) (xs : List Nat) :
    scan c (before ++ xs) =
      {scan c xs with visited := before ++ (scan c xs).visited} := by
  induction before with
  | nil => rfl
  | cons j js ih =>
    have head := early j (by simp)
    have rest : skipped c js := fun k h => early k (by simp [h])
    simp only [List.cons_append,scan,head,ih rest]

theorem fill : (scan c xs).best = some i ↔
    ∃ pre tail, xs = pre ++ i::tail ∧ skipped c pre ∧ judge c i = .accept := by
  constructor
  · induction xs with
    | nil => simp [scan]
    | cons j js ih =>
      rw [scan]
      cases hit : judge c j with
      | skip =>
        intro ok
        obtain ⟨pre,t,eq,h,k⟩ := ih ok
        refine ⟨j::pre,t,by simp [eq],?_,k⟩
        intro n mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact hit
        exact h n m
      | rerank => simp
      | accept =>
        intro h
        obtain rfl := Option.some.inj h
        exact ⟨[],js,rfl,by simp [skipped],hit⟩
  rintro ⟨pre,t,rfl,h,j⟩
  rw [prefix_scan h,scan,j]

theorem again : (scan c xs).retried = true ↔
    ∃ pre j tail, xs = pre ++ j::tail ∧ skipped c pre ∧ judge c j = .rerank := by
  constructor
  · induction xs with
    | nil => simp [scan]
    | cons j js ih =>
      rw [scan]
      cases hit : judge c j with
      | skip =>
        intro ok
        obtain ⟨pre,i,t,eq,h,k⟩ := ih ok
        refine ⟨j::pre,i,t,by simp [eq],?_,k⟩
        intro n mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact hit
        exact h n m
      | accept => simp
      | rerank => exact fun _ => ⟨[],j,js,rfl,by simp [skipped],hit⟩
  rintro ⟨pre,j,t,rfl,h,k⟩
  rw [prefix_scan h,scan,k]

theorem exhausted : (scan c xs).best = none ∧ (scan c xs).retried = false ↔ skipped c xs := by
  induction xs with
  | nil => simp [scan,skipped]
  | cons j js ih =>
    rw [scan]
    cases hit : judge c j <;> simp [skipped,hit] at ih ⊢
    exact ih

theorem visit (c : Context) (xs : List Nat) :
    (∃ tail, xs = (scan c xs).visited ++ tail) ∧
    (∃ pre, xs = pre ++ (scan c xs).next) := by
  induction xs with
  | nil => exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  | cons j js ih =>
    rw [scan]
    cases judge c j with
    | skip =>
      obtain ⟨⟨tail,h⟩,⟨pre,k⟩⟩ := ih
      exact ⟨⟨tail,congrArg (j :: ·) h⟩,⟨j::pre,congrArg (j :: ·) k⟩⟩
    | rerank => exact ⟨⟨js,rfl⟩,⟨[],rfl⟩⟩
    | accept =>
      refine ⟨⟨js,rfl⟩,?_⟩
      cases h : (response c j).inactive
      · exact ⟨[],rfl⟩
      exact ⟨[j],rfl⟩

theorem next : (result c).next.Sublist c.active := by
  obtain ⟨pre,e⟩ := (visit c c.active).2
  exact e.symm ▸ List.sublist_append_right pre (result c).next

theorem attempted : (tried c).Sublist c.active := by
  obtain ⟨t,e⟩ := (visit c c.active).1
  have h : (result c).visited.Sublist c.active := by
    exact e.symm ▸ List.sublist_append_left (result c).visited t
  exact List.filter_sublist.trans h

theorem accepts : judge c i = .accept ↔
    gate c i = true ∧ (response c i).success = true ∧
    0 < (response c i).amount.get ∧ price c (response c i) = true := by
  unfold judge
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
  (repeat' split) <;> simp_all <;> try omega
  all_goals intro ok pos; simp_all

theorem retries : judge c i = .rerank ↔
    gate c i = true ∧ ((response c i).success = false ∨ (response c i).amount.get = 0) ∧
    1 < c.active.length ∧ c.considered < 1500 ∧ (response c i).inactive = false ∧
    (response c i).permanent ≠ [] ∧ c.cfg.fix35 = true := by
  unfold judge
  simp only [retry]
  (repeat' split) <;> simp_all [and_assoc]

theorem selected (hit : (result c).best = some i) :
    i ∈ tried c ∧ (response c i).success = true ∧ 0 < (response c i).amount.get ∧
      price c (response c i) = true ∧ (result c).retried = false := by
  obtain ⟨pre,t,eq,early,j⟩ := fill.mp hit
  obtain ⟨open',yes,pos,p⟩ := accepts.mp j
  refine ⟨?_,yes,pos,p,?_⟩
  · simp [tried,result,eq,prefix_scan early,scan,j,open']
  simp [result,eq,prefix_scan early,scan,j]

theorem requeue (hit : (result c).retried = true) :
    (result c).best = none ∧ c.considered < 1500 ∧ c.cfg.fix35 = true ∧
      1 < c.active.length ∧ removed c ≠ [] ∧ stop c = false ∧ (result c).next ≠ [] := by
  obtain ⟨pre,j,t,eq,early,h⟩ := again.mp hit
  obtain ⟨open',_,multi,cap,_,rem,f⟩ := retries.mp h
  refine ⟨?_,cap,f,multi,?_,by simp [stop,hit],?_⟩
  · simp [result,eq,prefix_scan early,scan,h]
  · have present : j ∈ tried c := by simp [tried,result,eq,prefix_scan early,scan,h,open']
    obtain ⟨k,mem⟩ := List.exists_mem_of_ne_nil _ rem
    have inc : k ∈ removed c := List.mem_flatMap.mpr
      ⟨response c j,List.mem_map_of_mem present,mem⟩
    exact fun empty => by simp [empty] at inc
  simp [result,eq,prefix_scan early,scan,h]

end XRPL.FlowPriority
