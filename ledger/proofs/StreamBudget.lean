import StreamSelection

/-! The skipped prefix and the counter, including an extra observed tip
    when the budget is exhausted before a decision. -/
namespace XRPL.StreamBudget
open Stream StreamSelection
open Activation (Rules)
variable {r : Rules} {b : Book} {n limit : Nat} {xs pre rest : List Tip}
  {t : Tip} {d : Decision}

def prior (r : Rules) (b : Book) (limit n : Nat) : List Tip → List Tip
  | [] => []
  | t::xs =>
    if n ≥ limit then [] else
    match judge r b t with
    | .skip .. => t :: prior r b limit (n+1) xs
    | _ => []

def skipped (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :=
  if valid b then prior r b limit n xs else []

theorem room (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    let pre := prior r b limit n xs
    pre <+: xs ∧ pre.length ≤ limit-n ∧ (∀ t ∈ pre, Skipped r b t) := by
  induction xs generalizing n with
  | nil => simp [prior]
  | cons t tail ih =>
    by_cases full : n ≥ limit
    · simp [prior,full]
    rw [prior,if_neg full]
    cases h : judge r b t with
    | fail | accept => simp
    | skip why perm =>
      obtain ⟨⟨suffix,eq⟩,space,all⟩ := ih (n+1)
      refine ⟨⟨suffix,by simp [eq]⟩,?_,List.forall_mem_cons.mpr ⟨⟨_,_,h⟩,all⟩⟩
      simp;omega

theorem before (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    let pre := skipped r b n limit xs
    pre <+: xs ∧ pre.length ≤ limit-n ∧ (∀ t ∈ pre, Skipped r b t) := by
  cases ok : valid b with
  | true => simpa [skipped,ok] using room r b n limit xs
  | false => simp [skipped,ok]

theorem exact_prefix (ok : valid b = true) (xsEq : xs = pre ++ t::rest)
    (enough : n+pre.length < limit) (all : ∀ u ∈ pre, Skipped r b u)
    (hit : judge r b t = d) (halt : Halt d) : skipped r b n limit xs = pre := by
  subst xs
  rw [skipped,if_pos ok]
  induction pre generalizing n with
  | nil =>
    have space : ¬n ≥ limit := by simp at enough;omega
    cases d <;> simp [Halt] at halt <;> simp [prior,space,hit]
  | cons u tail ih =>
    obtain ⟨⟨why,perm,skip⟩,later⟩ := List.forall_mem_cons.mp all
    have space : ¬n ≥ limit := by omega
    rw [List.cons_append,prior,if_neg space,skip]
    exact congrArg (u::·) (ih (n := n+1) (by simp at enough;omega) later)

theorem count (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    (walk r b limit n xs).counter = n + (prior r b limit n xs).length +
      if (walk r b limit n xs).status = 0 then 0 else 1 := by
  induction xs generalizing n with
  | nil => simp [walk,done,prior]
  | cons t tail ih =>
    by_cases full : n ≥ limit
    · simp [walk,prior,done,full]
    rw [walk,prior,if_neg full,if_neg full]
    cases h : judge r b t with
    | accept => simp
    | fail c => rcases StreamFilter.failed h with rfl|rfl <;> simp [done]
    | skip why p =>
      simp only [advance,List.length_cons]
      rw [ih (n+1)]
      omega

theorem counter (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    (run r b n limit xs).counter = n + (skipped r b n limit xs).length +
      if (run r b n limit xs).status = 0 then 0 else 1 := by
  cases yes : valid b with
  | false => simp [run,skipped,yes,done]
  | true => simpa [run,skipped,yes] using count r b n limit xs

theorem exhausted (ok : valid b = true) (stop : (run r b n limit xs).status = 0) :
    skipped r b n limit xs = xs.take (limit-n) := by
  simp only [run,skipped,ok,if_true] at stop ⊢
  induction xs generalizing n with
  | nil => simp [prior]
  | cons t tail ih =>
    by_cases full : n ≥ limit
    · simp [prior,full,Nat.sub_eq_zero_of_le full]
    rw [walk,if_neg full] at stop
    rw [prior,if_neg full]
    cases h : judge r b t with
    | accept => simp [h] at stop
    | fail c =>
      rw [h] at stop
      rcases StreamFilter.failed h with rfl|rfl <;> simp [done] at stop
    | skip why p =>
      rw [h] at stop
      have eq : limit - n = limit - (n+1) + 1 := by omega
      rw [eq,List.take_succ_cons]
      exact congrArg (t::·) (ih stop)

theorem range (ok : n ≤ limit) :
    n ≤ (run r b n limit xs).counter ∧ (run r b n limit xs).counter ≤ limit ∧
    (run r b n limit xs).counter ≤ n + xs.length := by
  rcases classified r b n limit xs with out|⟨yes,t,d,⟨pre,rest,same,room,all,hit⟩,halt,_⟩
  · have stop := (Prod.mk.inj out).1
    have prior := before r b n limit xs
    have len := prior.1.length_le
    rw [counter,if_pos stop]
    omega
  · rw [(first_outcome yes same room all hit halt).2,same,List.length_append,List.length_cons]
    omega

theorem machine (ok : n ≤ limit) (word : limit < 2^32) :
    (BitVec.ofNat 32 (run r b n limit xs).counter).toNat = (run r b n limit xs).counter := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (range ok).2.1 word)]

end XRPL.StreamBudget
