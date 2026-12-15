import RouteChain

/-! Every step in the returned chain was accepted by the same factory
    with exactly the preceding steps in its construction context. -/
namespace XRPL.RouteMade
open RouteBuild
open FlowInterface (Query Element)
open OfferCreate (Asset)

inductive Built (q : Query) (make : Make) (d : Bool) : List Step → Prop
  | nil : Built q make d []
  | snoc {ss s last} : Built q make d ss → make q d ss last s = 0 → Built q make d (ss ++ [s])

variable {q : Query} {make : Make} {d : Bool} {ss xs ys : List Step} {ops : List Operation}
  {p : List Element} {a b : Element} {s : Step} {v : Asset}

theorem compose (old : Built q make d ss)
    (ok : (consume q make d ss ops).code = 0) :
    Built q make d (consume q make d ss ops).steps ∧
    ss.length ≤ (consume q make d ss ops).steps.length ∧
    (consume q make d ss ops).steps.length = ss.length + ops.length := by
  induction ops generalizing ss with
  | nil => exact ⟨old,Nat.le_refl _,rfl⟩
  | cons op ops ih =>
    rcases op with ⟨last,_|s⟩
    · simp [consume,bad] at ok
    rw [consume] at ok ⊢
    by_cases h : make q d ss last s = 0
    · simp only [h,if_true] at ok ⊢
      obtain ⟨done,le,size⟩ := ih (.snoc old h) ok
      simp only [List.length_append,List.length_cons,List.length_nil] at le size
      exact ⟨done,by omega,by rw [List.length_cons];omega⟩
    simp [h] at ok

theorem pair (first last : Bool) (a b : Element) (cur : Asset) :
    (steps first last a b cur).length ≤ 2 ∧
      (a.account.isSome = true → 0 < (steps first last a b cur).length) := by
  unfold steps
  cases h : a.account <;> cases b.account <;> dsimp only <;> (repeat' split) <;> simp

theorem all (old : Built q make d ss) (ok : (walk q make d ss v a p).code = 0) :
    let z := walk q make d ss v a p
    Built q make d z.steps ∧ ss.length ≤ z.steps.length ∧
      z.steps.length ≤ ss.length + 2*p.length ∧
      (a.account.isSome = true → p ≠ [] → ss.length < z.steps.length) := by
  induction p generalizing v a ss with
  | nil => simp [walk,old]
  | cons b bs ih =>
    rw [walk] at ok ⊢
    let cur := align v a
    let cmds := steps ss.isEmpty bs.isEmpty a b cur
    let z := consume q make d ss cmds
    have eq : z.code = 0 := by
      by_cases h : z.code = 0
      · exact h
      change (if z.code = 0 then walk q make d z.steps cur b bs else z).code = 0 at ok
      rwa [if_neg h] at ok
    change (if z.code = 0 then walk q make d z.steps cur b bs else z).code = 0 at ok
    rw [if_pos eq] at ok
    obtain ⟨ok',le,size⟩ := compose old eq
    obtain ⟨good,grow,upper,_⟩ := ih ok' ok
    have shape : cmds.length ≤ 2 ∧ (a.account.isSome = true → 0 < cmds.length) := pair ..
    dsimp only
    rw [if_pos eq]
    simp only [List.length_cons]
    dsimp only [cmds,cur] at grow upper shape size
    refine ⟨good,Nat.le_trans le grow,?_,?_⟩
    · omega
    intro h _
    have pos := shape.2 h
    omega

theorem accepted (ok : (one q make p).code = 0) :
    let z := (one q make p).steps
    Built q make p.isEmpty z ∧ z ≠ [] ∧ z.length ≤ 2*(p.length+4) := by
  obtain ⟨e,g,_⟩ := RouteChain.checked ok
  simp only [one,e,g,Bool.true_and,if_true] at ok ⊢
  cases eq : norm q p with
  | nil => simp [eq,bad] at ok
  | cons a t =>
    cases t with
    | nil => simp [eq,bad] at ok
    | cons b bs =>
      have front := RouteShape.front q p
      rw [eq] at front
      have start' : a = start q := Option.some.inj front
      have size := (RouteShape.preserves q p).2
      rw [eq] at size
      simp only [List.length_cons] at size
      simp only [eq] at ok
      dsimp only
      split
      · next guard =>
        rw [if_pos guard] at ok
        obtain ⟨done,_,le,h⟩ := all .nil ok
        have pos := h (by rw [start'];rfl) (by simp)
        simp only [List.length_nil,List.length_cons] at pos le
        refine ⟨done,List.ne_nil_of_length_pos pos,?_⟩
        omega
      next off => simp [off,bad] at ok

theorem seen (h : Built q make d ss) (eq : ss = xs ++ s::ys) :
    Built q make d xs ∧ ∃ last, make q d xs last s = 0 := by
  induction h generalizing ys with
  | nil => simp at eq
  | @snoc ss t last done ok ih =>
    cases ys with
    | nil =>
      obtain ⟨rfl,tail⟩ := List.append_inj eq (by have := congrArg List.length eq; simp at this;omega)
      obtain rfl := (List.cons.inj tail).1
      exact ⟨done,last,ok⟩
    | cons a ys =>
      have pre := congrArg List.dropLast eq
      rw [List.dropLast_concat] at pre
      rw [List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil (by simp)] at pre
      exact ih pre

end XRPL.RouteMade
