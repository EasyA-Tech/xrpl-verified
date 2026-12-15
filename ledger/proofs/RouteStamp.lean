import RouteResult

/-! A previous factory call cannot have been marked last. This permits
    reconstruction of the three sets shared by all prior factories. -/
namespace XRPL.RouteStamp
open RouteBuild
open FlowInterface (Query Element)
open OfferCreate (Asset)
variable {q : Query} {make : Make} {d last : Bool} {p : List Element}
  {a b : Element} {cur : Asset} {ss : List Step} {ops : List Operation}

def Open (q : Query) (m : Make) (d : Bool) (xs : List Step) : Prop :=
  RouteMade.Built q (fun x b prev _ => m x b prev false) d xs

inductive Finished (q : Query) (m : Make) (d : Bool) : List Step → Prop
  | ongoing {xs} : Open q m d xs → Finished q m d xs
  | final {xs s} : Open q m d xs → m q d xs true s = 0 → Finished q m d (xs ++ [s])

def Safe (closing : Bool) : List Operation → Prop
  | [] => True
  | (flag,_)::tail => (flag = true → closing = true ∧ tail = []) ∧ Safe closing tail

def Correct (q : Query) (m : Make) (d closing : Bool) (ss : List Step) :=
  if closing then Finished q m d ss else Open q m d ss

theorem flag (f l : Bool) (a b : Element) (cur : Asset) :
    (finalStep f l a b cur).1 = l := by unfold finalStep;split <;> rfl

theorem none_last (i j : Nat) (cur : Asset) :
    (implied i j cur).1 = false := by cases cur <;> rfl

theorem cons (closing : Bool) (op : Operation) (tail : List Operation) :
    Safe closing (op::tail) ↔
      (op.1 = true → closing = true ∧ tail = []) ∧ Safe closing tail := by cases op; rfl

theorem legal (f l : Bool) (a b : Element) (cur : Asset) : Safe l (steps f l a b cur) := by
  unfold steps
  cases a.account <;> cases b.account <;> dsimp only <;> (repeat' split) <;>
    simp only [cons,flag,none_last,Safe] <;> simp

theorem apply_steps (old : Open q make d ss) (safe : Safe last ops)
    (ok : (consume q make d ss ops).code = 0) :
    Correct q make d last (consume q make d ss ops).steps := by
  induction ops generalizing ss with
  | nil =>
    cases last
    · exact old
    exact Finished.ongoing old
  | cons x ops ih =>
    rcases x with ⟨l,_|s⟩
    · simp [consume,bad] at ok
    rw [consume] at ok ⊢
    split
    · next rc =>
      rw [if_pos rc] at ok
      cases l with
      | false =>
        exact ih (RouteMade.Built.snoc (last:=false) old rc) safe.2 ok
      | true =>
        obtain ⟨rfl,rfl⟩ := safe.1 rfl
        exact Finished.final old rc
    next rc => simp [rc] at ok

theorem walk_ok (old : Open q make d ss) (h : (walk q make d ss cur a p).code = 0) :
    Finished q make d (walk q make d ss cur a p).steps := by
  induction p generalizing a ss cur with
  | nil => exact .ongoing old
  | cons b bs ih =>
    rw [walk] at h ⊢
    split
    · next yes =>
      rw [if_pos yes] at h
      have add := apply_steps old (legal ..) yes
      cases bs with
      | nil => exact add
      | cons x xs => exact ih add h
    next no => simp [no] at h

theorem one_ok (h : (one q make p).code = 0) :
    Finished q make p.isEmpty (one q make p).steps := by
  obtain ⟨e,g,_⟩ := RouteChain.checked h
  simp only [one,e,g,Bool.true_and,if_true] at h ⊢
  cases eq : norm q p with
  | nil => simp [eq,bad] at h
  | cons a t =>
    cases t with
    | nil => simp [eq,bad] at h
    | cons b bs =>
      simp only [eq] at h
      dsimp only
      split
      · next yes =>
        rw [if_pos yes] at h
        exact walk_ok RouteMade.Built.nil h
      next no => simp [no,bad] at h

theorem member (h : ss ∈ (run q make).strands) :
    ∃ p ∈ RouteResult.paths q, Finished q make p.isEmpty ss := by
  obtain ⟨_,p,hp,e⟩ := RouteResult.iff_path.mp h
  have ok : (one q make p).code = 0 := by rw [e]
  have yes := one_ok ok
  rw [e] at yes
  exact ⟨p,hp,yes⟩

end XRPL.RouteStamp
