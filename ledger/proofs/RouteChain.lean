import RouteShape

/-! Global account continuity and asset transitions, expressed as
    witnesses at every cut of any accepted route. -/
namespace XRPL.RouteChain
open RouteBuild
open FlowInterface (Query Element)
open OfferCreate (Asset)
structure Cursor where
  addr : Nat
  asset : Asset
  deriving DecidableEq, Repr

def beginAt (q : Query) : Cursor := ⟨q.source,initial q⟩

def done (q : Query) (v : Cursor) :=
  v.addr = q.destination ∧ pathAsset v.asset = pathAsset q.deliver ∧
    (v.asset.issuer = q.deliver.issuer ∨ v.asset.issuer = q.destination)

def move (v : Cursor) (s : Step) : Option Cursor :=
  if (accounts s).1 = v.addr then
    (advance v.asset s).map (fun a => ⟨(accounts s).2,a⟩)
  else none

def follow (v : Cursor) : List Step → Option Cursor
  | [] => some v
  | s::ss => (move v s).bind (fun u => follow u ss)

variable {q : Query} {v u w : Cursor} {s : Step} {ss xs ys : List Step}
  {make : Make} {p : List Element} {a b : Asset}

theorem spec : check q v.addr v.asset ss = true ↔ ∃ u, follow v ss = some u ∧ done q u := by
  induction ss generalizing v with
  | nil => simp [check,follow,done,and_assoc]
  | cons s ss ih =>
    rw [check,follow]
    by_cases eq : (accounts s).1 = v.addr
    · cases z : advance v.asset s with
      | none => simp [move,eq,z]
      | some t =>
        simpa [move,eq,z] using (ih (v:=⟨(accounts s).2,t⟩))
    simp [eq,move]

theorem append (xs ys : List Step) (v : Cursor) :
    follow v (xs ++ ys) = (follow v xs).bind (fun z => follow z ys) := by
  induction xs generalizing v with
  | nil => rfl
  | cons s xs ih => simp [follow,ih,Option.bind_assoc]

theorem cut (hit : follow v (xs ++ s::ys) = some u) :
    ∃ z t, follow v xs = some z ∧ move z s = some t ∧ follow t ys = some u := by
  rw [append] at hit
  obtain ⟨z,first,rest⟩ := Option.bind_eq_some.mp hit
  rw [follow] at rest
  obtain ⟨t,one,last⟩ := Option.bind_eq_some.mp rest
  exact ⟨z,t,first,one,last⟩

theorem addresses (ok : move v s = some u) : accounts s = (v.addr,u.addr) ∧
    advance v.asset s = some u.asset := by
  unfold move at ok
  split at ok
  · next eq =>
    obtain ⟨t,h,rfl⟩ := Option.map_eq_some.mp ok
    exact ⟨Prod.ext eq rfl,h⟩
  contradiction

theorem book : move v (.book a b) = some u ↔
    v.addr = a.issuer ∧ v.asset.same a = true ∧ u = ⟨b.issuer,b⟩ := by
  by_cases e : a.issuer = v.addr
  · cases h : v.asset.same a <;> simp [move,accounts,advance,h,e,eq_comm]
  simp [move,accounts,e,Ne.symm e]

theorem checked (ok : (one q make p).code = 0) :
    endpoints q = true ∧ valid false p = true ∧
    ∃ z, follow (beginAt q) (one q make p).steps = some z ∧ done q z := by
  unfold one at ok ⊢
  split
  · next h =>
    rw [if_pos h] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    refine ⟨a,b,spec.mp ?_⟩
    cases eq : norm q p with
    | nil => simp [eq,bad] at ok
    | cons f t =>
      cases t with
      | nil => simp [eq,bad] at ok
      | cons y ys =>
        simp only [eq,beginAt] at ok ⊢
        split
        · next yes =>
          rw [if_pos yes] at ok
          simp [ok] at yes
          exact yes
        next no => simp [no,bad] at ok
  next h => simp [h,bad] at ok

theorem adjacent (ok : (one q make p).code = 0) (eq : (one q make p).steps = xs ++ s::ss) :
    ∃ z t, follow (beginAt q) xs = some z ∧ move z s = some t ∧ accounts s = (z.addr,t.addr) ∧
      ∃ last, follow t ss = some last ∧ done q last := by
  obtain ⟨_,_,end',hit,yes⟩ := checked ok
  rw [eq] at hit
  obtain ⟨z,t,pre,h,post⟩ := cut hit
  exact ⟨z,t,pre,h,(addresses h).1,end',post,yes⟩

end XRPL.RouteChain
