import PoolCounter

/-! Boundary of the AMM counter. The spot adjustment callback and the
    balances are supplied, with no assertion of ledger reachability. -/
namespace XRPL.PoolBoundary
open PoolFlow PoolCounter
open PoolOffer (Pair)
open FlowEngine (Fill)

def one : Pair := ⟨⟨1,0⟩,⟨1,0⟩⟩
def reserves : Pair := ⟨⟨100,0⟩,⟨100,0⟩⟩
def pool : Pool := ⟨.xrp,.mpt,42,0,reserves⟩
def inputs : Facts :=
  ⟨⟨.large330,.nearest⟩,true,fun _ => 1,fun _ _ => false,fun _ _ _ => some (some one)⟩
def u : Use := ⟨pool,inputs,reserves,some 2,one⟩
def start : Context := ⟨7,false,false,29⟩
def fill : Fill := ⟨⟨1,0,0,false,some 2,2⟩,⟨true,⟨2,2⟩,1,[],0,false,1,false⟩⟩
def many (n : Nat) : Evidence := fun _ => List.replicate n u

theorem allowed : legal (beginAt start fill) u :=
  ⟨create pool start reserves one 1,rfl,rfl⟩

theorem repeated (n : Nat) : Valid (many n) start [fill] := by
  refine ⟨True.intro,?_⟩
  intro v h
  have eq : v = u := (List.mem_replicate.mp h).2
  subst v
  exact allowed

theorem last (n : Nat) :
    replay (many (n+1)) start [fill] = ⟨7,false,false,30⟩ := by
  change next _ start fill = _
  rw [once]
  simp [many,List.replicate_succ]
  decide

theorem no_more {c : Context} {w : Evidence} {fs : List Fill} {f : Fill}
    (valid : Valid w c (f::fs)) (limit : 30 ≤ (replay w c fs).iters) : w f = [] := by
  cases eq : w f with
  | nil => rfl
  | cons a xs =>
    have h := permitted (valid.2 a (by rw [eq];exact List.mem_cons_self))
    exact False.elim ((Nat.not_lt_of_ge limit) h)

theorem too_many (n : Nat) : ¬Valid (many (n+1)) start [fill,fill] := by
  intro ok
  have h := no_more ok (by rw [last];exact Nat.le_refl _)
  simp [many,List.replicate_succ] at h

theorem non_pool : replay (many 0) ⟨7,true,true,30⟩ [fill] = ⟨7,false,false,30⟩ := rfl

end XRPL.PoolBoundary
