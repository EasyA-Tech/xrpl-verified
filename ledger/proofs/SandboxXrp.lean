import SandboxTrace
import XrpEndpointHook

namespace XRPL.SandboxXrp
open Sandbox SandboxHook XrpEndpointHook

def project (d : Delta) : Adjustment := ⟨d.debits,d.original⟩
def cast (x : Cursor) : Total := ⟨x.total,x.last,x.least⟩

def history (q : Query) (xs : List Table) : List Delta :=
  (xs.filterMap q).map (fun v => ⟨v.original.toNat,v.debit,0⟩)

def unsigned (q : Query) (xs : List Table) :=
  ∀ s ∈ xs, ∀ v, q s = some v → 0 ≤ v.original

theorem advance_eq (x : Cursor) (d : Delta) :
    add (cast x) (some (project d)) = cast (advance x d) := by
  simp [cast,advance,project,add]
  omega

theorem steps (q : Query) (xs : List Table) (x : Cursor)
    (ok : unsigned q xs) :
    fold q xs (cast x) = cast ((history q xs).foldl advance x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons s ss ih =>
    have rest : unsigned q ss := fun t ht => ok t (List.mem_cons_of_mem s ht)
    cases h : q s with
    | none =>
      simp only [fold,List.foldl_cons,h,history,List.filterMap_cons]
      exact ih x rest
    | some v =>
      let d : Delta := ⟨v.original.toNat,v.debit,0⟩
      have eq : project d = v := by simp [project,d,Int.toNat_of_nonneg (ok s List.mem_cons_self _ h)]
      have st := advance_eq x d
      rw [eq] at st
      unfold fold
      rw [List.foldl_cons,h,st]
      simp only [history,List.filterMap_cons,h,List.map_cons,List.foldl_cons]
      exact ih _ rest

theorem endpoint (xs : List Table) (a n : Nat)
    (ok : unsigned (fun s => adjust s a 0 0) xs) :
    iou xs a 0 0 n = (hook n (history (fun s => adjust s a 0 0) xs) : Int) := by
  have h : total xs (fun s => adjust s a 0 0) n =
      cast (walk n (history (fun s => adjust s a 0 0) xs)) :=
    steps _ _ ⟨0,n,n⟩ ok
  simp only [iou,if_true,h,available,cast,hook]
  omega

def peakHistory (xs : List Table) (a : Nat) := (xs.filterMap (fun s => s.counts a)).map Sandbox.count

theorem owner_snapshot (xs : List Table) (a : Nat) (x : Counts) :
    Sandbox.count (owner xs a x) = peak (Sandbox.count x) (peakHistory xs a) := by
  induction xs generalizing x with
  | nil => rfl
  | cons s ss ih =>
    unfold owner peakHistory peak at *
    cases e : s.counts a <;> simp [e,ih,SandboxOwners.numeric]

theorem observed (xs : List Table) (a : Nat) (v : XrpEndpointLiquid.View)
    (ok : unsigned (fun s => adjust s a 0 0) xs) :
    let w := snapshot v (history (fun s => adjust s a 0 0) xs) (peakHistory xs a)
    (w.balance : Int) = iou xs a 0 0 v.balance ∧
    XrpEndpointLiquid.owners w =
      Sandbox.count (owner xs a ⟨v.owner,v.sponsoredOwner,v.sponsoringOwner⟩) := by
  refine ⟨(endpoint _ _ _ ok).symm,?_⟩
  rw [owner_snapshot]
  have u : ∀ n ∈ peakHistory xs a, n < 2^32 := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
    exact SandboxOwners.count_width x
  rw [XrpEndpointHook.count u]
  simp [Sandbox.count,XrpEndpointLiquid.owners,XrpEndpointLiquid.clamp,Nat.min_comm]

end XRPL.SandboxXrp
