import CredBounds
import CredTree

/-! Commit all changes in order while keeping the two typed projections and the
    tree aligned. The new tree carries only changes in the modeled record data. -/
namespace XRPL.CredBuild
open CredAccess CredStore CredTree
open SHAMap (Tree)

abbrev Items := List (Event × Meta)
def actions (xs : Items) := xs.map Prod.fst
def Valid (D : Scope) (xs : Items) :=
  ∀ z ∈ xs, D (focus z.1) ∧ CredBounds.Input z.1 ∧ CredBounds.Words z.2

noncomputable def save (s : State) (t : Tree) : Items → Option (State × Tree)
  | [] => some (s,t)
  | (e,m)::xs => (step s e).bind (fun u => save u (push s u t e m) xs)

variable {s u : State} {t v : Tree} {xs : Items} {D : Scope}

theorem projection (s : State) (t : Tree) (xs : Items) :
    (save s t xs).map Prod.fst = run s (actions xs) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨e,m⟩
    rw [save,actions,List.map_cons,run]
    cases h : step s e with
    | none => rfl
    | some w => exact ih w (push s w t e m)

theorem stopped : save s t xs = none ↔
    CredBook.finish s.credentials (credentials (actions xs)) = none := by
  rw [← ambiguity,← projection s t]
  simp

theorem parsed (h : save s t xs = some (u,v)) : run s (actions xs) = some u := by
  rw [← projection s t,h]
  rfl

theorem ready (inputs : Valid D xs) : Ready (actions xs) := by
  apply CredBounds.ready
  intro e g
  obtain ⟨item,m,rfl⟩ := List.mem_map.mp g
  exact (inputs item m).2.1

theorem linked (z : Linked D s t) (sep : Apart D) (ok : Supported s)
    (width : CredBounds.Limits s) (inputs : Valid D xs) (h : save s t xs = some (u,v)) :
    Linked D u v := by
  induction xs generalizing s t with
  | nil =>
    rw [save] at h
    cases h
    exact z
  | cons item xs ih =>
    obtain ⟨e,m⟩ := item
    obtain ⟨mem,evt,meta⟩ := inputs _ List.mem_cons_self
    obtain ⟨w,g,rest⟩ := Option.bind_eq_some.mp h
    have out : run s [e] = some w := by rw [run,g]; rfl
    have valid : ∀ a ∈ [e], CredBounds.Input a := by simpa using evt
    obtain ⟨ok',width'⟩ := CredBounds.history ok width valid out
    have enough := CredBounds.writable ok' width' meta (focus e)
    exact ih (CredTree.next z sep mem g ok' enough) ok' width'
      (fun a ma => inputs a (List.mem_cons_of_mem _ ma)) rest

theorem finished (sep : Apart D) (inputs : Valid D xs)
    (h : save initial .empty xs = some (u,v)) :
    Linked D u v ∧ Supported u :=
  ⟨linked (first D) sep initial_ok CredBounds.initial_limits inputs h,
    from_start (ready inputs) (parsed h)⟩

theorem outside {q : SHAMap.Key}
    (ct : Mutation.canonical t) (abs : ∀ e ∈ actions xs, address (focus e) ≠ q)
    (h : save s t xs = some (u,v)) : SHAMap.lookup q 0 v = SHAMap.lookup q 0 t := by
  induction xs generalizing s t with
  | nil =>
    rw [save] at h
    cases h
    rfl
  | cons item xs ih =>
    obtain ⟨e,m⟩ := item
    obtain ⟨w,g,rest⟩ := Option.bind_eq_some.mp h
    have fresh := abs e List.mem_cons_self
    rw [ih (canonical ct s w e m) (fun a ma => abs _ (List.mem_cons_of_mem _ ma)) rest]
    exact elsewhere ct fresh

end XRPL.CredBuild
