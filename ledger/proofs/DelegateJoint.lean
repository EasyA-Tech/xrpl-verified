import DelegateTree

/-! Replay DelegateSet and permission decisions directly from generated
    proof paths, while carrying credential and domain state with the same tree. -/
namespace XRPL.DelegateJoint
open DelegateFlow
open DelegateTree (Scope Query Apart Separate read address grants)
open DelegateBook (Event slot)
open SHAMap (Tree)
open CredStore (Meta)

abbrev Stamp := Event → Meta

structure Space where
  delegates : Scope
  access : CredTree.Scope
  left : Apart delegates
  right : CredTree.Apart access
  apart : Separate delegates access

structure State where
  data : CredAccess.State
  tree : Tree

def initial : State := ⟨CredAccess.initial,.empty⟩

def Linked (H : Space) (past : Grants) (s : State) :=
  DelegateTree.Linked H.delegates past s.tree ∧
  CredTree.Linked H.access s.data s.tree ∧
  CredAccess.Supported s.data ∧ CredBounds.Limits s.data ∧
  ∀ e ∈ past, DelegateEncoding.FitsEvent e

def Fine (H : Space) (stamp : Stamp) : Action → Prop
  | .change e => H.delegates (slot e) ∧ DelegateEncoding.FitsEvent e ∧ CredBounds.Words (stamp e)
  | .send u => Query H.delegates (packet u) ∧
      ∀ a m, item u = some (a,m) →
        H.access (CredStore.focus a) ∧ CredBounds.Input a ∧ CredBounds.Words m

def Bounded (H : Space) (stamp : Stamp) (xs : Batch) := ∀ a ∈ xs, Fine H stamp a

noncomputable def write (s : State) (e : Event) (m : Meta) : State :=
  let out := DelegateDispatch.evaluate e.rules e.request e.validity e.x
    (read s.tree (slot e)) e.facts
  if e.retain && !e.request.dry && out.code == 0 then
    ⟨s.data, Mutation.assign (address (slot e))
      (out.row.map (fun r => DelegateKey.payload (DelegateTree.record m r))) 0 s.tree⟩
  else s

noncomputable def accepts (s : State) (u : Use) :=
  !(packet u).q.dry && DelegateTypes.check (grants s.tree) (packet u) == 0

noncomputable def applyOne (s : State) : Option (CredAccess.Event × Meta) → Option State
  | none => some s
  | some (a,m) => (CredAccess.step s.data a).map
      (fun t => ⟨t,CredTree.push s.data t s.tree a m⟩)

abbrev Result := State × List Use

noncomputable def replay (stamp : Stamp) (s : State) : Batch → Option Result
  | [] => some (s,[])
  | .change e::xs => replay stamp (write s e (stamp e)) xs
  | .send u::xs =>
    if accepts s u then (applyOne s (item u)).bind (fun t =>
      (replay stamp t xs).map fun r => (r.1,u::r.2))
    else replay stamp s xs

def emitted (us : List Use) := CredBuild.actions (us.filterMap item)

def Match (H : Space) (past : Grants) (s : State) (xs : Batch) : Option Result → Prop
  | none => CredAccess.run s.data (emitted (choose past xs)) = none
  | some (t,us) => us = choose past xs ∧ CredAccess.run s.data (emitted us) = some t.data ∧
      Linked H (past ++ changes xs) t

variable {H : Space} {past : Grants} {stamp : Stamp} {s : State} {xs : Batch}
  {u : Use} {e : Event} {m : Meta} {a : CredAccess.Event}

theorem first (H : Space) : Linked H [] initial :=
  ⟨DelegateTree.first _,CredTree.first _,CredAccess.initial_ok,CredBounds.initial_limits,by simp⟩

theorem change (old : Linked H past s) (ok : Fine H stamp (.change e)) :
    Linked H (past ++ [e]) (write s e (stamp e)) ∧ (write s e (stamp e)).data = s.data := by
  obtain ⟨placed,fit,words⟩ := ok
  have eq : write s e (stamp e) =
      ⟨s.data,DelegateTree.push past s.tree e (stamp e)⟩ := by
    rw [write,(old.1.2 _ placed).1,DelegateTree.push]
    cases s
    unfold DelegateBook.kept DelegateBook.result
    split <;> rfl
  rw [eq]
  exact ⟨⟨DelegateTree.change old.1 H.left old.2.2.2.2 fit placed words,
    DelegateTree.preserve_access old.2.1 H.apart placed,old.2.2.1,old.2.2.2.1,
    by simpa only [List.forall_mem_append,List.forall_mem_singleton] using
      And.intro old.2.2.2.2 fit⟩,rfl⟩

theorem access (old : Linked H past s) (ok : Fine H stamp (.send u))
    (which : item u = some (a,m)) {d : CredAccess.State} (step : CredAccess.step s.data a = some d) :
    Linked H past ⟨d,CredTree.push s.data d s.tree a m⟩ := by
  obtain ⟨mem,evt,words⟩ := ok.2 _ _ which
  have good := CredBounds.once old.2.2.1 evt step
  have lim := CredBounds.preserved old.2.2.1 old.2.2.2.1 evt step
  exact ⟨DelegateTree.preserve_grants old.1 H.apart mem,
    CredTree.next old.2.1 H.right mem step good (CredBounds.writable good lim words _),
    good,lim,old.2.2.2.2⟩

theorem decision (old : Linked H past s) (ok : Fine H stamp (.send u)) :
    accepts s u = admits past u := by
  rw [accepts,DelegateTree.check old.1 ok.1]
  rfl

theorem skip {us : List Use} (which : item u = none) : emitted (u::us) = emitted us := by
  simp [emitted,which]

theorem keep {us : List Use} (which : item u = some (a,m)) :
    emitted (u::us) = a :: emitted us := by simp [emitted,CredBuild.actions,which]

theorem selected (yes : admits past u = true) {t : State}
    (next : ∀ us, CredAccess.run s.data (emitted (u::us)) = CredAccess.run t.data (emitted us))
    {r : Option Result} (ok : Match H past t xs r) :
    Match H past s (.send u::xs) (r.map fun v => (v.1,u::v.2)) := by
  cases r with
  | none =>
    change Match _ _ _ _ none
    rw [Match,choose,if_pos yes,next]
    exact ok
  | some z =>
    obtain ⟨v,us⟩ := z
    obtain ⟨sel,done,linked⟩ := ok
    change Match _ _ _ _ (some (v,u::us))
    rw [Match,choose,if_pos yes,next]
    exact ⟨by rw [sel],done,linked⟩

theorem match_run (old : Linked H past s) (ok : Bounded H stamp xs) :
    Match H past s xs (replay stamp s xs) := by
  induction xs generalizing s past with
  | nil =>
    rw [replay,Match,changes,List.append_nil]
    exact ⟨rfl,rfl,old⟩
  | cons x xs ih =>
    have head := ok x List.mem_cons_self
    have tail : Bounded H stamp xs := fun a mem => ok a (List.mem_cons_of_mem _ mem)
    cases x with
    | change e =>
      obtain ⟨linked,same⟩ := change old head
      have h := ih linked tail
      rw [replay]
      generalize replay stamp (write s e (stamp e)) xs = z at h ⊢
      cases z with
      | none => rw [Match,same] at h; exact h
      | some z =>
        obtain ⟨t,us⟩ := z
        rw [Match,same,List.append_assoc,List.singleton_append] at h
        exact h
    | send u =>
      rw [replay,decision old head]
      split
      · next yes =>
        cases pick : item u with
        | none =>
          rw [applyOne,Option.some_bind]
          exact selected yes (t := s) (fun us => by rw [skip pick]) (ih old tail)
        | some val =>
          obtain ⟨a,m⟩ := val
          rw [applyOne]
          cases st : CredAccess.step s.data a with
          | none =>
            change Match _ _ _ _ none
            rw [Match,choose,if_pos yes,keep pick,CredAccess.run,st]
            rfl
          | some d =>
            refine selected yes ?_ (ih (access old head pick st) tail)
            intro us
            rw [keep pick,CredAccess.run,st]
            rfl
      · next no =>
        have h := ih old tail
        generalize replay stamp s xs = z at h ⊢
        cases z with
        | none => rw [Match,choose,if_neg no]; exact h
        | some z =>
          obtain ⟨t,us⟩ := z
          rw [Match,choose,if_neg no]
          exact h


end XRPL.DelegateJoint
