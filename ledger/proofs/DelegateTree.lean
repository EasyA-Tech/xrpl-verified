import DelegateEncoding
import DelegateFlow

/-! The Delegate rows and the credential and domain rows occupy one tree.
    The separation hypothesis ranges only over the selected addresses. -/
namespace XRPL.DelegateTree
open DelegateBook DelegateSet
open SHAMap (Tree lookup root walk)
open CredStore (Meta)
open DelegateEncoding (FitsEvent)

abbrev Scope := Key → Prop
def address := DelegateKey.key SHAHalf.hash
def Apart (D : Scope) := ∀ i j, D i → D j → address i = address j → i = j
def Separate (D : Scope) (C : CredTree.Scope) :=
  ∀ i j, D i → C j → address i ≠ CredStore.address j

def record (m : Meta) (r : Row) : DelegateRecord.Record :=
  ⟨m.flags,m.seq,m.previous,r⟩

noncomputable def read (t : Tree) (k : Key) :=
  (DelegateKey.check SHAHalf.hash k (root SHAHalf.hash t)
    (walk SHAHalf.hash (address k) 0 t).reverse).map DelegateRecord.Record.row

noncomputable def grants (t : Tree) : DelegateGrant.Table := fun a d => read t (a,d)

def Linked (D : Scope) (es : List Event) (t : Tree) :=
  Mutation.canonical t ∧ ∀ k, D k → read t k = run empty es k ∧
    (run empty es k = none → lookup (address k) 0 t = none)

noncomputable def push (es : List Event) (t : Tree) (e : Event) (m : Meta) :=
  if kept (run empty es) e then
    Mutation.assign (address (slot e)) ((result (run empty es) e).row.map
      (fun r => DelegateKey.payload (record m r))) 0 t
  else t

variable {D : Scope} {C : CredTree.Scope} {es : List Event} {e : Event}
  {m : Meta} {t : Tree} {k : Key} {s u : CredAccess.State} {a : CredAccess.Event}

theorem lookup_read (t : Tree) (k : Key) :
    read t k = ((lookup (address k) 0 t).bind (DelegateKey.decodeFor k)).map
      DelegateRecord.Record.row := by
  rw [read,address,DelegateKey.proof_complete]
  rfl

theorem first (D : Scope) : Linked D [] .empty := by
  refine ⟨Mutation.empty_canonical,fun k _ => ⟨?_,fun _ => rfl⟩⟩
  rw [lookup_read]
  rfl

theorem canonical (ct : Mutation.canonical t) (es : List Event) (e : Event) (m : Meta) :
    Mutation.canonical (push es t e m) := by
  unfold push
  split
  · exact Mutation.write_canonical ct _ _
  exact ct

theorem elsewhere {j : SHAMap.Key} (ct : Mutation.canonical t)
    (ne : address (slot e) ≠ j) :
    lookup j 0 (push es t e m) = lookup j 0 t := by
  unfold push
  split
  · rw [(Mutation.write ct.1 _ _).2,if_neg ne]
  rfl

theorem bind_row {v : Row} {f : Row → SHAMap.Blob}
    (pass : DelegateKey.decodeFor k (f v) = some (record m v)) :
    (((some v).map f).bind (DelegateKey.decodeFor k)).map DelegateRecord.Record.row = some v := by
  rw [show (some v).map f = some (f v) from rfl,
    show (some (f v)).bind (DelegateKey.decodeFor k) = DelegateKey.decodeFor k (f v) from rfl,pass]
  rfl

theorem change (old : Linked D es t) (sep : Apart D)
    (fit : ∀ x ∈ es, FitsEvent x) (fits : FitsEvent e) (covered : D (slot e))
    (words : CredBounds.Words m) : Linked D (es ++ [e]) (push es t e m) := by
  refine ⟨canonical old.1 _ _ _,?_⟩
  intro k mem
  have rec : run empty (es ++ [e]) = step (run empty es) e := by simp [run]
  by_cases here : k = slot e
  · subst k
    by_cases yes : kept (run empty es) e = true
    · have wrote : run empty (es ++ [e]) (slot e) = (result (run empty es) e).row := by
        simp [rec,step,yes]
      have all : ∀ x ∈ es ++ [e], FitsEvent x := by
        simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro fit fits
      rw [lookup_read,push,if_pos yes,(Mutation.write old.1.1 _ _).2,if_pos rfl,← wrote]
      cases live : run empty (es ++ [e]) (slot e) with
      | none => exact ⟨rfl,fun _ => rfl⟩
      | some r =>
        have pass : DelegateKey.decodeFor (slot e) (DelegateKey.payload (record m r)) =
            some (record m r) :=
          (DelegateEncoding.retained all live words.1 words.2.1 words.2.2).2
        exact ⟨bind_row (f := fun u => DelegateKey.payload (record m u)) pass,by simp⟩
    · have same : run empty (es ++ [e]) (slot e) = run empty es (slot e) := by
        simp [rec,step,yes]
      rw [same,push,if_neg yes]
      exact old.2 _ covered
  have diff : address (slot e) ≠ address k := fun eq => here (sep _ _ covered mem eq).symm
  rw [lookup_read,elsewhere old.1 diff,← lookup_read,rec,frame here]
  exact old.2 _ mem

theorem preserve_access (old : CredTree.Linked C s t) (sep : Separate D C)
    (covered : D (slot e)) : CredTree.Linked C s (push es t e m) := by
  refine ⟨canonical old.1 _ _ _,fun j h => ?_⟩
  rw [elsewhere old.1 (sep _ _ covered h)]
  exact old.2 _ h

theorem preserve_grants (old : Linked D es t) (sep : Separate D C)
    (covered : C (CredStore.focus a)) : Linked D es (CredTree.push s u t a m) := by
  refine ⟨CredTree.canonical old.1 _ _ _ _,fun k h => ?_⟩
  rw [lookup_read,CredTree.elsewhere old.1 (sep _ _ h covered).symm,← lookup_read]
  exact old.2 _ h

def Query (D : Scope) (p : DelegateTypes.Packet) :=
  ∀ d, p.q.tx.delegate = some d → D (p.q.tx.src,d)

theorem check {p : DelegateTypes.Packet} (old : Linked D es t) (q : Query D p) :
    DelegateTypes.check (grants t) p = DelegateRights.check es p := by
  have same : DelegateGrant.lookup (grants t) p.q.tx.src p.q.tx.delegate =
      DelegateGrant.lookup (table (run empty es)) p.q.tx.src p.q.tx.delegate := by
    cases g : p.q.tx.delegate with
    | none => rfl
    | some d => exact (old.2 _ (q d g)).1
  simp only [DelegateRights.check,DelegateTypes.check,DelegateGrant.check,
    DelegateGrant.permission,same]


end XRPL.DelegateTree
