import OracleWidths
import Mutation

/-! A relation between an oracle projection and an account-state SHAMap.
    The scope lists the document keys whose typed values are tracked. -/
namespace XRPL.OracleStore
open OracleLedger OracleWidths OracleRow OracleCheck OracleExec
open SHAMap (Hash Tree Blob lookup Key Node walk root)
open OracleKey (payload decodeFor)
open OracleRecord (Record)

abbrev Domain := Slot → Prop

def address (h : Hash) (k : Slot) := OracleKey.key h k.1 k.2

def Separate (h : Hash) (D : Domain) :=
  ∀ i j, D i → D j → address h i = address h j → i = j

def Match (k : Slot) (opt : Option Row) (bs : Option Blob) : Prop :=
  match opt with
  | none => bs = none
  | some r => ∃ rec : Record, rec.row = r ∧ OracleRecord.Valid rec ∧
      OracleKey.Matches k.1 k.2 rec ∧ bs = some (payload rec)

def Linked (h : Hash) (D : Domain) (s : World) (t : Tree) :=
  Mutation.canonical t ∧ ∀ k, D k → Match k (s.rows k) (lookup (address h k) 0 t)

def output (m : Meta) (r : Option Row) : Option Blob :=
  r.map (fun q => payload (pack m q))

noncomputable def store (h : Hash) (t : Tree) (s : World) (e : Event) (m : Meta) :=
  if Kept s e then
    Mutation.assign (address h (slot e)) (output m ((step s e).rows (slot e))) 0 t
  else t

variable {h : Hash} {D : Domain} {s : World} {t : Tree} {k : Slot} {e : Event} {m : Meta}

theorem empty (h : Hash) (D : Domain) (s : World) (none : ∀ k, s.rows k = Option.none) :
    Linked h D s .empty := by
  refine ⟨Mutation.empty_canonical, fun k _ => ?_⟩
  rw [none]
  rfl

theorem before (z : Linked h D s t) (mem : D k) : Before (s.rows k) := by
  intro r hr
  have mat := z.2 k mem
  rw [hr] at mat
  obtain ⟨rec, rfl, good, _⟩ := mat
  exact unpack good

theorem opens (z : Linked h D s t) (mem : D k) :
    (OracleKey.read h t k.1 k.2).map Record.row = s.rows k := by
  have mat := z.2 k mem
  unfold OracleKey.read
  change (Option.bind (lookup (address h k) 0 t) _).map _ = _
  cases eq : s.rows k with
  | none =>
    rw [eq] at mat
    change lookup (address h k) 0 t = none at mat
    rw [mat]; rfl
  | some r =>
    rw [eq] at mat
    obtain ⟨rec, rfl, good, matchesKey, same⟩ := mat
    rw [same, Option.some_bind, OracleKey.decodeFor_iff.mpr ⟨good,matchesKey,rfl⟩]
    rfl

theorem path (z : Linked h D s t) (mem : D k) :
    (OracleKey.check h k.1 k.2 (root h t)
      (walk h (address h k) 0 t).reverse).map Record.row = s.rows k := by
  unfold address
  rw [OracleKey.proof_complete, opens z mem]

theorem store_canonical (ct : Mutation.canonical t) (h : Hash) (s : World)
    (e : Event) (m : Meta) : Mutation.canonical (store h t s e m) := by
  unfold store
  split
  · exact Mutation.write_canonical ct _ _
  · exact ct

theorem elsewhere (ct : Mutation.canonical t) {j : Key} (ne : address h (slot e) ≠ j) :
    lookup j 0 (store h t s e m) = lookup j 0 t := by
  unfold store
  split
  · rw [(Mutation.write ct.1 _ _).2, if_neg ne]
  · rfl

theorem here (ct : Mutation.canonical t) (kept : Kept s e) :
    lookup (address h (slot e)) 0 (store h t s e m) = output m ((step s e).rows (slot e)) := by
  rw [store, if_pos kept, (Mutation.write ct.1 _ _).2, if_pos rfl]

theorem next (z : Linked h D s t) (ok : Coherent s) (sep : Separate h D) (mem : D (slot e))
    (meta : m.Valid) (widths : Kept s e → Before ((step s e).rows (slot e))) :
    Linked h D (step s e) (store h t s e m) := by
  by_cases keep : Kept s e
  · refine ⟨store_canonical z.1 _ _ _ _, ?_⟩
    intro k hk
    by_cases hit : k = slot e
    · subst k
      rw [here z.1 keep]
      cases eq : (step s e).rows (slot e) with
      | none => rfl
      | some r =>
        have w := (coherent ok e (slot e)).1 r eq
        exact ⟨pack m r,rfl,packed meta (widths keep r eq),⟨w.1,w.2.1⟩,rfl⟩
    · have ne : address h (slot e) ≠ address h k := fun g => hit (sep _ _ mem hk g).symm
      rw [elsewhere z.1 ne, (frame hit).1]
      exact z.2 k hk
  · rwa [discarded keep, store, if_neg keep]

theorem set_step {p : OraclePacket.Set} {u : Context} (z : Linked h D s t)
    (ok : Coherent s) (sep : Separate h D) (mem : D (p.tx.account,p.tx.doc))
    (meta : m.Valid) (packet : OraclePacket.Valid p)
    (pg : ∀ n, u.page = some n → n < 256^8) :
    Linked h D (step s ⟨.set p.tx,u⟩) (store h t s ⟨.set p.tx,u⟩ m) := by
  apply next (e := ⟨.set p.tx,u⟩) z ok sep mem meta
  intro kept r eq
  rw [rows_kept kept] at eq
  exact width (ok _).1 (before z mem) packet (set_kept kept) pg eq

theorem delete_step {a d : Nat} {u : Context} (z : Linked h D s t)
    (ok : Coherent s) (sep : Separate h D) (mem : D (a,d)) (meta : m.Valid) :
    Linked h D (step s ⟨.delete a d,u⟩) (store h t s ⟨.delete a d,u⟩ m) := by
  apply next (e := ⟨.delete a d,u⟩) z ok sep mem meta
  intro kept r eq
  rw [rows_kept kept] at eq
  obtain ⟨_, _, _, g⟩ := remove_applied (delete_kept kept)
  simp only [slot,index,localOp,g] at eq
  contradiction

end XRPL.OracleStore
