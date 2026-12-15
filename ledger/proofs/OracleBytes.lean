import OracleStore

/-! Decode the two oracle packet profiles. The caller supplies validity for the
    exact signing message and common transaction inclusion observations. -/
namespace XRPL.OracleBytes

open OracleStore OracleLedger OracleCounters OracleWidths OracleHistory
open OraclePacket (Auth)
open OracleWire (Bytes)
open SHAMap (Hash Tree)

inductive Input where
  | set (packet : OraclePacket.Set)
  | delete (packet : OraclePacket.Delete)
  deriving DecidableEq, Repr

def Input.auth : Input → Auth
  | .set p => p.auth
  | .delete p => p.auth

def Input.encoding : Input → Bytes
  | .set p => OraclePacket.encode p
  | .delete p => OraclePacket.encodeDelete p

def Input.signing : Input → Bytes
  | .set p => OraclePacket.signing p
  | .delete p => OraclePacket.signingDelete p

def Input.valid : Input → Prop
  | .set p => OraclePacket.Valid p
  | .delete p => OraclePacket.ValidDelete p

def Input.op : Input → OracleDispatch.Op
  | .set p => .set p.tx
  | .delete p => .delete p.owner p.doc

def decode (bs : Bytes) : Option Input :=
  match OraclePacket.decode bs with
  | some p => some (.set p)
  | none => (OraclePacket.decodeDelete bs).map Input.delete

theorem decode_iff {bs : Bytes} {i : Input} :
    decode bs = some i ↔ i.valid ∧ bs = i.encoding := by
  cases i with
  | set p =>
    change _ ↔ OraclePacket.Valid p ∧ bs = OraclePacket.encode p
    rw [← OraclePacket.decode_iff]
    cases a : OraclePacket.decode bs <;> cases b : OraclePacket.decodeDelete bs <;>
      simp [decode, a, b]
  | delete p =>
    change _ ↔ OraclePacket.ValidDelete p ∧ bs = OraclePacket.encodeDelete p
    rw [← OraclePacket.decode_delete_iff]
    cases a : OraclePacket.decode bs with
    | none => cases b : OraclePacket.decodeDelete bs <;> simp [decode,a,b]
    | some q =>
      have bad : OraclePacket.decodeDelete bs ≠ some p := fun g =>
        OraclePacket.separate q p ((OraclePacket.decode_iff.mp a).2.symm.trans
          (OraclePacket.decode_delete_iff.mp g).2)
      simp [decode,a,bad]

structure Info where
  ctx : Context
  meta : Meta
  verify : Bytes → Bytes → Bytes → CommonFlight.Validity
  zeroID : Bytes → Bool

def event (u : Info) (i : Input) : Event :=
  let common : CommonFlight.Tx :=
    {fee := some i.auth.fee, sig := ⟨some i.auth.key, some i.auth.sig, none⟩,
     zeroID := u.zeroID i.encoding}
  let request := {u.ctx.request with tx := common, sequence := i.auth.seq, previous := false}
  ⟨i.op,{u.ctx with request, validity := u.verify i.auth.key i.signing i.auth.sig}⟩

def parse (raw : List (Bytes × Info)) : Option (List (Input × Info)) :=
  raw.mapM (fun z => (decode z.1).map (fun i => (i,z.2)))

def events (xs : List (Input × Info)) := xs.map (fun z => event z.2 z.1)

def ScopeOf (p : Scope) (k : Slot) := k.2 ∈ p.ids k.1

def Ready (p : Scope) (z : Input × Info) :=
  z.2.meta.Valid ∧ (∀ n, z.2.ctx.page = some n → n < 256^8) ∧
  Covered p (event z.2 z.1)

noncomputable def save (h : Hash) (s : World) (t : Tree) : List (Input × Info) → Tree
  | [] => t
  | (i,u)::tail =>
    let e := event u i
    save h (step s e) (store h t s e u.meta) tail

variable {raw : List (Bytes × Info)} {xs : List (Input × Info)}
    {p : Scope} {s : World} {h : Hash} {t : Tree}

theorem parse_iff : parse raw = some xs ↔
    (∀ z ∈ xs, z.1.valid) ∧ raw = xs.map (fun z => (z.1.encoding,z.2)) := by
  induction raw generalizing xs with
  | nil => cases xs <;> simp [parse]
  | cons z raw ih =>
    have eq : parse (z::raw) =
        (decode z.1).bind (fun i => (parse raw).map (fun ys => (i,z.2)::ys)) := by
      simp only [parse, List.mapM_cons]
      cases a : decode z.1 <;> simp
      generalize (List.mapM (fun z => (decode z.1).map (fun i => (i,z.2))) raw) = result
      cases result <;> rfl
    rw [eq]
    cases xs with
    | nil => simp [Option.bind_eq_some]
    | cons item xs =>
      simp only [Option.bind_eq_some, List.cons.injEq, decode_iff,
        ih, Prod.mk.injEq, List.forall_mem_cons, List.map_cons]
      rcases item with ⟨i,u⟩
      rcases z with ⟨b,w⟩
      simp [ih,and_assoc,and_left_comm,and_comm]

theorem stored (ok : Coherent s) (z : Linked h (ScopeOf p) s t)
    (sep : Separate h (ScopeOf p)) (valid : ∀ y ∈ xs, y.1.valid) (ready : ∀ y ∈ xs, Ready p y) :
    Linked h (ScopeOf p) (finish s (events xs)) (save h s t xs) := by
  induction xs generalizing s t with
  | nil => exact z
  | cons item xs ih =>
    obtain ⟨i,u⟩ := item
    have vi := valid (i,u) (by simp)
    obtain ⟨vm, pg, mem⟩ := ready (i,u) (by simp)
    have one : Linked h (ScopeOf p) (step s (event u i)) (store h t s (event u i) u.meta) := by
      cases i with
      | set q => exact set_step z ok sep mem vm vi pg
      | delete q => exact delete_step z ok sep mem vm
    exact ih (coherent ok _) one (fun j m => valid j (List.mem_cons_of_mem _ m))
      (fun j m => ready j (List.mem_cons_of_mem _ m))

def Final (p : Scope) (h : Hash) (s : World) (t : Tree) (xs : List (Input × Info)) :=
  let es := events xs
  let final := finish s es
  let tree := save h s t xs
  Coherent final ∧ Room p final ∧ Safe s es ∧ Linked h (ScopeOf p) final tree ∧
  other p final = other p s ∧
  (∀ a, ((final.counts a).owner : Int) = (s.counts a).owner + net a s es) ∧
  (∀ k, ScopeOf p k →
    (OracleKey.check h k.1 k.2 (SHAMap.root h tree)
      (SHAMap.walk h (address h k) 0 tree).reverse).map OracleRecord.Record.row = final.rows k) ∧
  (∀ k, s.rows k = none → ∀ q, final.rows k = some q →
    ∃ x c, OracleOrigin.latest k s none es = some (x,c) ∧ OracleOrigin.From k q x c)

theorem combined (ok : Coherent s) (room : Room p s) (z : Linked h (ScopeOf p) s t)
    (sep : Separate h (ScopeOf p)) (decoded : parse raw = some xs)
    (ready : ∀ y ∈ xs, Ready p y) :
    raw = xs.map (fun y => (y.1.encoding,y.2)) ∧ Final p h s t xs := by
  obtain ⟨valid, back⟩ := parse_iff.mp decoded
  have scope : ∀ e ∈ events xs, Covered p e := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    exact (ready y hy).2.2
  obtain ⟨room',safe,res,bounds⟩ := accounting ok room scope
  have saved := stored ok z sep valid ready
  exact ⟨back,history ok _,room',safe,saved,res,bounds,fun _ hit => path saved hit,
    fun _ emp _ live => OracleOrigin.from_empty ok emp live⟩

end XRPL.OracleBytes
