import RootSeal
import TreeUpdate
import DigestBridge

/-! Executable effect replay. Inputs are receipts, not untrusted proposals.
    The result is conditional on the modeled admission and route decision. -/
namespace XRPL.RootMachine
open SHAMap TreeUpdate Settlement RootCodec RootEffects

def conflict (x : Row) (id : Digest) (height : Nat) : Bool :=
  sameKey x.previousID id && x.previousLedger != height

theorem conflict_iff (x : Row) (id : Digest) (height : Nat) :
    conflict x id height = true ↔ ¬Compatible x id height := by
  simp [conflict,sameKey_iff,Compatible]

def effect (key : Nat → Key) (h : Hash) (height : Nat) (t : Tree) (r : Receipt) :
    Option (Tree × RootReplay.Changes) := do
  let id := TxMap.txID h r
  let src := key (packet r).src
  let x ← getRow t src
  if x.address ≠ (packet r).src ∨ conflict x id height then none else
  match r with
  | .paid p =>
    let dst := key p.dst
    let y ← getRow t dst
    if y.address ≠ p.dst ∨ conflict y id height ∨ sameKey src dst then none else
    let v ← updateTwo t src (RootCodec.encode (sent x p id height)) dst (RootCodec.encode (received y p id height))
    some (v,paymentChanges src dst x y p id height)
  | .charged p f =>
    let v ← update t src (RootCodec.encode (charged x p f id height))
    some (v,resetChanges src x p f id height)

def execute (key : Nat → Key) (h : Hash) (height : Nat) (code : Receipt → Nat) (t : Tree) :
    List Receipt → Option (List Record.Mark × Tree)
  | [] => some ([],t)
  | r :: rest => do
    let (w,changes) ← effect key h height t r
    let (ms,v) ← execute key h height code w rest
    some (⟨r,code r,Footprint.nodes changes⟩ :: ms,v)

/-- An externally admitted packet comes with either no fee override (paid)
    or its actual reset charge. No admission test is carried out here. -/
def importReceipt (bytes : List Nat) (overrideFee : Option Int) : Option Receipt := do
  let p ← PaymentPacket.decode bytes
  some (match overrideFee with
    | none => .paid p
    | some f => .charged p f)

def overrideFee : Receipt → Option Int
  | .paid _ => none
  | .charged _ f => some f

theorem import_eq {e : Pipeline.Policy} {s u : Pipeline.State}
    {bytes : List Nat} {r : Receipt} (commit : Commit e s bytes r u) :
    importReceipt bytes (overrideFee r) = some r := by
  have ok := accepted commit
  have dec := (PaymentPacket.decode_iff ..).mpr ⟨ok.2.1,ok.1⟩
  simp only [importReceipt,dec,Option.bind_eq_bind,Option.some_bind]
  cases r <;> rfl

open scoped Classical

theorem effect_eq (e : Pipeline.Policy) (h : Hash) (height : Nat) (t : Tree) (r : Receipt) :
    effect e.key h height t r = RootReplay.applyOne e h height t r := by
  cases r <;> simp only [effect,RootReplay.applyOne,RootReplay.put,conflict_iff,sameKey_iff,
    getRow,get_eq,RootView.read,updateTwo_eq,update_eq]

theorem execute_eq (e : Pipeline.Policy) (h : Hash) (height : Nat)
    (code : Receipt → Nat) (t : Tree) (rs : List Receipt) :
    execute e.key h height code t rs = RootReplay.replay e h height code t rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rest ih => simp only [execute,RootReplay.replay,effect_eq,ih]

theorem check_one {e : Pipeline.Policy} {h : Hash} {height : Nat} {s u : Pipeline.State}
    {rs : List Receipt} {t : Tree} {bytes : List Nat} {r : Receipt}
    (codec : Pipeline.CodecOK e) (width : height < 2^32)
    (start : RootView.Mirror e h height rs s t)
    (mem : r ∈ rs) (commit : Commit e s bytes r u) :
    ∃ v cs, ((importReceipt bytes (overrideFee r)).bind (effect e.key h height t)) =
      some (v,cs) ∧ RootReplay.Result e h height rs t r u v cs := by
  obtain ⟨v,cs,info⟩ := RootReplay.step codec width start mem commit
  exact ⟨v,cs,by rw [import_eq commit,Option.some_bind,effect_eq,info.run],info⟩

theorem check_block {e : Pipeline.Policy} {h : Hash} {s u : Pipeline.State} {t : Tree}
    {rs : List Receipt} {ms : List Record.Mark} {b : Seal.Block}
    {parent : Finality.Header} {clock : Seal.Timing} {items : List Closure.Item}
    {edits : List Mutation.Edit}
    (cl : RootSeal.Closed e h parent clock s t items rs u edits ms b) :
    ∃ code v, execute e.key h b.header.seq.val code t rs = some (ms,v) ∧
      Mutation.commit v edits = some b.state.tree ∧
      root h b.state.tree = b.header.state ∧ root (TxMap.txHash h) b.tx = b.header.txs := by
  obtain ⟨code,v,tr,done⟩ := cl.stored
  exact ⟨code,v,(execute_eq ..).trans tr.run,done,cl.header.digest.symm,cl.txRoot.symm⟩

end XRPL.RootMachine
