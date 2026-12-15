import RootMachine
import TreeInsert

/-! A computable payment-only builder with no system edits.
    See RootReplay.md for the admission boundary. -/
namespace XRPL.RootBuilder
open SHAMap Settlement RootMachine DigestBridge Seal
open SHAHalf (hash accountKey firstHalf)

def child (p : Finality.Header) (clock : Timing) (state tx : Tree) (balance : Int) :
    Option Block :=
  if good : p.seq.val+1 < 256^4 ∧ 0 ≤ balance ∧ balance.toNat < 256^8 then
    let header : Finality.Header :=
      ⟨⟨_,good.1⟩,⟨_,good.2.2⟩,hash (Finality.preimage p),
        firstHalf (txRootBytes tx),firstHalf (stateRootBytes state),
        p.time,clock.close,clock.resolution,if clock.agreed then 0 else 1⟩
    some ⟨header,⟨state,balance⟩,tx⟩
  else none

def build (p : Finality.Header) (clock : Timing) (t : Tree) (rs : List Receipt)
    (code : Receipt → Nat) : Option (List Record.Mark × Block) := do
  let (ms,v) ← execute accountKey hash (p.seq.val+1) code t rs
  let tx ← TreeInsert.build hash (Record.labels ms) rs
  let b ← child p clock v tx ((p.drops.val : Int) - (rs.map fee).sum)
  some (ms,b)

variable {e : Pipeline.Policy} {s u : Pipeline.State} {t : Tree}
  {rs : List Receipt} {ms : List Record.Mark} {b : Block}
  {p : Finality.Header} {clock : Timing} {items : List Closure.Item}
  {c d : Receipt → Nat} {height : Nat} {key : Nat → Key} {h : Hash}

theorem execute_codes (eq : ∀ r ∈ rs, c r = d r) :
    execute key h height c t rs = execute key h height d t rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rest ih =>
    have tail := fun w => ih (t := w) (fun q mem => eq q (List.mem_cons_of_mem _ mem))
    simp only [execute,tail,eq r List.mem_cons_self]

theorem child_eq {edits : List Mutation.Edit} (cl : RootSeal.Closed e hash p clock s t items rs u edits ms b) :
    child p clock b.state.tree b.tx ((p.drops.val : Int) - (rs.map fee).sum) = some b := by
  have burn := (RootSeal.header_accounting cl).2.1
  have drops : (p.drops.val : Int) - (rs.map fee).sum = (b.header.drops.val : Int) := by omega
  have ok : p.seq.val+1 < 256^4 ∧ 0 ≤ (b.header.drops.val : Int) ∧
      (b.header.drops.val : Int).toNat < 256^8 := by
    rw [← cl.sequence]
    exact ⟨b.header.seq.isLt,by omega,by simp⟩
  rw [drops,child,dif_pos ok]
  have seq : (⟨_,ok.1⟩ : Fin (256^4)) = b.header.seq := Fin.ext cl.sequence.symm
  have n : (⟨_,ok.2.2⟩ : Fin (256^8)) = b.header.drops := Fin.ext (by simp)
  have tx : firstHalf (txRootBytes b.tx) = b.header.txs :=
    (restore_tx _).trans cl.txRoot.symm
  have st : firstHalf (stateRootBytes b.state.tree) = b.header.state :=
    (restore_state _).trans cl.header.digest.symm
  simp only [seq,n,tx,st,← cl.parentHash,← cl.prior,← cl.clockTime,← cl.resolution,
    ← cl.flags]
  rw [← cl.header.supply]

theorem replay_codes (cl : RootSeal.Closed e hash p clock s t items rs u [] ms b)
    (real : e.key = accountKey) (code : Receipt → Nat)
    (same : ∀ z ∈ ms, code z.receipt = z.code) :
    build p clock t rs code = some (ms,b) := by
  obtain ⟨f,v,tr,done⟩ := cl.stored
  change some v = some b.state.tree at done
  obtain rfl := Option.some.inj done
  have codes : ∀ r ∈ rs, code r = f r := by
    intro r hr
    rw [← cl.receipts] at hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact (same z hz).trans (tr.generated _ hz).1
  rw [build,← real,execute_codes codes,← cl.sequence,execute_eq,tr.run,Option.bind_eq_bind,
    Option.some_bind]
  simp only [TreeInsert.build_eq,cl.transactions.done,Option.bind_eq_bind,Option.some_bind,
    child_eq cl]

theorem rebuild (cl : RootSeal.Closed e hash p clock s t items rs u [] ms b)
    (real : e.key = accountKey) : build p clock t rs (Record.result ms) = some (ms,b) := by
  have nd := cl.checked.distinct
  rw [← cl.receipts] at nd
  apply replay_codes cl real
  intro z hz
  rw [Record.result,Record.found nd hz]

theorem actual (codec : Pipeline.CodecOK e) (real : e.key = accountKey)
    (start : History.Represents hash p ⟨t,s.supply⟩)
    (width : p.seq.val + 1 < 256^4)
    (m : RootView.Mirror e hash (p.seq.val + 1) rs s t)
    (hr : Closure.run e s (RootSeal.schedule items) = some (rs,u))
    (maxCount : rs.length ≤ 2^32) (ids : TxMap.IDs hash rs) (timing : Timing) :
    ∃ marks block, RootSeal.Closed e hash p timing s t items rs u [] marks block ∧
      build p timing t rs (Record.result marks) = some (marks,block) := by
  obtain ⟨marks,block,cl⟩ := RootSeal.construct codec start width m hr maxCount ids
    (by simp [Mutation.ready] : Mutation.ready t []) (by simp [separate]) timing
  exact ⟨marks,block,cl,rebuild cl real⟩

end XRPL.RootBuilder
