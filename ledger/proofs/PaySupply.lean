import PayUniverse
import NativeSupply

/-! Reconcile all required-field account balances from the current
    and previous serialized trees across a successful history. -/
namespace XRPL.PaySupply
open PayPath PayUniverse
open SHAMap (Key Tree)
open PayInput (baseAt load)

def state (s : State) :=
  StateJournal.state (baseAt (fun _ => none) s.tree) (accounts s.tree) s.header.drops.val

def fees (ds : List Child) := ds.map fun d => d.packet.fee
def sum (s : State) := Accounting.total (state s).entries

variable {sys : System} {s v : State} {i : Input} {d : Child}
  {is : List Input} {ds : List Child}

theorem post {rules : Activation.Rules} {e : StoredPayment.Crypto}
    {f : StoredPolicy.Fees} {clock : Seal.Timing} {t : Tree} {par : Finality.Header}
    {bs : List Nat} {p : PaymentPacket.Packet} {x y : RootCodec.Row} {edits : List Mutation.Edit}
    {ms : List Record.Mark} {b : Seal.Block} (can : Mutation.canonical t)
    (res : PayBlock.Result rules e f par clock t bs p x y edits ms b) :
    Accounting.Commit
      (StateJournal.state (baseAt (fun _ => none) t) (accounts t) par.drops.val)
      (StateJournal.state (baseAt (fun _ => none) b.state.tree) (accounts t) b.header.drops.val)
      p.fee p.fee := by
  have posted := res.accounting (fun _ => none) (collect t)
  have h := PayInput.accepted (fun _ => none) rules res.admission
  have eq := cover h res.admission.src res.admission.dst can
  unfold PayBlock.LedgerCommit at posted
  rw [eq] at posted
  exact posted

theorem single (can : Mutation.canonical s.tree) (step : Step sys s i d) :
    Accounting.Commit (state s) (state (after d)) d.packet.fee d.packet.fee := by
  obtain ⟨_,_,_,_,_,_,_,_,res⟩ := step.read
  have eq := stable (.cons step (.nil (after d))) can
  unfold state
  rw [eq]
  exact post can res

theorem trace (can : Mutation.canonical s.tree) (tr : Trace sys s is ds v) :
    Accounting.Trace (state s) (state v) (fees ds).sum (fees ds).sum := by
  induction tr with
  | nil => exact .empty _
  | cons h _ ih => exact .next (single can h) (ih (PayPath.canonical h))

theorem conserved (can : Mutation.canonical s.tree) (tr : Trace sys s is ds v) :
    0 ≤ (fees ds).sum ∧ sum v + (fees ds).sum = sum s ∧
    (v.header.drops.val : Int) + (fees ds).sum = s.header.drops.val ∧
    (v.header.drops.val : Int) - sum v = (s.header.drops.val : Int) - sum s := by
  obtain ⟨lo,_,stored,burn,_⟩ := Accounting.trace_accounting (trace can tr)
  refine ⟨lo,stored,burn,?_⟩
  change sum v + (fees ds).sum = sum s at stored
  have := supply tr
  unfold fees at stored
  omega

theorem bounded (s : State) : Accounting.accountsInRange (state s).entries := by
  intro e mem
  obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp
    (show e ∈ (accounts s.tree).filterMap (baseAt (fun _ => none) s.tree) from mem)
  rw [baseAt,StoredPayment.row] at hit
  cases rd : RootView.read s.tree k with
  | none => rw [rd] at hit; contradiction
  | some a =>
    rw [rd] at hit
    cases Option.some.inj hit
    exact decide_eq_true (RootView.read_iff.mp rd).1.balance

theorem nonnegative (tr : Trace sys s is ds v) :
    ∀ f ∈ fees ds, 0 ≤ f := by
  intro f hf
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hf
  exact (PayPathSeq.valid tr q mem).1.fee.1

theorem accumulator (tr : Trace sys s is ds v)
    (upper : (s.header.drops.val : Int) ≤ Accounting.cap) :
    NativeSupply.burn s.header.drops.val (fees ds) = some (v.header.drops.val : Int) ∧
    ∀ tree, NativeSupply.fees tree = fees ds →
      NativeSupply.collect tree = some (fees ds).sum := by
  have eq : (v.header.drops.val : Int) + (fees ds).sum = s.header.drops.val := supply tr
  have pos := nonnegative tr
  have lo := NativeSupply.sum_pos pos
  have before := NativeSupply.fits_cap (Int.ofNat_nonneg _) upper
  constructor
  · rw [NativeSupply.burn,NativeSupply.accumulate_ok (by omega) pos (by omega),
      Int.zero_add,Option.some_bind,Arithmetic.checkedSub_exact before]
    exact Arithmetic.expected_some.mpr ⟨NativeSupply.fits_cap (by omega) (by omega),by omega⟩
  intro tree matchFees
  rw [← matchFees]
  exact NativeSupply.grouped tree (by rwa [matchFees]) (by rw [matchFees]; omega)

theorem complete (can : Mutation.canonical s.tree) (tr : Trace sys s is ds v)
    (matched : (s.header.drops.val : Int) = sum s) (upper : sum s ≤ Accounting.cap) :
    (v.header.drops.val : Int) = sum v ∧ sum v ≤ sum s ∧ sum v ≤ Accounting.cap ∧
    Accounting.accountsInRange (state v).entries ∧
    NativeSupply.burn s.header.drops.val (fees ds) = some (sum v) := by
  obtain ⟨lo,eq,burn,_⟩ := conserved can tr
  have same : (v.header.drops.val : Int) = sum v := by omega
  exact ⟨same,by omega,by omega,bounded _,by rw [← same]; exact (accumulator tr (by omega)).1⟩
end XRPL.PaySupply
