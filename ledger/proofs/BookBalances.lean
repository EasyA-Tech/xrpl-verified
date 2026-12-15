import BookBalance
import BookClose

/-! Transfer the trace equations to the final stored child, including
    its mandatory LedgerHashes updates. -/
namespace XRPL.BookBalances
open Book
open BookClose (Result)
open LedgerPayment (Config auth)
open SHAMap (Key Tree)
open Record (Mark)
open SkipEntry (Row)
open PaySequence (seq Positive)
open BookSequence (uses paid)
open BookSupply (state sum fees)
open PayUniverse (accounts)

variable {n : Nat} {c : Config} {par : Finality.Header} {s v : State}
  {xs : List (List Nat)} {ms : List Mark} {clock : Seal.Timing} {tx : Tree}
  {old hist : Option Row} {b : Seal.Block} {k : Key} {ks : List Key}

theorem stable (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (can : Mutation.canonical s.tree) :
    accounts b.state.tree = accounts s.tree :=
  (BookClose.accounts res).trans (BookSequence.stable tr can)

theorem sequence {a : Nat} (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (pre : seq s.tree k = some a) :
    seq b.state.tree k = some (a + uses k ms) ∧ a + uses k ms < 2^32 := by
  rw [BookClose.seq res]
  exact BookSequence.from_some tr pre

theorem absent (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (k : Key) :
    seq b.state.tree k = none ↔ seq s.tree k = none := by
  rw [BookClose.seq res]
  exact BookSequence.absent tr k

theorem steps (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (pos : Positive s.tree) :
    Positive b.state.tree ∧ ∀ m ∈ ms, paid m := by
  rw [BookClose.positive res]
  exact BookSequence.steps tr pos

theorem ordinary (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (clean : PositiveScan.check s.tree = true) :
    PositiveScan.check b.state.tree = true ∧ ∀ m ∈ ms, paid m := by
  rw [PositiveScan.check_iff res.header.ok]
  exact steps tr res ((PositiveScan.check_iff can).mp clean)

theorem no_replay {bs : List Nat} (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b)
    (hit : bs ∈ xs) (cfg : Config) (f : StoredPolicy.Fees) (parent : Finality.Header) :
    StoredPayment.check (auth cfg) f parent b.state.tree bs = none := by
  cases eq : StoredPayment.check (auth cfg) f parent b.state.tree bs with
  | none => rfl
  | some data =>
    obtain ⟨q,a,d⟩ := data
    have post := StoredPayment.check_iff.mp eq
    obtain ⟨j,mem,wire⟩ := BookSequence.from_wire tr hit
    rw [post.wire,PaymentPacket.decode_encode post.valid] at wire
    have lt := (BookSequence.limits tr j mem).2
    have src := post.src
    rw [LedgerPayment.account_index,res.accounts] at src
    rw [BookSequence.address,← Option.some.inj wire,RootTotals.counter,RootTotals.decoded,src] at lt
    change q.seq < a.sequence at lt
    rw [post.admitted.2.2.2.1] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

theorem balance (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (k : Key) :
    RootTotals.drops b.state.tree k =
      RootTotals.drops s.tree k + (ms.map (BookBalance.delta k)).sum :=
  (BookClose.drops_at res k).trans (BookBalance.balance tr k)

theorem net_change (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) (unique : ks.Nodup) :
    RootTotals.total b.state.tree ks =
      RootTotals.total s.tree ks + (ms.map (BookBalance.net ks)).sum :=
  (BookClose.subtotal res ks).trans (BookBalance.net_change tr unique)

theorem snapshot (res : Result par clock v.tree tx v.drops old hist b) :
    state (next b) = state v := by
  unfold state next
  dsimp only
  rw [BookClose.accounts res,res.balances,res.amount]

theorem trace (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) :
    Accounting.Trace (state s) (state (next b)) (fees ms).sum (fees ms).sum := by
  rw [snapshot res]
  exact BookSupply.trace can tr

theorem conserved (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) :
    0 ≤ (fees ms).sum ∧ sum (next b) + (fees ms).sum = sum s ∧
    (b.header.drops.val : Int) + (fees ms).sum = s.drops.val ∧
    (b.header.drops.val : Int) - sum (next b) = (s.drops.val : Int) - sum s := by
  rw [sum,snapshot res,res.amount]
  exact BookSupply.conserved can tr

theorem accumulator (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b)
    (upper : (s.drops.val : Int) ≤ Accounting.cap) :
    NativeSupply.burn s.drops.val (fees ms) = some (b.header.drops.val : Int) ∧
    ∀ tree, NativeSupply.fees tree = fees ms →
      NativeSupply.collect tree = some (fees ms).sum := by
  rw [res.amount]
  exact BookSupply.accumulator tr upper

theorem complete (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b)
    (matched : (s.drops.val : Int) = sum s) (upper : sum s ≤ Accounting.cap) :
    (b.header.drops.val : Int) = sum (next b) ∧ sum (next b) ≤ sum s ∧
    sum (next b) ≤ Accounting.cap ∧ Accounting.accountsInRange (state (next b)).entries ∧
    NativeSupply.burn s.drops.val (fees ms) = some (sum (next b)) := by
  rw [sum,snapshot res,res.amount]
  exact BookSupply.complete can tr matched upper

theorem ledger {t : Tree} (can : Mutation.canonical t) (tr : Trace n c par (start par t) xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) :
    RootTotals.total b.state.tree (accounts b.state.tree) + (fees ms).sum =
      RootTotals.total t (accounts t) ∧
    b.state.supply + (fees ms).sum = par.drops.val ∧
    (b.header.drops.val : Int) + (fees ms).sum = par.drops.val := by
  have stored := (conserved can tr res).2.1
  rw [BookSupply.all_rows,BookSupply.all_rows] at stored
  exact ⟨stored,BookClose.total_fee res (BookSupply.supply tr)⟩

end XRPL.BookBalances
