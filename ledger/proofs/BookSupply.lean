import BookSequence

/-! Supply and all decoded ordinary balances from an ordered payment trace.
    A virtual tip changes the state root and drops, keeping the height fixed. -/
namespace XRPL.BookSupply
open Book
open LedgerPayment (Config)
open Record (Mark)
open SHAMap (Key Tree)
open PayUniverse (accounts)
open PayInput (baseAt)

def state (s : State) :=
  StateJournal.state (baseAt (fun _ => none) s.tree) (accounts s.tree) s.drops.val

def fees (ms : List Mark) := (ms.map Mark.receipt).map Settlement.fee
def sum (s : State) := Accounting.total (state s).entries

variable {n : Nat} {c : Config} {par : Finality.Header} {s u v : State}
  {bs : List Nat} {xs : List (List Nat)} {m : Mark} {ms : List Mark}

theorem snapshot (t : Tree) (ks : List Key) :
    Accounting.total (StateJournal.snapshot (baseAt (fun _ => none) t) ks) =
      RootTotals.total t ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [StateJournal.cons_snapshot,Accounting.total_append,ih]
    simp only [RootTotals.total,List.map_cons,List.sum_cons,baseAt,RootTotals.drops]
    cases TreeUpdate.getRow t k <;> simp [Accounting.total,Accounting.held]

theorem all_rows (s : State) : sum s = RootTotals.total s.tree (accounts s.tree) :=
  snapshot _ _

theorem single (can : Mutation.canonical s.tree) (h : Step n c par s bs m v) :
    Accounting.Commit (state s) (state v) (Settlement.fee m.receipt)
      (Settlement.fee m.receipt) := by
  have eq := BookSequence.stable (.cons h (.nil v)) can
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  unfold state
  rw [eq,(BookSequence.marked res).2]
  exact PaySupply.post can res

theorem trace (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v) :
    Accounting.Trace (state s) (state v) (fees ms).sum (fees ms).sum := by
  induction tr with
  | nil => exact .empty _
  | cons h _ ih => exact .next (single can h) (ih (canonical h))

theorem supply (tr : Trace n c par s xs ms v) :
    (v.drops.val : Int) + (fees ms).sum = (s.drops.val : Int) := by
  induction tr with
  | nil => simp [fees]
  | @cons s bs m u xs ms v h _ ih =>
    obtain ⟨_,p,_,_,b,_,_,res,rfl⟩ := h
    have eq : ((next b).drops.val : Int) + p.fee = s.drops.val := res.header.burn
    simp only [fees,List.map_cons,List.sum_cons,(BookSequence.marked res).2] at ih ⊢
    omega

theorem conserved (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v) :
    0 ≤ (fees ms).sum ∧ sum v + (fees ms).sum = sum s ∧
    (v.drops.val : Int) + (fees ms).sum = s.drops.val ∧
    (v.drops.val : Int) - sum v = (s.drops.val : Int) - sum s := by
  obtain ⟨lo,_,stored,burn,_⟩ := Accounting.trace_accounting (trace can tr)
  refine ⟨lo,stored,burn,?_⟩
  change sum v + (fees ms).sum = sum s at stored
  have := supply tr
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

theorem nonnegative (tr : Trace n c par s xs ms v) :
    ∀ f ∈ fees ms, 0 ≤ f := by
  induction tr with
  | nil => simp [fees]
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
    simp only [fees,List.map_cons,List.forall_mem_cons,(BookSequence.marked res).2]
    exact ⟨res.admission.valid.fee.1,ih⟩

theorem accumulator (tr : Trace n c par s xs ms v)
    (upper : (s.drops.val : Int) ≤ Accounting.cap) :
    NativeSupply.burn s.drops.val (fees ms) = some (v.drops.val : Int) ∧
    ∀ tree, NativeSupply.fees tree = fees ms →
      NativeSupply.collect tree = some (fees ms).sum := by
  have eq := supply tr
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

theorem complete (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v)
    (matched : (s.drops.val : Int) = sum s) (upper : sum s ≤ Accounting.cap) :
    (v.drops.val : Int) = sum v ∧ sum v ≤ sum s ∧ sum v ≤ Accounting.cap ∧
    Accounting.accountsInRange (state v).entries ∧
    NativeSupply.burn s.drops.val (fees ms) = some (sum v) := by
  obtain ⟨lo,eq,burn,_⟩ := conserved can tr
  have same : (v.drops.val : Int) = sum v := by omega
  exact ⟨same,by omega,by omega,bounded _,by rw [← same]; exact (accumulator tr (by omega)).1⟩

theorem amounts (s : State) : 0 ≤ sum s := by
  rw [all_rows,RootTotals.total]
  apply NativeSupply.nonnegative
  intro k _
  rw [RootTotals.drops,RootTotals.decoded]
  cases eq : RootView.read s.tree k with
  | none => exact Int.le_refl _
  | some r => exact (RootView.read_iff.mp eq).1.balance.1

theorem limits (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v) :
    0 ≤ (fees ms).sum ∧ (fees ms).sum ≤ sum s ∧
      (fees ms).sum ≤ (s.drops.val : Int) ∧ sum v ≤ sum s := by
  obtain ⟨lo,eq,burn,_⟩ := conserved can tr
  have positive := amounts v
  omega

theorem nonempty (tr : Trace n c par s xs ms v) (somePost : ms ≠ []) :
    (s.drops.val : Int) ≤ Accounting.cap ∧
      NativeSupply.burn s.drops.val (fees ms) = some (v.drops.val : Int) := by
  have cap : (s.drops.val : Int) ≤ Accounting.cap := by
    cases tr with
    | nil => contradiction
    | cons h _ =>
      obtain ⟨_,_,_,_,_,_,_,res,_⟩ := h
      exact res.admission.limits.cap
  exact ⟨cap,(accumulator tr cap).1⟩

end XRPL.BookSupply
