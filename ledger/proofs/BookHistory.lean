import BookBalances
import BookChain

/-! Aggregate the exact receipt movements across a path of committed
    children. Packet sequences are compared across block boundaries. -/
namespace XRPL.BookHistory
open BookChain (Batch Output Path)
open LedgerPayment (Config auth)
open SHAMap (Key Tree)
open Record (Mark)
open Finality (Header)
open Book (start)
open BookSupply (state fees sum)
open PaySequence (seq Positive)
open RootTotals (counter)
open PayUniverse (accounts)
open BookSequence (uses address token paid)
open Settlement (packet)

def marks (ds : List Output) := (ds.map Prod.fst).flatten

variable {n : Nat} {c : Config} {par p : Header} {t w : Tree}
    {batches : List Batch} {ds : List Output} {k : Key} {ks : List Key}

theorem append_int (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Int.add_assoc]

theorem append_nat (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

theorem combine {x y z : Accounting.State} {f g u v : Int}
    (first : Accounting.Trace x y f u) (last : Accounting.Trace y z g v) :
    Accounting.Trace x z (f+g) (u+v) := by
  induction first with
  | empty => simpa using last
  | next step _ ih =>
    rw [Int.add_assoc,Int.add_assoc]
    exact .next step (ih last)

theorem stable (tr : Path n c par t batches ds p w) (can : Mutation.canonical t) :
    accounts w = accounts t := by
  induction tr with
  | nil => rfl
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    exact (ih res.header.ok).trans (BookBalances.stable batch res can)

theorem trace (can : Mutation.canonical t) (tr : Path n c par t batches ds p w) :
    Accounting.Trace (state (start par t)) (state (start p w))
      (fees (marks ds)).sum (fees (marks ds)).sum := by
  induction tr with
  | nil => exact .empty _
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    simp only [marks,fees,List.map_cons,List.flatten_cons,List.map_append,append_int]
    exact combine (BookBalances.trace can batch res) (ih res.header.ok)

theorem supply (tr : Path n c par t batches ds p w) :
    (p.drops.val : Int) + (fees (marks ds)).sum = par.drops.val := by
  induction tr with
  | nil => simp [fees,marks]
  | @cons par t xs ms b rest ds p w child tail ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    have eq : (b.header.drops.val : Int) + (fees ms).sum = par.drops.val := by
      rw [res.amount]
      exact BookSupply.supply batch
    simp only [marks,fees,List.map_cons,List.flatten_cons,List.map_append,append_int] at ih eq ⊢
    omega

theorem conserved (can : Mutation.canonical t) (tr : Path n c par t batches ds p w) :
    0 ≤ (fees (marks ds)).sum ∧
    RootTotals.total w (accounts w) + (fees (marks ds)).sum = RootTotals.total t (accounts t) ∧
    (p.drops.val : Int) + (fees (marks ds)).sum = par.drops.val ∧
    (p.drops.val : Int) - RootTotals.total w (accounts w) =
      (par.drops.val : Int) - RootTotals.total t (accounts t) := by
  obtain ⟨lo,_,stored,burn,_⟩ := Accounting.trace_accounting (trace can tr)
  have sum_eq : sum (start p w) + (fees (marks ds)).sum = sum (start par t) := stored
  rw [BookSupply.all_rows,BookSupply.all_rows] at sum_eq
  refine ⟨lo,sum_eq,burn,?_⟩
  dsimp only [start] at sum_eq
  have := supply tr
  omega

theorem nonnegative (tr : Path n c par t batches ds p w) :
    ∀ f ∈ fees (marks ds), 0 ≤ f := by
  induction tr with
  | nil => simp [fees,marks]
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,_⟩ := child
    simp only [marks,fees,List.map_cons,List.flatten_cons,List.map_append,List.mem_append]
    intro f hit
    exact hit.elim (BookSupply.nonnegative batch f) (ih f)

theorem accumulator (tr : Path n c par t batches ds p w)
    (upper : (par.drops.val : Int) ≤ Accounting.cap) :
    NativeSupply.burn par.drops.val (fees (marks ds)) = some (p.drops.val : Int) ∧
    ∀ tree, NativeSupply.fees tree = fees (marks ds) →
      NativeSupply.collect tree = some (fees (marks ds)).sum := by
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

theorem complete (can : Mutation.canonical t) (tr : Path n c par t batches ds p w)
    (matched : (par.drops.val : Int) = RootTotals.total t (accounts t))
    (upper : (par.drops.val : Int) ≤ Accounting.cap) :
    (p.drops.val : Int) = RootTotals.total w (accounts w) ∧
    (p.drops.val : Int) ≤ (par.drops.val : Int) ∧ (p.drops.val : Int) ≤ Accounting.cap ∧
    Accounting.accountsInRange (state (start p w)).entries ∧
    NativeSupply.burn par.drops.val (fees (marks ds)) = some (RootTotals.total w (accounts w)) := by
  obtain ⟨lo,eq,burn,_⟩ := conserved can tr
  have same : (p.drops.val : Int) = RootTotals.total w (accounts w) := by omega
  exact ⟨same,by omega,by omega,BookSupply.bounded _,
    by rw [← same]; exact (accumulator tr upper).1⟩

theorem balance (tr : Path n c par t batches ds p w) (k : Key) :
    RootTotals.drops w k = RootTotals.drops t k + ((marks ds).map (BookBalance.delta k)).sum := by
  induction tr with
  | nil => simp [marks]
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    rw [ih,BookBalances.balance batch res]
    simp only [marks,List.map_cons,List.flatten_cons,List.map_append,append_int,Int.add_assoc,start]

theorem net_change (tr : Path n c par t batches ds p w) (unique : ks.Nodup) :
    RootTotals.total w ks = RootTotals.total t ks + ((marks ds).map (BookBalance.net ks)).sum := by
  induction tr with
  | nil => simp [marks]
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    rw [ih,BookBalances.net_change batch res unique]
    simp only [marks,List.map_cons,List.flatten_cons,List.map_append,append_int,Int.add_assoc,start]

theorem total (tr : Path n c par t batches ds p w) (k : Key) :
    counter w k = counter t k + uses k (marks ds) := by
  induction tr with
  | nil => simp [marks,uses]
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    rw [ih,BookClose.counter res,BookSequence.total batch]
    simp only [marks,uses,List.map_cons,List.flatten_cons,List.map_append,append_nat,Nat.add_assoc,start]

theorem sequence {a : Nat} (tr : Path n c par t batches ds p w) (pre : seq t k = some a) :
    seq w k = some (a + uses k (marks ds)) ∧ a + uses k (marks ds) < 2^32 := by
  induction tr generalizing a with
  | nil => simp [marks,uses,pre,PaySequence.bounded pre]
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    have post := ih (BookBalances.sequence batch res pre).1
    simpa only [marks,uses,List.map_cons,List.flatten_cons,List.map_append,append_nat,Nat.add_assoc]
      using post

theorem absent (tr : Path n c par t batches ds p w) (k : Key) :
    seq w k = none ↔ seq t k = none := by
  induction tr with
  | nil => rfl
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    exact ih.trans (BookBalances.absent batch res k)

theorem steps (tr : Path n c par t batches ds p w) (pos : Positive t) :
    Positive w ∧ ∀ m ∈ marks ds, paid m := by
  induction tr with
  | nil => exact ⟨pos,by simp [marks]⟩
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    obtain ⟨safe,ok⟩ := BookBalances.steps batch res pos
    obtain ⟨final,rest⟩ := ih safe
    refine ⟨final,?_⟩
    simp only [marks,List.map_cons,List.flatten_cons,List.mem_append]
    exact fun m hit => hit.elim (ok m) (rest m)

theorem limits (tr : Path n c par t batches ds p w) :
    ∀ m ∈ marks ds, counter t (address m) ≤ (packet m.receipt).seq ∧
      (packet m.receipt).seq < counter w (address m) := by
  induction tr with
  | nil => simp [marks]
  | @cons par t xs ms b rest ds p w child tail ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    intro m mem
    rcases List.mem_append.mp mem with before|after
    · obtain ⟨prior,high⟩ := BookSequence.limits batch m before
      rw [total tail,BookClose.counter res]
      exact ⟨prior,Nat.lt_of_lt_of_le high (Nat.le_add_right ..)⟩
    obtain ⟨prior,high⟩ := ih m after
    rw [BookClose.counter res,BookSequence.total batch] at prior
    exact ⟨Nat.le_trans (Nat.le_add_right ..) prior,high⟩

theorem fresh_append {α : Type} {xs ys : List α} (a : xs.Nodup) (b : ys.Nodup)
    (apart : ∀ z ∈ xs, z ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    obtain ⟨outside,fresh⟩ := List.nodup_cons.mp a
    refine List.nodup_cons.mpr ⟨?_,ih fresh (fun z m => apart z (List.mem_cons_of_mem _ m))⟩
    intro hit
    exact (List.mem_append.mp hit).elim outside (apart x List.mem_cons_self)

theorem distinct (tr : Path n c par t batches ds p w) : ((marks ds).map token).Nodup := by
  induction tr with
  | nil => exact .nil
  | cons child tail ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    simp only [marks,List.map_cons,List.flatten_cons,List.map_append]
    refine fresh_append (BookSequence.distinct batch) ih ?_
    intro id before after
    obtain ⟨q,first,rfl⟩ := List.mem_map.mp before
    obtain ⟨r,last,eq⟩ := List.mem_map.mp after
    obtain ⟨same,num⟩ := Prod.mk.inj eq
    have lo := (limits tail r last).1
    rw [same,num,BookClose.counter res] at lo
    exact Nat.not_le_of_lt (BookSequence.limits batch q first).2 lo

theorem from_wire {bs : List Nat} (tr : Path n c par t batches ds p w)
    (hit : bs ∈ batches.flatten) :
    ∃ m ∈ marks ds, PaymentPacket.decode bs = some (packet m.receipt) := by
  induction tr with
  | nil => contradiction
  | cons child _ ih =>
    obtain ⟨_,_,_,_,_,batch,_,_⟩ := child
    rcases List.mem_append.mp hit with before|after
    · obtain ⟨m,mem,eq⟩ := BookSequence.from_wire batch before
      exact ⟨m,List.mem_append.mpr (.inl mem),eq⟩
    obtain ⟨m,mem,eq⟩ := ih after
    exact ⟨m,List.mem_append.mpr (.inr mem),eq⟩

theorem unique_bytes (tr : Path n c par t batches ds p w) : batches.flatten.Nodup := by
  induction tr with
  | nil => exact .nil
  | cons child tail ih =>
    obtain ⟨_,_,_,_,_,batch,_,res⟩ := child
    refine fresh_append (BookSequence.unique_bytes batch) ih ?_
    intro bs before after
    obtain ⟨q,first,eq⟩ := BookSequence.from_wire batch before
    obtain ⟨r,last,eq'⟩ := from_wire tail after
    have same := Option.some.inj (eq'.symm.trans eq)
    have lo := (limits tail r last).1
    rw [address,same,BookClose.counter res] at lo
    exact Nat.not_le_of_lt (BookSequence.limits batch q first).2 lo

theorem unique_receipts (tr : Path n c par t batches ds p w) :
    ((marks ds).map Mark.receipt).Nodup := by
  apply BookSequence.distinct_of_map (BookSequence.packetToken ∘ packet)
  rw [List.map_map]
  exact distinct tr

theorem no_replay {bs : List Nat} (tr : Path n c par t batches ds p w)
    (hit : bs ∈ batches.flatten) (cfg : Config) (f : StoredPolicy.Fees) (parent : Header) :
    StoredPayment.check (auth cfg) f parent w bs = none := by
  cases eq : StoredPayment.check (auth cfg) f parent w bs with
  | none => rfl
  | some data =>
    obtain ⟨q,a,d⟩ := data
    have post := StoredPayment.check_iff.mp eq
    obtain ⟨j,mem,wire⟩ := from_wire tr hit
    rw [post.wire,PaymentPacket.decode_encode post.valid] at wire
    have lt := (limits tr j mem).2
    have src := post.src
    rw [LedgerPayment.account_index] at src
    rw [address,← Option.some.inj wire,counter,RootTotals.decoded,src] at lt
    change q.seq < a.sequence at lt
    rw [post.admitted.2.2.2.1] at lt
    exact False.elim (Nat.lt_irrefl _ lt)

end XRPL.BookHistory
