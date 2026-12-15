import BookPath

/-! Consequences for the raw submitted batches and the returned blocks. -/
namespace XRPL.BookProof
open BookChain (Batch Output parents)
open BookPath (Input History submitted batches run)
open BookHistory (marks)
open BookSupply (fees)
open SHAMap (Tree)
open LedgerPayment (Config)
open Record (Mark)
open SignedClose (Primitives config Signed)
open Finality (Header)
open RootTotals (total)
open PayUniverse (accounts)
open Settlement (packet)
open BookSequence (token paid)
open SHAHalf (hash)
open SkipEntry (recentKey historyKey)
open PayArchive (openRow Latest)
open Ancestry (hashAt)

def charges (ds : List Output) := (marks ds).map (fun m => (packet m.receipt).fee)
def packets (ds : List Output) := (marks ds).map (fun m => packet m.receipt)

variable {n : Nat} {c : Config} {par p : Header} {t w : Tree} {ins : List Input}
    {ds : List Output} {ms : List Mark} {b : Seal.Block} {m : Mark} {i : Nat}
    {q : Primitives} {prior : FeeSettings.Schedule} {rules : Activation.Rules}

theorem item (_h : History n c par t ins ds p w) (mem : m ∈ marks ds) :
    ∃ ms b, ∃ i : Nat, (ms,b) ∈ ds ∧ ms[i]? = some m := by
  obtain ⟨ms,hit,inside⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨a,b⟩,member,rfl⟩ := List.mem_map.mp hit
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp inside
  exact ⟨_,_,_,member,atIndex⟩

theorem fee (h : History n c par t ins ds p w) : charges ds = fees (marks ds) := by
  unfold charges fees
  rw [List.map_map]
  apply List.map_congr_left
  intro a member
  obtain ⟨_,_,_,mem,hit⟩ := item h member
  obtain ⟨_,_,_,_,_,cert⟩ := BookPath.block h mem
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,step,_⟩ := BookResult.at_index cert hit
  exact (BookRun.mark step).2.2.2.symm

theorem raw (h : History n c par t ins ds p w) :
    ((packets ds).map PaymentPacket.encode).Perm (submitted ins) := by
  have pm := BookPath.wires h
  simp only [batches,BookResult.ordered,BookTx.receipts,Settlement.wire,List.map_map,
    Function.comp_def] at pm
  simpa only [packets,marks,List.map_flatten,List.map_map,Function.comp_def] using pm

structure Result (n : Nat) (c : Config) (par : Header) (t : Tree) (ins : List Input)
    (ds : List Output) (p : Header) (w : Tree) : Prop where
  execution : History n c par t ins ds p w
  length : ins.length = ds.length
  height : p.seq.val = par.seq.val + ins.length
  linked : Finality.linked hash p (parents par ds).reverse
  submittedOnce : ((packets ds).map PaymentPacket.encode).Perm (submitted ins)
  noDuplicates : (submitted ins).Nodup
  noReuse : ((marks ds).map token).Nodup
  noReplay : ∀ bs ∈ submitted ins, ∀ cfg f parent,
    StoredPayment.check (LedgerPayment.auth cfg) f parent w bs = none
  ordinary : PaySequence.Positive t → PaySequence.Positive w ∧ ∀ a ∈ marks ds, paid a
  balances : total w (accounts w) + (charges ds).sum = total t (accounts t)
  supply : (p.drops.val : Int) + (charges ds).sum = par.drops.val
  recent : ∀ d ∈ parents par ds, p.seq.val - d.seq.val ≤ 256 →
    ∃ row, openRow p.state w (recentKey hash) = some row ∧ row.last + 1 = p.seq.val ∧
      hashAt row.hashes (p.seq.val-d.seq.val-1) = some (SHAHalf.hash (Finality.preimage d))
  sampled : ∀ d ∈ parents par ds, d.seq.val%256 = 0 →
    ∃ row, openRow p.state w (historyKey hash d.seq.val) = some row ∧
      Latest p.seq.val d.seq.val row.last ∧
      hashAt row.hashes ((row.last-d.seq.val)/256) = some (SHAHalf.hash (Finality.preimage d))

theorem result_iff (can : Mutation.canonical t) :
    run n c par t ins = some (ds,p,w) ↔ Result n c par t ins ds p w := by
  rw [BookPath.run_iff can]
  refine ⟨fun h => ?_,Result.execution⟩
  have tr := BookPath.path h
  have pm := BookPath.wires h
  obtain ⟨_,a,d,_⟩ := BookHistory.conserved can tr
  rw [← fee h] at a d
  refine ⟨h,BookPath.length h,?_,BookChain.linked tr,raw h,
    pm.nodup_iff.mp (BookHistory.unique_bytes tr),BookHistory.distinct tr,?_,
    BookHistory.steps tr,a,d,fun _ m => BookMemory.recent tr m,
    fun _ m => BookMemory.sampled tr m⟩
  · rw [BookPath.length h,← (BookChain.height tr).1]
    exact (BookChain.height tr).2.1
  exact fun _ mem => BookHistory.no_replay tr (pm.mem_iff.mpr mem)

theorem signed (can : Mutation.canonical t)
    (done : run n (config q prior rules) par t ins = some (ds,p,w)) (mem : (ms,b) ∈ ds)
    (hit : ms[i]? = some m) :
    ∃ a u ct ys, (ct,ys) ∈ ins ∧ BookResult.AtIndex n (config q prior rules) a u ys ms b i m ∧
      (packet m.receipt).src = q.account (packet m.receipt).key ∧ Signed q (packet m.receipt) := by
  obtain ⟨_,_,_,_,inside,cert⟩ := BookPath.block ((BookPath.run_iff can).mp done) mem
  exact ⟨_,_,_,_,inside,BookResult.signed cert hit⟩
end XRPL.BookProof
