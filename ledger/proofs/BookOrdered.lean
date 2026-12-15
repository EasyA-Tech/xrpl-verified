import BookBuild
import BookOrder
import BookChain

/-! Derive the candidate set and schedule from raw bytes. A trace records
    every admitted receipt, including a fee-only rollback. -/
namespace XRPL.BookOrdered
open SHAMap (Tree)
open Book (start Trace)
open LedgerPayment (Config)
open Record (Mark)
open PaymentPacket (Packet encode)
open BookOrder (prepare decode order)
open BookChain (Batch Output)
open SHAHalf (hash)

def build (n : Nat) (c : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (xs : Batch) : Option Output := do
  let (_,qs) ← prepare xs
  BookBuild.build n c par clock t (qs.map encode)

def Certified (n : Nat) (c : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (xs : Batch) (ms : List Mark) (b : Seal.Block) : Prop :=
  ∃ ps set, xs = ps.map encode ∧ BookSet.Certified ps set ∧
    BookBuild.Certified n c par clock t ((order set ps).map encode) ms b

variable {n : Nat} {c : Config} {par : Finality.Header} {clock : Seal.Timing} {t set : Tree}
    {xs ys : Batch} {ms : List Mark} {b : Seal.Block} {ps qs : List Packet}

theorem permutation (h : xs.Perm ys) : build n c par clock t xs = build n c par clock t ys := by
  rw [build,build,BookOrder.permutation h]

theorem build_iff (can : Mutation.canonical t) :
    build n c par clock t xs = some (ms,b) ↔ Certified n c par clock t xs ms b := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨set,qs⟩,hit,res⟩
    obtain ⟨ps,rfl,cert,rfl⟩ := BookOrder.prepare_iff.mp hit
    exact ⟨_,_,rfl,cert,(BookBuild.build_iff can).mp res⟩
  rintro ⟨ps,set,rfl,cert,res⟩
  exact ⟨(set,order set ps),BookOrder.prepare_iff.mpr ⟨_,rfl,cert,rfl⟩,
    (BookBuild.build_iff can).mpr res⟩

theorem same_ids {s v : Book.State} (tr : Trace n c par s (qs.map encode) ms v) :
    BookTx.ids ms = BookSet.ids qs := by
  have pre : (BookTx.receipts ms).map TxMap.idInput =
      qs.map (fun p => TxMap.idInput (.paid p)) := by
    let key := fun bs => (84 :: 88 :: 78 :: 0 :: TxMap.bytes bs)
    have eq := congrArg (List.map key) (BookRun.wires tr)
    simp only [List.map_map,Function.comp_def,key] at eq
    simpa only [TxMap.idInput,TxMap.raw,Settlement.wire,Settlement.packet] using eq
  have post := congrArg (List.map SHAHalf.hash) pre
  simp only [List.map_map,Function.comp_def] at post
  simpa only [BookTx.ids,BookSet.ids,BookSet.key,TxMap.txID] using post

theorem membership (hit : prepare xs = some (set,qs)) :
    BookSet.Certified qs set ∧ (qs.map encode).Perm xs ∧
    qs.Pairwise (fun p q => Ordering.before (BookOrder.word (BookSet.salt set))
      (BookOrder.item p) (BookOrder.item q) = true) := by
  obtain ⟨ps,rfl,h,rfl⟩ := BookOrder.prepare_iff.mp hit
  have pm := BookOrder.perm set ps
  have tree := (BookSet.build_iff h.valid).mpr h
  rw [← BookSet.permutation pm] at tree
  exact ⟨BookSet.certify (fun p m => h.valid p (pm.mem_iff.mp m)) tree,
    pm.map encode,BookOrder.sorted h.unique _⟩

theorem exact_wires (h : Certified n c par clock t xs ms b) :
    ((BookTx.receipts ms).map Settlement.wire).Perm xs ∧ xs.Nodup ∧
    ms.length = xs.length := by
  obtain ⟨ps,set,rfl,_,_,_,_,_,_,tr,_,_⟩ := h
  have pm := (BookOrder.perm set ps).map encode
  rw [BookRun.wires tr,BookRun.length tr]
  exact ⟨pm,pm.nodup_iff.mp (BookSequence.unique_bytes tr),pm.length_eq⟩

theorem child (h : Certified n c par clock t xs ms b) :
    BookChain.Child n c par t ((BookTx.receipts ms).map Settlement.wire) ms b := by
  obtain ⟨_,_,_,_,_,old,hist,v,seen,tr,cert,res⟩ := h
  rw [BookRun.wires tr]
  exact ⟨clock,old,hist,v,seen,tr,cert,res⟩

theorem possible (can : Mutation.canonical t) (hit : prepare xs = some (set,qs)) :
    (∃ ms b, build n c par clock t xs = some (ms,b)) ↔
    BookBuild.Header par t xs ∧
    (∃ old hist, HistoryPayment.Loaded hash t par.seq.val old hist) ∧
    (∃ ms v, Trace n c par (start par t) (qs.map encode) ms v) := by
  obtain ⟨candidate,pm,_⟩ := membership hit
  have hdr : BookBuild.Header par t (qs.map encode) ↔ BookBuild.Header par t xs := by
    simp only [BookBuild.Header,pm.length_eq]
  have same : build n c par clock t xs = BookBuild.build n c par clock t (qs.map encode) := by rw [build,hit]; rfl
  simp only [same,BookBuild.build_iff can]
  constructor
  · rintro ⟨ms,_,ok,old,hist,v,h,tr,_⟩
    exact ⟨hdr.mp ok,⟨_,_,h⟩,⟨_,_,tr⟩⟩
  rintro ⟨hd,⟨old,hist,seen⟩,⟨ms,v,tr⟩⟩
  have nd : (BookTx.ids ms).Nodup := by rw [same_ids tr]; exact candidate.unique
  obtain ⟨tx,buildTx⟩ := (BookTx.exists_iff ms).mpr nd
  obtain ⟨b,_,res⟩ := BookLinks.construct (hdr.mpr hd).2.1 can seen tr clock tx
  obtain rfl := res.tx
  exact ⟨ms,b,hdr.mpr hd,_,_,_,seen,tr,
    (BookTx.build_iff (BookRun.valid tr (hdr.mpr hd).2.2.2)).mp buildTx,res⟩
end XRPL.BookOrdered
