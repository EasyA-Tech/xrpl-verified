import BookChain

/-! A parent processed within this path can be read back from the final
    authenticated history rows, even without any guarantee about earlier
    digests, future slots, or distinct hashes of unrelated key preimages. -/
namespace XRPL.BookMemory
open SHAMap (Tree Digest)
open SHAHalf (hash)
open Record (Mark)
open LedgerPayment (Config)
open Finality (Header)
open Seal (Block)
open BookChain (Child Path Batch Output parents)
open HistoryPayment (Stored)
open SkipEntry (recentKey historyKey)
open PayArchive (Latest openRow)
open Ancestry (hashAt offset_from_end)

def Short (d : Header) (n : Nat) (t : Tree) :=
  ∃ row, Stored t (recentKey hash) (some row) ∧ row.last + 1 = n ∧
    hashAt row.hashes (n-d.seq.val-1) = some (SHAHalf.hash (Finality.preimage d))

def Long (d : Header) (n : Nat) (t : Tree) :=
  historyKey hash d.seq.val ≠ recentKey hash ∧
  ∃ row, Stored t (historyKey hash d.seq.val) (some row) ∧ Latest n d.seq.val row.last ∧
    hashAt row.hashes ((row.last-d.seq.val)/256) = some (SHAHalf.hash (Finality.preimage d))

variable {n : Nat} {c : Config} {par p d : Header} {t w : Tree}
    {xs : Batch} {ms : List Mark} {b : Block} {batches : List Batch} {ds : List Output}

theorem newest (xs : List Digest) (h : Digest) : hashAt (xs ++ [h]) 0 = some h := by
  simp [offset_from_end]

theorem previous (xs : List Digest) (h : Digest) (i : Nat) :
    hashAt (xs ++ [h]) (i+1) = hashAt xs i := by
  simp [offset_from_end]

theorem evict (xs : List Digest) (i : Nat) (room : i+1 < 256) :
    hashAt (if xs.length = 256 then xs.drop 1 else xs) i = hashAt xs i := by
  split
  · rw [offset_from_end,offset_from_end,List.reverse_drop,List.getElem?_take,if_pos (by omega)]
  rfl

theorem short_now (h : Child n c par t xs ms b) : Short par b.header.seq.val b.state.tree := by
  obtain ⟨_,_,_,_,_,_,_,res⟩ := h
  refine ⟨_,BookWindow.recent_write res,res.sequence.symm,?_⟩
  rw [res.sequence,show par.seq.val + 1 - par.seq.val - 1 = 0 by omega]
  exact newest _ _

theorem short_next (h : Child n c par t xs ms b) (before : d.seq.val < par.seq.val)
    (near : b.header.seq.val - d.seq.val ≤ 256) (was : Short d par.seq.val t) :
    Short d b.header.seq.val b.state.tree := by
  obtain ⟨_,_,_,_,loaded,_,_,res⟩ := h
  obtain ⟨r,seen,_,found⟩ := was
  cases PayWindow.stored_unique loaded.1 seen
  refine ⟨_,BookWindow.recent_write res,res.sequence.symm,?_⟩
  rw [res.sequence] at near ⊢
  rw [show par.seq.val+1-d.seq.val-1 = par.seq.val-d.seq.val-1+1 by omega]
  change hashAt ((if r.hashes.length = 256 then r.hashes.drop 1 else r.hashes) ++ [_]) _ = _
  rw [previous,evict _ _ (by omega)]
  exact found

theorem short_stays (tr : Path n c par t batches ds p w) (before : d.seq.val < par.seq.val)
    (near : p.seq.val - d.seq.val ≤ 256) (was : Short d par.seq.val t) : Short d p.seq.val w := by
  induction tr with
  | nil => exact was
  | cons h tail ih =>
    have eq := BookChain.sequence h
    have hi := (BookChain.height tail).2.1
    exact ih (by omega) near (short_next h before (by omega) was)

theorem short_path (tr : Path n c par t batches ds p w) (mem : d ∈ parents par ds)
    (near : p.seq.val - d.seq.val ≤ 256) : Short d p.seq.val w := by
  induction tr with
  | nil => simp [parents] at mem
  | cons h tail ih =>
    rw [parents] at mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact short_stays tail (by rw [BookChain.sequence h]; omega) near (short_now h)
    exact ih later near

theorem recent (tr : Path n c par t batches ds p w) (mem : d ∈ parents par ds)
    (near : p.seq.val - d.seq.val ≤ 256) :
    ∃ row, openRow p.state w (recentKey hash) = some row ∧ row.last + 1 = p.seq.val ∧
      hashAt row.hashes (p.seq.val-d.seq.val-1) = some (SHAHalf.hash (Finality.preimage d)) := by
  obtain ⟨r,seen,last,found⟩ := short_path tr mem near
  exact ⟨r,PayArchive.opening (BookChain.digest tr mem) seen,last,found⟩

theorem long_now (h : Child n c par t xs ms b) (due : par.seq.val%256 = 0) :
    Long par b.header.seq.val b.state.tree := by
  obtain ⟨_,_,_,_,loaded,_,_,res⟩ := h
  have details := loaded.2.2.2.2
  rw [if_pos due] at details
  refine ⟨details.2.1,_,(BookWindow.sample_write res due).2,?_,?_⟩
  · rw [res.sequence]
    refine ⟨⟨loaded.2.1,par.seq.isLt,due⟩,⟨Nat.le_refl _,Nat.lt_succ_self _⟩,rfl,?_⟩
    intro i _ hi _
    exact Nat.le_of_lt_succ hi
  rw [SkipEntry.history,Nat.sub_self]
  exact newest _ _

/-- A retained sampled digest cannot be overwritten by the first insert
    on a different page masquerading at its key. A successful loader checks
    both the old row endpoint and the capacity of the destination slot. -/
theorem long_next (h : Child n c par t xs ms b) (was : Long d par.seq.val t) :
    Long d b.header.seq.val b.state.tree := by
  obtain ⟨_,_,hist,v,loaded,tr,_,res⟩ := h
  obtain ⟨apart,row,seen,last,found⟩ := was
  have pre : Stored v.tree (historyKey hash d.seq.val) (some row) :=
    (BookLinks.stored tr).mpr seen
  refine ⟨apart,?_⟩
  rw [res.sequence]
  by_cases write : par.seq.val%256 = 0 ∧ historyKey hash d.seq.val = historyKey hash par.seq.val
  · obtain ⟨due,key⟩ := write
    have details := loaded.2.2.2.2
    rw [if_pos due] at details
    rw [key] at seen ⊢
    cases PayWindow.stored_unique details.1 seen
    have next := details.2.2.2 _ rfl
    have size := details.2.2.1
    change row.hashes.length ≤ SkipEntry.slot par.seq.val at size
    have positive := (seen.1 row rfl).2.1
    have same : par.seq.val/65536 = row.last/65536 := by
      unfold SkipEntry.slot at size
      omega
    have le := last.bounds.1
    refine ⟨_,(BookWindow.sample_write res due).2,
      ⟨⟨loaded.2.1,par.seq.isLt,due⟩,⟨by change d.seq.val ≤ par.seq.val; omega,Nat.lt_succ_self _⟩,
        same.trans last.page,fun _ _ hi _ => Nat.le_of_lt_succ hi⟩,?_⟩
    change hashAt (row.hashes ++ [_]) ((par.seq.val-d.seq.val)/256) = _
    rw [show (par.seq.val-d.seq.val)/256 = (row.last-d.seq.val)/256+1 by omega,previous]
    exact found
  have outside : par.seq.val%256 = 0 → historyKey hash d.seq.val ≠ historyKey hash par.seq.val :=
    fun due eq => write ⟨due,eq⟩
  refine ⟨row,(BookWindow.stored_frame res apart outside).mpr pre,
    ⟨last.valid,⟨last.bounds.1,Nat.lt_succ_of_lt last.bounds.2⟩,last.page,?_⟩,found⟩
  intro i ok earlier page
  apply last.maximum _ ok _ page
  apply Nat.lt_of_not_le
  intro eq
  have equal : i = par.seq.val := by omega
  subst i
  exact outside ok.2.2 (by simp [historyKey,SkipEntry.historyInput,page])

theorem long_stays (tr : Path n c par t batches ds p w) (was : Long d par.seq.val t) :
    Long d p.seq.val w := by
  induction tr with
  | nil => exact was
  | cons h _ ih => exact ih (long_next h was)

theorem long_path (tr : Path n c par t batches ds p w) (mem : d ∈ parents par ds)
    (due : d.seq.val%256 = 0) : Long d p.seq.val w := by
  induction tr with
  | nil => simp [parents] at mem
  | cons h tail ih =>
    rw [parents] at mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact long_stays tail (long_now h due)
    exact ih later

theorem sampled (tr : Path n c par t batches ds p w) (mem : d ∈ parents par ds)
    (due : d.seq.val%256 = 0) :
    ∃ row, openRow p.state w (historyKey hash d.seq.val) = some row ∧
      Latest p.seq.val d.seq.val row.last ∧
      hashAt row.hashes ((row.last-d.seq.val)/256) = some (SHAHalf.hash (Finality.preimage d)) := by
  obtain ⟨_,r,seen,last,found⟩ := long_path tr mem due
  exact ⟨r,PayArchive.opening (BookChain.digest tr mem) seen,last,found⟩

/-- Among sampled parents already traversed, the two kinds of key
    separation follow from actual successful application. -/
theorem distinct {a : Header} (tr : Path n c par t batches ds p w)
    (mem : d ∈ parents par ds) (due : d.seq.val%256 = 0)
    (other : a ∈ parents par ds) (active : a.seq.val%256 = 0) :
    historyKey hash d.seq.val ≠ recentKey hash ∧
      (historyKey hash d.seq.val = historyKey hash a.seq.val ↔
        d.seq.val/65536 = a.seq.val/65536) := by
  obtain ⟨apart,r,seen,last,_⟩ := long_path tr mem due
  obtain ⟨_,s,seen',last',_⟩ := long_path tr other active
  refine ⟨apart,?_,fun eq => by simp [historyKey,SkipEntry.historyInput,eq]⟩
  intro eq
  rw [eq] at seen
  cases PayWindow.stored_unique seen seen'
  exact last.page.symm.trans last'.page

end XRPL.BookMemory
