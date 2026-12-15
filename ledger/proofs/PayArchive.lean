import PayWindow

/-! Access to older sampled ledgers, including after a page switch. -/
namespace XRPL.PayArchive
open SHAMap (Tree Key Digest Blob lookup)
open SHAHalf (hash)
open SkipEntry (Row prior recentKey historyKey)
open PayWindow (Chain Sample Spaces Window record)
open HistoryPayment (Stored)
open LedgerPayment (Config)
open PayBlock (Certified)

/-- The highest sampled height in this page strictly before n. -/
structure Latest (n q last : Nat) : Prop where
  valid : Sample last
  bounds : q ≤ last ∧ last < n
  page : last/65536 = q/65536
  maximum : ∀ i, Sample i → i < n → i/65536 = q/65536 → i ≤ last

def Archive (chain : Chain) (n : Nat) (t : Tree) : Prop :=
  ∀ q, Sample q → q < n → ∃ row,
    Stored t (historyKey hash q) (some row) ∧ Latest n q row.last ∧
    Ancestry.hashAt row.hashes ((row.last-q)/256) = some (chain q)

noncomputable def openRow (state : Digest) (t : Tree) (k : Key) :=
  (SHAMap.verifyProofPath hash k state (AccountJournal.proofFor hash t k)).bind SkipCodec.decode

variable {chain : Chain} {n q : Nat} {par : Finality.Header} {t : Tree} {k : Key}
    {cfg : Config} {clock : Seal.Timing} {bs : List Nat} {ms : List Record.Mark}
    {b : Seal.Block} {state : Digest}

theorem first (chain : Chain) (t : Tree) : Archive chain 1 t := by
  rintro q ⟨pos,_,_⟩ lt
  omega

theorem advance (spaces : Spaces) (win : Window chain par.seq.val t)
    (archive : Archive chain par.seq.val t) (cert : Certified cfg par clock t bs ms b) :
    Archive (record chain par) b.header.seq.val b.state.tree := by
  rw [PayWindow.sequence cert]
  intro q sample lt
  have now (due : par.seq.val%256 = 0) : Sample par.seq.val := ⟨win.positive,win.width,due⟩
  by_cases write : par.seq.val%256 = 0 ∧ q/65536 = par.seq.val/65536
  · obtain ⟨h,seen,post⟩ := PayWindow.sample_write cert write.1
    obtain ⟨r,stored,init⟩ := win.pages par.seq.val
      ⟨now write.1,Nat.le_refl _,Or.inl (by omega)⟩
    cases PayWindow.stored_unique seen stored
    have priorOK := PayWindow.complete_past (Or.inl (by omega)) win.positive init
    obtain ⟨input,found⟩ := SkipEntry.all_samples priorOK write.1 sample.2.2 sample.1
      (by omega) write.2
    have current : record chain par par.seq.val = SHAHalf.hash (Finality.preimage par) := by
      simp [record]
    rw [current] at found
    have key : historyKey hash q = historyKey hash par.seq.val :=
      congrArg SHAHalf.hash input
    rw [key]
    refine ⟨_,post,⟨now write.1,⟨Nat.le_of_lt_succ lt,Nat.lt_succ_self _⟩,write.2.symm,?_⟩,found⟩
    intro i _ before _
    exact Nat.le_of_lt_succ before
  have less : q < par.seq.val := by
    have := sample.2.2
    omega
  obtain ⟨row,pre,last,found⟩ := archive q sample less
  have away (due : par.seq.val%256 = 0) : historyKey hash q ≠ historyKey hash par.seq.val :=
    spaces.pages _ _ sample (now due) (fun eq => write ⟨due,eq⟩)
  have post := (PayWindow.stored_frame cert (spaces.recent _ sample) away).mpr pre
  refine ⟨row,post,⟨last.valid,⟨last.bounds.1,Nat.lt_succ_of_lt last.bounds.2⟩,
    last.page,?_⟩,?_⟩
  · intro i si bound page
    have due := si.2.2
    exact last.maximum i si (by omega) page
  · rw [found,record,if_neg (Nat.ne_of_lt less)]

theorem opening {r : Row} (root : state = SHAMap.root hash t)
    (stored : Stored t k (some r)) : openRow state t k = some r := by
  rw [openRow,root,AccountJournal.proofFor,SHAMap.complete,stored.2]
  exact SkipCodec.decode_encode (stored.1 _ rfl)

theorem recent_proof (win : Window chain n t) (root : state = SHAMap.root hash t)
    (pos : 0 < q) (earlier : q < n) (near : n-q ≤ 256) :
    ∃ r, openRow state t (recentKey hash) = some r ∧ r.last + 1 = n ∧
      Ancestry.hashAt r.hashes (n-q-1) = some (chain q) := by
  obtain ⟨old,seen,last,eq⟩ := win.recent
  cases old with
  | none =>
    have len := congrArg List.length eq
    rw [Ancestry.recent_length] at len
    change 0 = _ at len
    omega
  | some r =>
    refine ⟨r,opening root seen,last r rfl,?_⟩
    change r.hashes = _ at eq
    rw [eq,Ancestry.recent_correct _ _ _ (by omega) (by omega),
      show n-1-(n-q-1) = q by omega]

theorem history_proof (archive : Archive chain n t) (root : state = SHAMap.root hash t)
    (sample : Sample q) (earlier : q < n) :
    ∃ r, openRow state t (historyKey hash q) = some r ∧ Latest n q r.last ∧
      Ancestry.hashAt r.hashes ((r.last-q)/256) = some (chain q) := by
  obtain ⟨r,seen,last,found⟩ := archive q sample earlier
  exact ⟨r,opening root seen,last,found⟩

/-- Only the two classes of release history preimages are needed. -/
def Input (xs : Blob) : Prop :=
  xs = SkipEntry.recentInput ∨ ∃ q, Sample q ∧ xs = SkipEntry.historyInput q

theorem collision (bad : ¬Spaces) :
    ∃ x y, Input x ∧ Input y ∧ DigestBridge.HalfCollision x y := by
  apply Classical.byContradiction
  intro safe
  apply bad
  constructor
  · intro q sq same
    exact safe ⟨_,_,Or.inr ⟨q,sq,rfl⟩,Or.inl rfl,SkipEntry.apart_inputs q,
      (DigestBridge.half_eq _ _).mp same⟩
  · intro i j si sj diff same
    have apart := mt (SkipEntry.same_page si.2.1 sj.2.1).mp diff
    exact safe ⟨_,_,Or.inr ⟨i,si,rfl⟩,Or.inr ⟨j,sj,rfl⟩,apart,
      (DigestBridge.half_eq _ _).mp same⟩

end XRPL.PayArchive
