import BookClose
import PayArchive

/-! Inductive history maintenance for an arbitrary post-transaction tree.
    No transaction type or receipt list is fixed here. -/
namespace XRPL.BookWindow
open SHAMap (Tree Key lookup)
open SHAHalf (hash)
open SkipEntry (Row prior recentKey historyKey Complete)
open HistoryPayment (Stored Ended)
open PayWindow (Chain Spaces Sample Pending Window record Reload Available)
open PayArchive (Archive)
open BookClose (Result)

structure Same (n : Nat) (t v : Tree) : Prop where
  recent : lookup (recentKey hash) 0 v = lookup (recentKey hash) 0 t
  pages : ∀ q, Sample q → q < n ∨ Pending n q →
    lookup (historyKey hash q) 0 v = lookup (historyKey hash q) 0 t

variable {par : Finality.Header} {clock : Seal.Timing} {v tx t : Tree} {drops : Fin (256^8)}
    {old hist a : Option Row} {b : Seal.Block} {chain : Chain} {n q : Nat} {k : Key}

theorem same (short : lookup (recentKey hash) 0 v = lookup (recentKey hash) 0 t)
    (long : ∀ q, Sample q → lookup (historyKey hash q) 0 v = lookup (historyKey hash q) 0 t) :
    Same n t v := ⟨short,fun q h _ => long q h⟩

theorem transport (win : Window chain n t) (agree : Same n t v) : Window chain n v := by
  refine ⟨win.positive,win.width,?_,?_⟩
  · obtain ⟨r,stored,last,aligned⟩ := win.recent
    exact ⟨r,⟨stored.1,agree.recent.trans stored.2⟩,last,aligned⟩
  · intro i pending
    obtain ⟨r,stored,init⟩ := win.pages i pending
    exact ⟨r,⟨stored.1,(agree.pages i pending.1 (Or.inr pending)).trans stored.2⟩,init⟩

theorem transport_archive (arc : Archive chain n t) (agree : Same n t v) : Archive chain n v := by
  intro i sample earlier
  obtain ⟨r,stored,last,past⟩ := arc i sample earlier
  exact ⟨r,⟨stored.1,(agree.pages i sample (Or.inl earlier)).trans stored.2⟩,last,past⟩

theorem stored_frame (res : Result par clock v tx drops old hist b)
    (short : k ≠ recentKey hash) (long : par.seq.val%256 = 0 → k ≠ historyKey hash par.seq.val) :
    Stored b.state.tree k a ↔ Stored v k a := by
  have notWritten : ∀ ed ∈ SkipClose.plan hash par old hist, ed.key ≠ k := by
    intro ed mem eq
    have hit := List.mem_map_of_mem (f := Mutation.Edit.key) mem
    rw [SkipClose.plan,SkipEntry.schedule,eq] at hit
    split at hit
    · rename_i due; simp [short,long due] at hit
    · simp [short] at hit
  simp only [Stored,res.frame k notWritten]

theorem recent_write (res : Result par clock v tx drops old hist b) :
    Stored b.state.tree (recentKey hash)
      (some (SkipEntry.recent par.seq.val (hash (Finality.preimage par)) old)) := by
  let r := SkipEntry.recent par.seq.val (hash (Finality.preimage par)) old
  have mem : SkipEntry.write (recentKey hash) old r ∈ SkipClose.plan hash par old hist := by
    by_cases due : par.seq.val%256 = 0 <;> simp [SkipClose.plan,SkipEntry.edits,due,r]
  have eq := (res.edits _ mem).1
  rw [SkipEntry.write_key,SkipEntry.write_value] at eq
  have valid := SkipEntry.recent_valid (hash (Finality.preimage par)) old par.seq.isLt
    (by rw [res.loaded.2.2.1]; omega)
  exact ⟨fun _ sameRow => Option.some.inj sameRow ▸ valid,eq⟩

theorem sample_write (res : Result par clock v tx drops old hist b)
    (due : par.seq.val%256 = 0) :
    Stored v (historyKey hash par.seq.val) hist ∧
      Stored b.state.tree (historyKey hash par.seq.val)
        (some (SkipEntry.history par.seq.val (hash (Finality.preimage par)) hist)) := by
  let r := SkipEntry.history par.seq.val (hash (Finality.preimage par)) hist
  have mem : SkipEntry.write (historyKey hash par.seq.val) hist r ∈ SkipClose.plan hash par old hist := by
    simp [SkipClose.plan,SkipEntry.edits,due,r]
  have eq := (res.edits _ mem).1
  rw [SkipEntry.write_key,SkipEntry.write_value] at eq
  have found := res.loaded.2.2.2.2
  rw [if_pos due] at found
  have valid := SkipEntry.history_valid (hash (Finality.preimage par)) hist par.seq.isLt
    (HistoryPayment.bounded res.loaded due).2
  exact ⟨found.1,fun _ sameRow => Option.some.inj sameRow ▸ valid,eq⟩

theorem recent_ready (res : Result par clock v tx drops old hist b) :
    ∃ a, Stored b.state.tree (recentKey hash) a ∧ 0 < b.header.seq.val ∧
      (prior a).length = min (b.header.seq.val-1) 256 ∧ Ended a b.header.seq.val 1 := by
  have pos := res.loaded.2.1
  have size := res.loaded.2.2.1
  rw [res.sequence]
  refine ⟨_,recent_write res,by omega,?_,?_⟩
  · change (SkipEntry.recent _ _ _).hashes.length = _
    rw [SkipEntry.recent_length _ _ _ (by omega)]
    omega
  · rintro _ eq; cases eq; rfl

theorem reload_iff (res : Result par clock v tx drops old hist b) :
    Reload b.state.tree b.header.seq.val ↔
      (b.header.seq.val%256 = 0 → historyKey hash b.header.seq.val ≠ recentKey hash ∧
        Available v b.header.seq.val) := by
  obtain ⟨r,got,pos,len,ended⟩ := recent_ready res
  have seq := res.sequence
  constructor
  · rintro ⟨_,h,hit⟩ due
    have ok := (HistoryPayment.load_iff.mp hit).2.2.2.2
    rw [if_pos due] at ok
    exact ⟨ok.2.1,h,(stored_frame res ok.2.1 (by omega)).mp ok.1,ok.2.2⟩
  intro condition
  by_cases due : b.header.seq.val%256 = 0
  · obtain ⟨apart,h,seen,sized,last⟩ := condition due
    refine ⟨r,h,HistoryPayment.load_iff.mpr ⟨got,pos,len,ended,?_⟩⟩
    rw [if_pos due]
    exact ⟨(stored_frame res apart (by omega)).mpr seen,apart,sized,last⟩
  exact ⟨r,none,HistoryPayment.load_iff.mpr ⟨got,pos,len,ended,by rw [if_neg due]⟩⟩

theorem recent_next (win : Window chain par.seq.val v)
    (res : Result par clock v tx drops old hist b) :
    ∃ a, Stored b.state.tree (recentKey hash) a ∧ Ended a b.header.seq.val 1 ∧
      prior a = Ancestry.recent (record chain par) (b.header.seq.val-1) := by
  obtain ⟨priorRow,hp,_,aligned⟩ := win.recent
  cases PayWindow.stored_unique res.loaded.1 hp
  have pos := win.positive
  have aligned' : prior old = Ancestry.recent (record chain par) (par.seq.val-1) :=
    aligned.trans (PayWindow.recent_past (by omega)).symm
  have eq := (SkipEntry.recent_roll pos aligned').1
  have digest : record chain par par.seq.val = SHAHalf.hash (Finality.preimage par) := by simp [record]
  rw [digest] at eq
  rw [res.sequence]
  exact ⟨_,recent_write res,by rintro _ ident; cases ident; rfl,eq⟩

theorem page_next (spaces : Spaces) (win : Window chain par.seq.val v)
    (res : Result par clock v tx drops old hist b) (next : Pending b.header.seq.val q) :
    ∃ row, Stored b.state.tree (historyKey hash q) row ∧ Complete (record chain par) q row := by
  rw [res.sequence] at next
  have sample (due : par.seq.val%256 = 0) : Sample par.seq.val := ⟨win.positive,win.width,due⟩
  rcases PayWindow.pending_cases next with ⟨eligible,outside⟩|⟨due,eq,samePage⟩
  · obtain ⟨row,seen,ok⟩ := win.pages q eligible
    have away (test : par.seq.val%256 = 0) :
        historyKey hash q ≠ historyKey hash par.seq.val :=
      spaces.pages q _ next.1 (sample test) (Ne.symm (outside test))
    exact ⟨row,(stored_frame res (spaces.recent q next.1) away).mpr seen,
      PayWindow.complete_past eligible.2.2 win.positive ok⟩
  · obtain ⟨seen,post⟩ := sample_write res due
    obtain ⟨r,stored,init⟩ := win.pages par.seq.val
      ⟨sample due,Nat.le_refl _,Or.inl (by omega)⟩
    cases PayWindow.stored_unique seen stored
    have ok := SkipEntry.advance win.positive due
      (PayWindow.complete_past (Or.inl (by omega)) win.positive init)
    have key : historyKey hash q = historyKey hash par.seq.val := by
      simp only [historyKey,SkipEntry.historyInput,samePage]
    rw [key]
    subst q
    have digest : record chain par par.seq.val = SHAHalf.hash (Finality.preimage par) := by simp [record]
    rw [if_pos samePage,digest] at ok
    exact ⟨_,post,ok⟩

theorem advance (spaces : Spaces) (win : Window chain par.seq.val v)
    (res : Result par clock v tx drops old hist b) :
    Window (record chain par) b.header.seq.val b.state.tree := by
  exact ⟨by rw [res.sequence]; omega,b.header.seq.isLt,recent_next win res,
    fun _ h => page_next spaces win res h⟩

theorem archive (spaces : Spaces) (win : Window chain par.seq.val v)
    (archive : Archive chain par.seq.val v) (res : Result par clock v tx drops old hist b) :
    Archive (record chain par) b.header.seq.val b.state.tree := by
  rw [res.sequence]
  intro q sample lt
  have now (due : par.seq.val%256 = 0) : Sample par.seq.val := ⟨win.positive,win.width,due⟩
  by_cases write : par.seq.val%256 = 0 ∧ q/65536 = par.seq.val/65536
  · obtain ⟨seen,post⟩ := sample_write res write.1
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
  have post := (stored_frame res (spaces.recent _ sample) away).mpr pre
  refine ⟨row,post,⟨last.valid,⟨last.bounds.1,Nat.lt_succ_of_lt last.bounds.2⟩,
    last.page,?_⟩,?_⟩
  · intro i si bound page
    have due := si.2.2
    exact last.maximum i si (by omega) page
  · rw [found,record,if_neg (Nat.ne_of_lt less)]

end XRPL.BookWindow
