import PayBlock

/-! Inductive maintenance of the LedgerHashes rows a subsequent
    payment child may need. All prior content is read from the SHAMap. -/
namespace XRPL.PayWindow
open SHAMap (Tree Key Digest lookup)
open SHAHalf (hash)
open HistoryPayment (Stored Loaded Ended)
open SkipEntry (Row prior recentKey historyKey slot Complete)
open PayBlock (Certified)
open LedgerPayment (Config)

abbrev Chain := Nat → Digest

def record (chain : Chain) (par : Finality.Header) : Chain :=
  fun i => if i = par.seq.val then hash (Finality.preimage par) else chain i

def Sample (q : Nat) := 0 < q ∧ q < 2^32 ∧ q%256 = 0

/-- Distinctness only for the skip-list indices used at sample heights.
    Keys for different samples within one page are deliberately equal. -/
structure Spaces : Prop where
  recent : ∀ q, Sample q → historyKey hash q ≠ recentKey hash
  pages : ∀ i j, Sample i → Sample j → i/65536 ≠ j/65536 →
    historyKey hash i ≠ historyKey hash j

/-- The next due sample and the first samples of unopened pages. -/
def Pending (n q : Nat) :=
  Sample q ∧ n ≤ q ∧ (q < n+256 ∨ q%65536 = 0)

structure Window (chain : Chain) (n : Nat) (t : Tree) : Prop where
  positive : 0 < n
  width : n < 2^32
  recent : ∃ old, Stored t (recentKey hash) old ∧ Ended old n 1 ∧
    prior old = Ancestry.recent chain (n-1)
  pages : ∀ q, Pending n q →
    ∃ hist, Stored t (historyKey hash q) hist ∧ Complete chain q hist

/-- The page test used by the loader allows a suffix of the samples. -/
def Available (t : Tree) (q : Nat) :=
  ∃ hist, Stored t (historyKey hash q) hist ∧ (prior hist).length ≤ slot q ∧ Ended hist q 256

def Reload (t : Tree) (n : Nat) :=
  ∃ old hist, HistoryPayment.load hash t n = some (old,hist)

variable {chain : Chain} {n q : Nat} {par : Finality.Header} {t : Tree} {k : Key}
    {old hist : Option Row} {cfg : Config} {clock : Seal.Timing} {bs : List Nat}
    {ms : List Record.Mark} {b : Seal.Block}

theorem loaded (spaces : Spaces) (win : Window chain n t) :
    ∃ old hist, Loaded hash t n old hist := by
  obtain ⟨prev,stored,ended,eq⟩ := win.recent
  have len := (congrArg List.length eq).trans (Ancestry.recent_length ..)
  by_cases due : n%256 = 0
  · have sample : Sample n := ⟨win.positive,win.width,due⟩
    obtain ⟨row,found,init⟩ := win.pages n ⟨sample,Nat.le_refl _,Or.inl (by omega)⟩
    refine ⟨prev,row,stored,win.positive,len,ended,?_⟩
    rw [if_pos due]
    exact ⟨found,spaces.recent n sample,init.1.1,init.1.2.1⟩
  exact ⟨prev,none,stored,win.positive,len,ended,by rw [if_neg due]⟩

theorem reload (spaces : Spaces) (win : Window chain n t) : Reload t n := by
  obtain ⟨_,_,hit⟩ := loaded spaces win
  exact ⟨_,_,HistoryPayment.load_iff.mpr hit⟩

theorem stored_unique (a : Stored t k old) (d : Stored t k hist) : old = hist :=
  Option.some.inj ((HistoryPayment.stored_iff.mpr a).symm.trans
    (HistoryPayment.stored_iff.mpr d))

theorem different (a : Stored t k old) : RootView.read t k = none := by
  cases old <;> simp [RootView.read,a.2,PayMaintenance.disjoint]

theorem no_row (t : Tree) (k : Key) : Stored t k none ↔ lookup k 0 t = none := by
  simp [Stored]

theorem first_slot (zero : slot q = 0) :
    Available t q ↔ lookup (historyKey hash q) 0 t = none := by
  constructor
  · rintro ⟨r,found,len,_⟩
    cases r with
    | none => exact found.2
    | some r =>
      change r.hashes.length ≤ _ at len
      have pos := (found.1 _ rfl).2.1
      omega
  · intro empty
    exact ⟨none,(no_row ..).mpr empty,Nat.zero_le _,by simp [Ended]⟩

theorem sequence (cert : Certified cfg par clock t bs ms b) :
    b.header.seq.val = par.seq.val + 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,res,_⟩ := cert
  obtain ⟨_,cl⟩ := res.closed
  exact cl.sequence

theorem recent_write (cert : Certified cfg par clock t bs ms b) :
    ∃ a, Stored t (recentKey hash) a ∧ 0 < par.seq.val ∧
      (prior a).length = min (par.seq.val-1) 256 ∧
      Stored b.state.tree (recentKey hash)
        (some (SkipEntry.recent par.seq.val (hash (Finality.preimage par)) a)) := by
  obtain ⟨a,h,_,_,_,_,ok,_,_,edits⟩ := cert
  let r := SkipEntry.recent par.seq.val (hash (Finality.preimage par)) a
  have mem : SkipEntry.write (recentKey hash) a r ∈ SkipClose.plan hash par a h := by
    by_cases due : par.seq.val%256 = 0 <;> simp [SkipClose.plan,SkipEntry.edits,due,r]
  have eq := (edits _ mem).1
  rw [SkipEntry.write_key,SkipEntry.write_value] at eq
  have valid := SkipEntry.recent_valid (hash (Finality.preimage par)) a par.seq.isLt
    (by rw [ok.2.2.1]; omega)
  exact ⟨a,ok.1,ok.2.1,ok.2.2.1,fun _ same => Option.some.inj same ▸ valid,eq⟩

theorem sample_write (cert : Certified cfg par clock t bs ms b) (due : par.seq.val%256 = 0) :
    ∃ h, Stored t (historyKey hash par.seq.val) h ∧
      Stored b.state.tree (historyKey hash par.seq.val)
        (some (SkipEntry.history par.seq.val (hash (Finality.preimage par)) h)) := by
  obtain ⟨a,h,_,_,_,_,ok,_,_,edits⟩ := cert
  let r := SkipEntry.history par.seq.val (hash (Finality.preimage par)) h
  have mem : SkipEntry.write (historyKey hash par.seq.val) h r ∈ SkipClose.plan hash par a h := by
    simp [SkipClose.plan,SkipEntry.edits,due,r]
  have eq := (edits _ mem).1
  rw [SkipEntry.write_key,SkipEntry.write_value] at eq
  have found := ok.2.2.2.2
  rw [if_pos due] at found
  have valid := SkipEntry.history_valid (hash (Finality.preimage par)) h par.seq.isLt
    (HistoryPayment.bounded ok due).2
  exact ⟨h,found.1,fun _ same => Option.some.inj same ▸ valid,eq⟩

theorem account {d : Digest} {a : RootCodec.Row} (row : PayEvidence.Account t d k a) :
    RootView.read t k ≠ none := by
  have got := RootView.read_iff.mpr ⟨row.aligned.valid,row.raw⟩
  rw [got]
  exact Option.some_ne_none _

theorem stored_frame (cert : Certified cfg par clock t bs ms b) (short : k ≠ recentKey hash)
    (long : par.seq.val%256 = 0 → k ≠ historyKey hash par.seq.val) :
    Stored b.state.tree k old ↔ Stored t k old := by
  obtain ⟨a,h,_,_,_,_,_,_,res,_⟩ := cert
  have outside : ∀ ed ∈ SkipClose.plan hash par a h, ed.key ≠ k := by
    intro ed mem eq
    have hit := List.mem_map_of_mem (f := Mutation.Edit.key) mem
    rw [SkipClose.plan,SkipEntry.schedule,eq] at hit
    split at hit
    · rename_i due; simp [short,long due] at hit
    · simp [short] at hit
  have rule (miss : RootView.read t k = none ∨ RootView.read b.state.tree k = none) :
      lookup k 0 b.state.tree = lookup k 0 t := by
    refine res.rows.frame k ?_ (fun _ => ?_) outside
    · intro eq; subst k
      exact miss.elim (account res.rows.source) (account res.rows.posted)
    · intro eq; subst k
      exact miss.elim (account res.rows.dest) (account res.rows.received)
  exact ⟨fun x => ⟨x.1,(rule (.inr (different x))).symm.trans x.2⟩,
    fun x => ⟨x.1,(rule (.inl (different x))).trans x.2⟩⟩

theorem recent_ready (cert : Certified cfg par clock t bs ms b) :
    ∃ a, Stored b.state.tree (recentKey hash) a ∧ 0 < b.header.seq.val ∧
      (prior a).length = min (b.header.seq.val-1) 256 ∧ Ended a b.header.seq.val 1 := by
  obtain ⟨a,_,pos,size,got⟩ := recent_write cert
  rw [sequence cert]
  refine ⟨_,got,by omega,?_,?_⟩
  · change (SkipEntry.recent _ _ _).hashes.length = _
    rw [SkipEntry.recent_length _ _ _ (by omega)]
    omega
  · rintro _ eq; cases eq; rfl

/-- At a sample height the next load tests the page already in the
    current tree. At other heights, the recent write suffices. -/
theorem reload_iff (cert : Certified cfg par clock t bs ms b) :
    Reload b.state.tree b.header.seq.val ↔
      (b.header.seq.val%256 = 0 → historyKey hash b.header.seq.val ≠ recentKey hash ∧
        Available t b.header.seq.val) := by
  obtain ⟨a,got,pos,len,ended⟩ := recent_ready cert
  have seq := sequence cert
  constructor
  · rintro ⟨_,h,hit⟩ due
    have ok := (HistoryPayment.load_iff.mp hit).2.2.2.2
    rw [if_pos due] at ok
    exact ⟨ok.2.1,h,(stored_frame cert ok.2.1 (by omega)).mp ok.1,ok.2.2⟩
  intro condition
  by_cases due : b.header.seq.val%256 = 0
  · obtain ⟨apart,h,seen,sized,last⟩ := condition due
    refine ⟨a,h,HistoryPayment.load_iff.mpr ⟨got,pos,len,ended,?_⟩⟩
    rw [if_pos due]
    exact ⟨(stored_frame cert apart (by omega)).mpr seen,apart,sized,last⟩
  exact ⟨a,none,HistoryPayment.load_iff.mpr ⟨got,pos,len,ended,by rw [if_neg due]⟩⟩

theorem rollover (cert : Certified cfg par clock t bs ms b)
    (boundary : b.header.seq.val%65536 = 0) :
    Reload b.state.tree b.header.seq.val ↔ historyKey hash b.header.seq.val ≠ recentKey hash ∧
      lookup (historyKey hash b.header.seq.val) 0 t = none := by
  rw [reload_iff cert,first_slot (by unfold slot; omega)]
  exact ⟨fun h => h (by omega),fun h _ => h⟩
  
theorem first (chain : Chain) (t : Tree)
    (short : lookup (recentKey hash) 0 t = none)
    (long : ∀ q, Pending 1 q → lookup (historyKey hash q) 0 t = none) :
    Window chain 1 t := by
  refine ⟨by decide,by decide,⟨none,(no_row ..).mpr short,by simp [Ended],rfl⟩,?_⟩
  intro q eligible
  have empty : SkipEntry.occupancy q = 0 := by
    unfold Pending Sample at eligible
    unfold SkipEntry.occupancy slot
    split <;> omega
  exact ⟨none,(no_row ..).mpr (long q eligible),SkipEntry.start_page _ _,
    empty.symm,⟨fun _ => empty,fun _ => rfl⟩⟩

theorem recent_past (bound : n < par.seq.val) :
    Ancestry.recent (record chain par) n = Ancestry.recent chain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (by omega)
    simp only [Ancestry.recent,prev]
    simp [record,show n+1 ≠ par.seq.val by omega]

theorem complete_past (time : q < par.seq.val + 256 ∨ q%65536 = 0)
    (pos : 0 < par.seq.val) (ok : Complete chain q hist) :
    Complete (record chain par) q hist := by
  refine ⟨⟨ok.1.1,ok.1.2.1,?_⟩,ok.2⟩
  intro i mem
  have lt : q - (i+1)*256 < par.seq.val := by
    have len := ok.1.1
    unfold slot at len
    omega
  rw [ok.1.2.2 i mem,record,if_neg (Nat.ne_of_lt lt)]

theorem recent_next (win : Window chain par.seq.val t)
    (cert : Certified cfg par clock t bs ms b) :
    ∃ a, Stored b.state.tree (recentKey hash) a ∧ Ended a b.header.seq.val 1 ∧
      prior a = Ancestry.recent (record chain par) (b.header.seq.val-1) := by
  obtain ⟨a,was,pos,_,post⟩ := recent_write cert
  obtain ⟨priorRow,hp,_,aligned⟩ := win.recent
  cases stored_unique was hp
  have aligned' : prior a = Ancestry.recent (record chain par) (par.seq.val-1) :=
    aligned.trans (recent_past (by omega)).symm
  have eq := (SkipEntry.recent_roll pos aligned').1
  have same : record chain par par.seq.val = SHAHalf.hash (Finality.preimage par) := by simp [record]
  rw [same] at eq
  rw [sequence cert]
  exact ⟨_,post,by rintro _ ident; cases ident; rfl,eq⟩

theorem pending_cases (next : Pending (n+1) q) :
    (Pending n q ∧ (n%256 = 0 → n/65536 ≠ q/65536)) ∨
    (n%256 = 0 ∧ q = n+256 ∧ q/65536 = n/65536) := by
  unfold Pending Sample at *
  omega

theorem page_next (spaces : Spaces) (win : Window chain par.seq.val t)
    (cert : Certified cfg par clock t bs ms b) (next : Pending b.header.seq.val q) :
    ∃ row, Stored b.state.tree (historyKey hash q) row ∧ Complete (record chain par) q row := by
  rw [sequence cert] at next
  have sample (due : par.seq.val%256 = 0) : Sample par.seq.val := ⟨win.positive,win.width,due⟩
  rcases pending_cases next with ⟨eligible,outside⟩|⟨due,eq,same⟩
  · obtain ⟨row,seen,ok⟩ := win.pages q eligible
    have away (test : par.seq.val%256 = 0) :
        historyKey hash q ≠ historyKey hash par.seq.val :=
      spaces.pages q _ next.1 (sample test) (Ne.symm (outside test))
    exact ⟨row,(stored_frame cert (spaces.recent q next.1) away).mpr seen,
      complete_past eligible.2.2 win.positive ok⟩
  · obtain ⟨h,seen,post⟩ := sample_write cert due
    obtain ⟨r,stored,init⟩ := win.pages par.seq.val
      ⟨sample due,Nat.le_refl _,Or.inl (by omega)⟩
    cases stored_unique seen stored
    have ok := SkipEntry.advance win.positive due
      (complete_past (Or.inl (by omega)) win.positive init)
    have key : historyKey hash q = historyKey hash par.seq.val := by
      simp only [historyKey,SkipEntry.historyInput,same]
    rw [key]
    subst q
    have digest : record chain par par.seq.val = SHAHalf.hash (Finality.preimage par) := by simp [record]
    rw [if_pos same,digest] at ok
    exact ⟨_,post,ok⟩

theorem advance (spaces : Spaces) (win : Window chain par.seq.val t)
    (cert : Certified cfg par clock t bs ms b) :
    Window (record chain par) b.header.seq.val b.state.tree := by
  exact ⟨by rw [sequence cert]; omega,b.header.seq.isLt,recent_next win cert,
    fun _ h => page_next spaces win cert h⟩

end XRPL.PayWindow
