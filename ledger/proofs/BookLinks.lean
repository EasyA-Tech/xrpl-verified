import BookWindow
import Book

/-! A provisional payment trace cannot change the outcome of a
    LedgerHashes lookup. It only changes supported existing accounts. -/
namespace XRPL.BookLinks
open SHAMap (Key lookup)
open SHAHalf (hash accountKey)
open HistoryPayment (Stored Loaded)
open SkipEntry (Row recentKey historyKey)
open PayWindow (Chain Window Sample Spaces record)
open PayArchive (Archive)
open Book (Step Trace State)
open BookWindow (Same)
open BookClose (Result)

variable {n : Nat} {cfg : LedgerPayment.Config} {par : Finality.Header} {s v : State}
    {bs : List Nat} {xs : List (List Nat)} {m : Record.Mark} {ms : List Record.Mark}
    {k : Key} {old hist : Option Row} {chain : Chain}

theorem stored_step (step : Step n cfg par s bs m v) :
    Stored v.tree k old ↔ Stored s.tree k old := by
  obtain ⟨_,_,_,_,b,_,_,res,rfl⟩ := step
  have rule (miss : RootView.read s.tree k = none ∨ RootView.read b.state.tree k = none) :
      lookup k 0 b.state.tree = lookup k 0 s.tree := by
    refine res.rows.frame k ?_ (fun _ => ?_) (by simp)
    · intro eq; subst k
      exact miss.elim (PayWindow.account res.rows.source) (PayWindow.account res.rows.posted)
    · intro eq; subst k
      exact miss.elim (PayWindow.account res.rows.dest) (PayWindow.account res.rows.received)
  exact ⟨fun x => ⟨x.1,(rule (.inr (PayWindow.different x))).symm.trans x.2⟩,
    fun x => ⟨x.1,(rule (.inl (PayWindow.different x))).trans x.2⟩⟩

theorem stored (tr : Trace n cfg par s xs ms v) :
    Stored v.tree k old ↔ Stored s.tree k old := by
  induction tr with
  | nil => rfl
  | cons step _ ih => exact ih.trans (stored_step step)

theorem fetch (tr : Trace n cfg par s xs ms v) (k : Key) :
    SkipCodec.fetch v.tree k = SkipCodec.fetch s.tree k := by
  apply Option.eq_of_eq_some
  intro a
  rw [HistoryPayment.stored_iff,HistoryPayment.stored_iff,stored tr]

theorem load_at (tr : Trace n cfg par s xs ms v) (height : Nat) :
    HistoryPayment.load hash v.tree height = HistoryPayment.load hash s.tree height := by
  simp only [HistoryPayment.load,fetch tr]

theorem load (tr : Trace n cfg par s xs ms v) :
    HistoryPayment.load hash v.tree par.seq.val = HistoryPayment.load hash s.tree par.seq.val :=
  load_at tr _

theorem loaded_iff (tr : Trace n cfg par s xs ms v) :
    Loaded hash v.tree par.seq.val old hist ↔ Loaded hash s.tree par.seq.val old hist := by
  rw [← HistoryPayment.load_iff,← HistoryPayment.load_iff,load tr]

theorem loaded (tr : Trace n cfg par s xs ms v) (h : Loaded hash s.tree par.seq.val old hist) :
    Loaded hash v.tree par.seq.val old hist := (loaded_iff tr).mpr h

theorem unchanged (tr : Trace n cfg par s xs ms v) (was : Stored s.tree k old) :
    lookup k 0 v.tree = lookup k 0 s.tree :=
  ((stored tr).mpr was).2.trans was.2.symm

theorem window (tr : Trace n cfg par s xs ms v) (win : Window chain par.seq.val s.tree) :
    Window chain par.seq.val v.tree := by
  obtain ⟨a,seen,last,eq⟩ := win.recent
  refine ⟨win.positive,win.width,⟨a,(stored tr).mpr seen,last,eq⟩,?_⟩
  intro q due
  obtain ⟨r,found,ok⟩ := win.pages q due
  exact ⟨r,(stored tr).mpr found,ok⟩

theorem archive (tr : Trace n cfg par s xs ms v) (arc : Archive chain par.seq.val s.tree) :
    Archive chain par.seq.val v.tree := by
  intro q sample earlier
  obtain ⟨r,seen,last,eq⟩ := arc q sample earlier
  exact ⟨r,(stored tr).mpr seen,last,eq⟩

theorem recorded (tr : Trace n cfg par s xs ms v) (win : Window chain par.seq.val s.tree)
    (arc : Archive chain par.seq.val s.tree) : Same par.seq.val s.tree v.tree := by
  obtain ⟨_,seen,_⟩ := win.recent
  refine ⟨unchanged tr seen,?_⟩
  intro q sample member
  rcases member with earlier|pending
  · obtain ⟨_,found,_⟩ := arc q sample earlier
    exact unchanged tr found
  · obtain ⟨_,found,_⟩ := win.pages q pending
    exact unchanged tr found

theorem frame (tr : Trace n cfg par s xs ms v) (outside : ∀ a, k ≠ accountKey a) :
    lookup k 0 v.tree = lookup k 0 s.tree := by
  induction tr with
  | nil => rfl
  | cons step _ ih =>
    rw [ih]
    obtain ⟨_,p,_,_,_,_,_,res,rfl⟩ := step
    refine res.rows.frame k ?_ (fun _ => ?_) (by simp)
    · simp only [PaySchedule.input,PayInput.load,LedgerPayment.account_index]
      exact outside p.src
    · simp only [PaySchedule.input,PayInput.load,LedgerPayment.account_index]
      exact outside p.dst

theorem same (tr : Trace n cfg par s xs ms v) (sep : PayPath.Separate) :
    Same par.seq.val s.tree v.tree := by
  refine BookWindow.same (frame tr (sep _ par.seq.isLt).1) ?_
  intro q sample
  exact frame tr ((sep _ sample.2.1).2 sample.2.2)

variable {clock : Seal.Timing} {tx : SHAMap.Tree} {b : Seal.Block}

theorem advance (spaces : Spaces) (win : Window chain par.seq.val s.tree)
    (tr : Trace n cfg par s xs ms v) (res : Result par clock v.tree tx v.drops old hist b) :
    Window (record chain par) b.header.seq.val b.state.tree :=
  BookWindow.advance spaces (window tr win) res

theorem preserve (spaces : Spaces) (win : Window chain par.seq.val s.tree)
    (arc : Archive chain par.seq.val s.tree) (tr : Trace n cfg par s xs ms v)
    (res : Result par clock v.tree tx v.drops old hist b) :
    Window (record chain par) b.header.seq.val b.state.tree ∧
    Archive (record chain par) b.header.seq.val b.state.tree ∧
    PayWindow.Reload b.state.tree b.header.seq.val := by
  have next := advance spaces win tr res
  exact ⟨next,BookWindow.archive spaces (window tr win) (archive tr arc) res,
    PayWindow.reload spaces next⟩

theorem construct (width : par.seq.val+1 < 256^4) (canon : Mutation.canonical s.tree)
    (h : Loaded hash s.tree par.seq.val old hist) (tr : Trace n cfg par s xs ms v)
    (clock : Seal.Timing) (tx : SHAMap.Tree) :
    ∃ b, BookClose.finish par clock v.tree tx v.drops old hist = some b ∧
      Result par clock v.tree tx v.drops old hist b :=
  BookClose.total width (Book.final canon tr) (loaded tr h) clock tx v.drops

end XRPL.BookLinks
