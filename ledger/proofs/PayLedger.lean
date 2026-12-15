import PayClose
import HistoryPayment

/-! Single direct XRP payment with one rule set for fee selection and
    protocol execution. The history builder obtains old rows from the tree. -/
namespace XRPL.PayLedger
open SHAMap (Tree)
open SHAHalf (hash)
open LedgerPayment (Config auth prepare Ready)
open HistoryPayment (Loaded Apart)
open PaySchedule (Closed input)
open PayExecute (route choose)
open StoredPolicy (Fees)
open PaymentPacket (Packet)
open RootCodec (Row)

/-- Reuse the packet and accounts returned by preparation. Both posting
    modes execute the exact same candidate selection. -/
def run (m : PayClose.Mode) (cfg : Config) (par : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (_,p,x,y) ← prepare cfg par t bs
  let a ← route (input cfg.rules (auth cfg) par t p x y)
  let receipts := [choose p a]
  let code := fun _ : Settlement.Receipt => a.code.toNat
  match m with
  | .plain => RootBuilder.build par clock t receipts code
  | .history old hist => SkipClose.build par clock t receipts code old hist

def plain := run .plain

def build (cfg : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (old,hist) ← HistoryPayment.load hash t par.seq.val
  run (.history old hist) cfg par clock t bs

def Certified (cfg : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) (ms : List Record.Mark) (b : Seal.Block) :=
  ∃ old hist f p x y, Loaded hash t par.seq.val old hist ∧ Ready cfg par t bs f p x y ∧
    Closed cfg.rules (auth cfg) f par clock t bs p x y (SkipClose.plan hash par old hist) ms b

variable {cfg : Config} {par : Finality.Header} {clock : Seal.Timing}
    {t : Tree} {bs : List Nat} {old hist : Option SkipEntry.Row}
    {f : Fees} {p : Packet} {x y : Row} {ms : List Record.Mark} {b : Seal.Block}
    {m : PayClose.Mode}

theorem run_control (m : PayClose.Mode) (ready : Ready cfg par t bs f p x y) :
    run m cfg par clock t bs =
      PayClose.close m cfg.rules (auth cfg) f par clock t bs := by
  cases m <;> rw [run,LedgerPayment.prepare_iff.mpr ready,PayClose.close] <;>
    simp only [PayExecute.build,StoredPayment.check_iff.mpr ready.packet] <;> rfl

theorem plain_control (ready : Ready cfg par t bs f p x y) :
    plain cfg par clock t bs =
      PayClose.close .plain cfg.rules (auth cfg) f par clock t bs :=
  run_control .plain ready

theorem control (loaded : Loaded hash t par.seq.val old hist)
    (ready : Ready cfg par t bs f p x y) :
    build cfg par clock t bs =
      PayClose.close (.history old hist) cfg.rules (auth cfg) f par clock t bs := by
  rw [build,HistoryPayment.load_iff.mpr loaded]
  exact run_control (clock := clock) (.history old hist) ready

theorem available (loaded : Loaded hash t par.seq.val old hist)
    (sep : Apart hash (auth cfg).index par.seq.val) (f : Fees) :
    PayClose.Ready (auth cfg) f par t (.history old hist) :=
  ⟨HistoryPayment.present loaded,HistoryPayment.separate (auth cfg) f t sep⟩

theorem prepared_iff (canon : Mutation.canonical t)
    (mode : PayClose.Ready (auth cfg) f par t m) (ready : Ready cfg par t bs f p x y) :
    run m cfg par clock t bs = some (ms,b) ↔
      Closed cfg.rules (auth cfg) f par clock t bs p x y (PayClose.edits par m) ms b := by
  rw [run_control m ready,PayClose.close_iff (LedgerPayment.account_index cfg)
    mode canon ready.digest]
  constructor
  · rintro ⟨q,a,d,ok,cl⟩
    have eq := (StoredPayment.check_iff.mpr ready.packet).symm.trans
      (StoredPayment.check_iff.mpr ok)
    cases Option.some.inj eq
    exact cl
  exact fun cl => ⟨p,x,y,ready.packet,cl⟩

theorem run_iff (canon : Mutation.canonical t)
    (mode : ∀ f, PayClose.Ready (auth cfg) f par t m) :
    run m cfg par clock t bs = some (ms,b) ↔
      ∃ f p x y, Ready cfg par t bs f p x y ∧
      Closed cfg.rules (auth cfg) f par clock t bs p x y (PayClose.edits par m) ms b := by
  constructor
  · intro done
    cases eq : prepare cfg par t bs with
    | none => simp [run,eq] at done
    | some z =>
      obtain ⟨f,p,x,y⟩ := z
      have ready := LedgerPayment.prepare_iff.mp eq
      exact ⟨_,_,_,_,ready,(prepared_iff canon (mode f) ready).mp done⟩
  rintro ⟨f,p,x,y,ready,cl⟩
  exact (prepared_iff canon (mode f) ready).mpr cl

theorem plain_iff (canon : Mutation.canonical t) :
    plain cfg par clock t bs = some (ms,b) ↔
      ∃ f p x y, Ready cfg par t bs f p x y ∧
      Closed cfg.rules (auth cfg) f par clock t bs p x y [] ms b :=
  run_iff (m := .plain) canon (fun _ => trivial)

theorem build_iff (canon : Mutation.canonical t)
    (sep : Apart hash (auth cfg).index par.seq.val) :
    build cfg par clock t bs = some (ms,b) ↔ Certified cfg par clock t bs ms b := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨old,hist⟩,load,done⟩
    have loaded := HistoryPayment.load_iff.mp load
    obtain ⟨f,p,x,y,ok,cl⟩ := (run_iff canon (available loaded sep)).mp done
    exact ⟨old,hist,f,p,x,y,loaded,ok,cl⟩
  rintro ⟨old,hist,f,p,x,y,loaded,ok,cl⟩
  exact ⟨(old,hist),HistoryPayment.load_iff.mpr loaded,
    (prepared_iff canon (available loaded sep f) ok).mpr cl⟩

theorem plain_total (canon : Mutation.canonical t) (ready : Ready cfg par t bs f p x y)
    (clock : Seal.Timing) :
    ∃ ms b, Closed cfg.rules (auth cfg) f par clock t bs p x y [] ms b ∧
      plain cfg par clock t bs = some (ms,b) := by
  rw [plain_control ready]
  exact PayClose.total (m := .plain) (LedgerPayment.account_index cfg) trivial canon
    ready.digest ready.packet cfg.rules clock

theorem total (canon : Mutation.canonical t) (sep : Apart hash (auth cfg).index par.seq.val)
    (loaded : Loaded hash t par.seq.val old hist) (ready : Ready cfg par t bs f p x y)
    (clock : Seal.Timing) :
    ∃ ms b, Closed cfg.rules (auth cfg) f par clock t bs p x y
      (SkipClose.plan hash par old hist) ms b ∧ build cfg par clock t bs = some (ms,b) := by
  rw [control loaded ready]
  exact PayClose.total (LedgerPayment.account_index cfg) (available loaded sep f) canon
    ready.digest ready.packet cfg.rules clock

theorem reject_load (no : HistoryPayment.load hash t par.seq.val = none) :
    build cfg par clock t bs = none := by simp [build,no]

theorem reject_prepare (no : prepare cfg par t bs = none) :
    plain cfg par clock t bs = none ∧ build cfg par clock t bs = none := by
  cases h : HistoryPayment.load hash t par.seq.val <;> simp [plain,run,build,no,h]

theorem plain_rejected (canon : Mutation.canonical t) :
    plain cfg par clock t bs = none ↔ prepare cfg par t bs = none := by
  constructor
  · intro no
    cases eq : prepare cfg par t bs with
    | none => rfl
    | some z =>
      obtain ⟨_,_,_,_⟩ := z
      obtain ⟨_,_,_,done⟩ := plain_total canon (LedgerPayment.prepare_iff.mp eq) clock
      exact (by rw [no] at done; contradiction)
  exact fun no => (reject_prepare no).1

theorem rejected (canon : Mutation.canonical t)
    (sep : Apart hash (auth cfg).index par.seq.val) :
    build cfg par clock t bs = none ↔
    HistoryPayment.load hash t par.seq.val = none ∨ prepare cfg par t bs = none := by
  constructor
  · intro no
    cases hit : HistoryPayment.load hash t par.seq.val with
    | none => exact Or.inl rfl
    | some rows =>
      obtain ⟨_,_⟩ := rows
      cases eq : prepare cfg par t bs with
      | none => exact Or.inr rfl
      | some z =>
        obtain ⟨_,_,_,_⟩ := z
        obtain ⟨_,_,_,done⟩ := total canon sep (HistoryPayment.load_iff.mp hit)
          (LedgerPayment.prepare_iff.mp eq) clock
        rw [no] at done
        contradiction
  rintro (no|no)
  · exact reject_load no
  · exact (reject_prepare no).2

theorem exists_iff (canon : Mutation.canonical t)
    (sep : Apart hash (auth cfg).index par.seq.val) :
    (∃ ms b, build cfg par clock t bs = some (ms,b)) ↔
      ∃ old hist f p x y, Loaded hash t par.seq.val old hist ∧ Ready cfg par t bs f p x y := by
  constructor
  · rintro ⟨ms,b,done⟩
    obtain ⟨_,_,_,_,_,_,loaded,ready,_⟩ := (build_iff canon sep).mp done
    exact ⟨_,_,_,_,_,_,loaded,ready⟩
  rintro ⟨_,_,_,_,_,_,loaded,ready⟩
  obtain ⟨_,_,_,done⟩ := total canon sep loaded ready clock
  exact ⟨_,_,done⟩

/-- The admission and history failure conditions are the same for both
    posting choices. A fee claim is an included result. -/
theorem same_admission (canon : Mutation.canonical t)
    (sep : Apart hash (auth cfg).index par.seq.val) :
    build cfg par clock t bs = none ↔
      HistoryPayment.load hash t par.seq.val = none ∨ plain cfg par clock t bs = none := by
  rw [rejected canon sep,plain_rejected canon]

/-- Compare with the earlier builder that always posts a payment after
    preparation. Both branches here are derived by running the protocol. -/
theorem reduce (loaded : Loaded hash t par.seq.val old hist)
    (ready : Ready cfg par t bs f p x y) :
    build cfg par clock t bs =
      if PayDispatch.blocked (input cfg.rules (auth cfg) par t p x y) then
        SkipClose.build par clock t [.charged p p.fee] (fun _ => 147) old hist
      else HistoryPayment.build cfg par clock t bs := by
  let z := input cfg.rules (auth cfg) par t p x y
  have stage : PayInput.Ready z := PayInput.accepted _ _ ready.packet
  have choice : choose p (PayDispatch.retained z) = PayExecute.receipt z :=
    PayExecute.choose_eq z
  rw [control loaded ready,PayClose.close,StoredPayment.check_iff.mpr ready.packet]
  change (route z).bind _ = _
  rw [PayExecute.route_eq stage,Option.some_bind,choice]
  simp only [HistoryPayment.build,HistoryPayment.load_iff.mpr loaded,LedgerPayment.history,
    LedgerPayment.prepare_iff.mpr ready]
  change SkipClose.build _ _ _ [PayExecute.receipt z] (fun _ => (PayDispatch.code z).toNat)
      _ _ = if PayDispatch.blocked z then _ else _
  unfold PayExecute.receipt PayDispatch.code
  cases PayDispatch.blocked z <;> rfl

theorem unblocked (loaded : Loaded hash t par.seq.val old hist)
    (ready : Ready cfg par t bs f p x y)
    (good : InvariantPseudo.enforce cfg.rules = false ∨ y.sequence ≠ 0) :
    build cfg par clock t bs = HistoryPayment.build cfg par clock t bs := by
  rw [reduce loaded ready,if_neg]
  rw [PayDispatch.failed_iff]
  change ¬(InvariantPseudo.enforce cfg.rules = true ∧ y.sequence = 0)
  rcases good with off|nz <;> simp [*]

/-- Exact disagreement condition at the returned marks-and-block level.
    The new branch has a result code distinct from the paid record's code. -/
theorem differs_iff (canon : Mutation.canonical t)
    (sep : Apart hash (auth cfg).index par.seq.val) :
    build cfg par clock t bs ≠ HistoryPayment.build cfg par clock t bs ↔
    ∃ old hist f p x y, Loaded hash t par.seq.val old hist ∧ Ready cfg par t bs f p x y ∧
      InvariantPseudo.enforce cfg.rules = true ∧ y.sequence = 0 := by
  constructor
  · intro ne
    cases lh : HistoryPayment.load hash t par.seq.val with
    | none => simp [build,HistoryPayment.build,lh] at ne
    | some pair =>
      obtain ⟨old,hist⟩ := pair
      have loaded := HistoryPayment.load_iff.mp lh
      cases prep : prepare cfg par t bs with
      | none => simp [build,HistoryPayment.build,LedgerPayment.history,lh,run,prep] at ne
      | some data =>
        obtain ⟨_,p,x,y⟩ := data
        have ready := LedgerPayment.prepare_iff.mp prep
        have pass : ¬(InvariantPseudo.enforce cfg.rules = false ∨ y.sequence ≠ 0) :=
          fun ok => ne (unblocked loaded ready ok)
        exact ⟨_,_,_,_,_,_,loaded,ready,by simpa using pass⟩
  rintro ⟨_,_,_,p,x,y,loaded,ready,enf,zero⟩ eq
  obtain ⟨marks,block,cl,done⟩ := total canon sep loaded ready clock
  rw [eq] at done
  obtain ⟨_,_,_,_,_,_,_,_,paid⟩ := (HistoryPayment.build_iff canon sep).mp done
  have result := PaySchedule.codes cl
  obtain ⟨_,closed⟩ := cl
  cases marks with
  | nil => have impossible := closed.receipts; contradiction
  | cons z rest =>
    have old := StoredPayment.result paid z List.mem_cons_self
    have new := result z List.mem_cons_self
    have blocked : PayDispatch.blocked (input cfg.rules (auth cfg) par t p x y) = true :=
      (PayDispatch.failed_iff _).mpr ⟨enf,zero⟩
    rw [PayDispatch.code,if_pos blocked,← old] at new
    contradiction

end XRPL.PayLedger
