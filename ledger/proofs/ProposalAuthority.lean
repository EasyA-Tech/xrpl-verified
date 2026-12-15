import ProposalCreate
import SignerPolicy

/-! Project account reads, signer extraction and the shared permission checks
    into TransactionProposalCreate authorization. -/
namespace XRPL.ProposalAuthority
open ProposalCreate ProposalHelpers
open CommonStages (Permission Early code invokeCheckPermission)

inductive Read where
  | absent
  | threw
  | found (row : SignerPolicy.Input)

def names : Read → SignerList
  | .absent => .absent
  | .threw => .corrupt
  | .found row =>
    if !row.namesOK then .corrupt
    else match row.entries with
      | none => .corrupt
      | some xs => .entries (xs.map SignerPolicy.Entry.id)

def Listed (who : Nat) (s : Read) : Prop :=
  ∃ row xs, s = .found row ∧ row.namesOK = true ∧ row.entries = some xs ∧
    ∃ e ∈ xs, e.id = who

def Readable (s : Read) : Prop :=
  s = .absent ∨ ∃ row, s = .found row ∧ row.namesOK = true ∧ row.entries ≠ none

structure Ledger where
  close : Nat
  seq : Nat
  /-- None is a missing account. A present account carries its pseudo-account bit. -/
  accounts : Nat → Option Bool
  signers : Nat → Read
  permission : Tx → Permission
  semantic : Tx → Early
  tickets : Ticket → Bool
  proposals : Ticket → Option Row

def grant (x : Packet) (l : Ledger) : Int :=
  code (invokeCheckPermission x.tx.delegate (l.permission x.tx) (l.semantic x.tx))

def view (x : Packet) (l : Ledger) : View :=
  let a := l.accounts x.tx.account
  {close := l.close, seq := l.seq, targetExists := a.isSome, pseudo := a.getD false,
   targetSigners := names (l.signers x.tx.account), grant := grant x l,
   delegateExists := (x.tx.delegate.bind l.accounts).isSome,
   delegateSigners := (x.tx.delegate.map (fun d => names (l.signers d))).getD .absent,
   ticketExists := l.tickets (key x), duplicate := (l.proposals (key x)).isSome}

def Access (p : Permission) (semantic : Early) : Prop :=
  p.row = true ∧ (p.whole = true ∨
    (p.granular = true ∧ p.held = true ∧ p.sandbox = true ∧ semantic = .success))

def Recognized (who account : Nat) (l : Ledger) : Prop :=
  who = account ∨ Listed who (l.signers account)

def Delegation (x : Packet) (l : Ledger) : Prop :=
  ∃ d, x.tx.delegate = some d ∧ Access (l.permission x.tx) (l.semantic x.tx) ∧
    l.accounts d ≠ none ∧ Recognized x.account d l

def Eligible (x : Packet) (l : Ledger) : Prop :=
  Recognized x.account x.tx.account l ∨
    (Readable (l.signers x.tx.account) ∧ Delegation x l)

variable {x : Packet} {l : Ledger} {who account d : Nat} {s : Read}

theorem listed_iff : Member who account (names s) ↔ who = account ∨ Listed who s := by
  cases s with
  | absent | threw => simp [names,Member,Listed]
  | found row =>
    cases h : row.namesOK <;> cases g : row.entries <;>
      simp [Member,Listed,names,h,g]

theorem failed_iff : Corrupt who account (names s) ↔ who ≠ account ∧ ¬Readable s := by
  cases s with
  | absent | threw => simp [names,Corrupt,Readable]
  | found row =>
    cases h : row.namesOK <;> cases g : row.entries <;> simp [Corrupt,Readable,names,h,g]

theorem permission_iff (delegate : x.tx.delegate = some d) : grant x l = 0 ↔
    Access (l.permission x.tx) (l.semantic x.tx) := by
  rw [grant,CommonStages.code_zero,delegate,CommonStages.permission_iff]
  rfl

theorem delegation_iff : Grant x (view x l) ↔ Delegation x l := by
  unfold Grant Delegation
  apply exists_congr
  intro a
  refine and_congr_right fun e => ?_
  change grant x l = 0 ∧ _ ∧ _ ↔ _
  rw [permission_iff e]
  simp [view,e,Option.isSome_iff_ne_none,listed_iff,Recognized]

theorem eligible_iff : authorize x (view x l) = 0 ↔ Eligible x l := by
  rw [authorize_iff,Authorized,delegation_iff]
  change Member _ _ (names _) ∨ (¬Corrupt _ _ (names _) ∧ _) ↔ _
  rw [listed_iff,failed_iff,Eligible,Recognized]
  by_cases same : x.account = x.tx.account <;> simp [same]

theorem claim_iff : claim x (view x l) = 0 ↔
    l.close < x.expiration ∧ (∀ b, x.tx.lastLedger = some b → l.seq < b) ∧
    l.accounts x.tx.account = some false ∧ Eligible x l ∧
    l.tickets (key x) = true ∧ l.proposals (key x) = none := by
  rw [ProposalCreate.claim_iff,past_iff,eligible_iff]
  cases a : l.accounts x.tx.account <;> simp [view,a,and_assoc]


end XRPL.ProposalAuthority
