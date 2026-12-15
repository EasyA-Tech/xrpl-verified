import Std

/-! Proposal helpers on decoded transaction and ledger fields. Ticket keys
    stand for account and ticket sequence before keylet hashing. -/
namespace XRPL.ProposalHelpers

abbrev Ticket := Nat × Nat

structure Tx where
  kind : Option Nat := none
  flags : Option Nat := none
  inner : List (Option Nat) := []
  account : Nat := 0
  delegate : Option Nat := none
  sequence : Nat := 0
  ticket : Option Nat := none
  lastLedger : Option Nat := none
  pubKey : Option (List Nat) := none
  txnSignature : Option (List Nat) := none
  signers : Option (List Nat) := none
  batchSigners : Option (List Nat) := none
  counterpartySignature : Option (List Nat) := none
  sponsorSignature : Option (List Nat) := none
  signature : Option (List Nat) := none
  masterSignature : Option (List Nat) := none
  /-- Remaining signing fields in canonical code order, including
      complete RawTransactions signing bytes for a Batch. -/
  payload : List (Nat × List Nat) := []
  deriving DecidableEq, Repr

structure Row where
  owner : Nat
  tx : Tx
  expiration : Option Nat
  page : Nat
  sponsor : Option Nat
  deriving DecidableEq, Repr

def proposalOwnerCount (tx : Tx) : Nat := if tx.kind = some 71 then 10 else 5

def hasSignatureField (tx : Tx) : Bool :=
  tx.txnSignature.isSome || tx.signers.isSome || tx.batchSigners.isSome ||
    tx.counterpartySignature.isSome || tx.sponsorSignature.isSome

def hasEmptySigningPubKey (tx : Tx) : Bool := tx.pubKey == some []

def pseudo (kind : Nat) : Bool := kind == 100 || kind == 101 || kind == 102

def ordinary (kind : Nat) : Bool := kind != 95 && kind != 94 && !pseudo kind

def innerOK (kind : Option Nat) : Bool :=
  match kind with
  | none => false
  | some k => ordinary k && k != 71

def isValidProposalTxnType (tx : Tx) : Bool :=
  match tx.kind with
  | none => false
  | some k =>
    ordinary k && ((tx.flags.getD 0 &&& 0x40000000) == 0) && (k != 71 || tx.inner.all innerOK)

def expired (close : Nat) (expiration : Option Nat) : Bool :=
  expiration.any (fun t => decide (t ≤ close))

def isTerminal (close seq : Nat) (expiration : Option Nat) (tx : Tx) : Bool :=
  expired close expiration || tx.lastLedger.any (fun n => decide (n < seq))

def binding (tx : Tx) : Tx :=
  {tx with
    pubKey := some [], txnSignature := none, signers := none, batchSigners := none,
    counterpartySignature := none, sponsorSignature := none, signature := none, masterSignature := none}

def payloadMatches (p x : Tx) : Bool := decide (binding p = binding x)

def proxy (tx : Tx) : Option Ticket :=
  if tx.sequence = 0 then tx.ticket.map (fun t => (tx.account,t)) else none

def canConsumeTicket (lookup : Ticket → Option Row) (tx : Tx) : Bool :=
  match proxy tx with
  | none => false
  | some k =>
    match lookup k with
    | none => true
    | some r => payloadMatches r.tx tx

structure DeleteFacts where
  rightType : Bool
  existsRow : Bool
  removed : Bool
  ownerPresent : Bool
  deriving DecidableEq, Repr

structure DeleteResult where
  code : Int
  row : Option Row
  delta : Int
  deriving DecidableEq, Repr

def deleteProposal (row : Option Row) (f : DeleteFacts) : DeleteResult :=
  match row with
  | none => ⟨144,none,0⟩
  | some r =>
    if !(f.rightType && f.existsRow) then ⟨144,row,0⟩
    else if !(f.removed && f.ownerPresent) then ⟨-195,row,0⟩
    else ⟨0,none,-(proposalOwnerCount r.tx : Int)⟩

variable {tx x p : Tx} {row : Option Row} {r : Row} {f : DeleteFacts}
  {close seq : Nat} {expiration : Option Nat} {lookup : Ticket → Option Row} {k : Ticket}

theorem delete_iff : (deleteProposal row f).code = 0 ↔
    row ≠ none ∧ f.rightType = true ∧ f.existsRow = true ∧ f.removed = true ∧
    f.ownerPresent = true := by
  cases row <;> cases a : f.rightType <;> cases b : f.existsRow <;>
    cases c : f.removed <;> cases d : f.ownerPresent <;> simp [deleteProposal,a,b,c,d]

theorem deleted (h : (deleteProposal (some r) f).code = 0) :
    deleteProposal (some r) f = ⟨0,none,-(proposalOwnerCount r.tx : Int)⟩ := by
  obtain ⟨_,a,b,c,d⟩ := delete_iff.mp h
  simp [deleteProposal,a,b,c,d]

theorem delete_rollback (h : (deleteProposal row f).code ≠ 0) :
    (deleteProposal row f).row = row ∧ (deleteProposal row f).delta = 0 := by
  cases row with
  | none => exact ⟨rfl,rfl⟩
  | some r =>
    simp only [deleteProposal] at h ⊢
    split <;> simp_all
    split <;> simp_all

theorem delete_invalid : (deleteProposal row f).code = 144 ↔
    row = none ∨ f.rightType = false ∨ f.existsRow = false := by
  cases row <;> cases a : f.rightType <;> cases b : f.existsRow <;>
    cases c : f.removed <;> cases d : f.ownerPresent <;> simp [deleteProposal,a,b,c,d]

theorem delete_bad_ledger : (deleteProposal row f).code = -195 ↔
    row ≠ none ∧ f.rightType = true ∧ f.existsRow = true ∧
    (f.removed = false ∨ f.ownerPresent = false) := by
  cases row <;> cases a : f.rightType <;> cases b : f.existsRow <;>
    cases c : f.removed <;> cases d : f.ownerPresent <;> simp [deleteProposal,a,b,c,d]

theorem ownerCount (tx : Tx) :
    proposalOwnerCount tx = 5 ∨ proposalOwnerCount tx = 10 := by
  unfold proposalOwnerCount; split <;> simp

theorem empty_iff : hasEmptySigningPubKey tx = true ↔ tx.pubKey = some [] := by
  simp [hasEmptySigningPubKey]

theorem unsigned_iff : hasSignatureField tx = false ↔ tx.txnSignature = none ∧
    tx.signers = none ∧ tx.batchSigners = none ∧ tx.counterpartySignature = none ∧
    tx.sponsorSignature = none := by
  simp [hasSignatureField,and_assoc]

theorem expired_iff : expired close expiration = true ↔ ∃ t, expiration = some t ∧ t ≤ close := by
  cases expiration <;> simp [expired]

theorem terminal_iff : isTerminal close seq expiration tx = true ↔
    (∃ t, expiration = some t ∧ t ≤ close) ∨ (∃ n, tx.lastLedger = some n ∧ n < seq) := by
  cases h : tx.lastLedger <;> simp [isTerminal,h,expired_iff]

theorem live_iff : isTerminal close seq expiration tx = false ↔
    (∀ t, expiration = some t → close < t) ∧ (∀ n, tx.lastLedger = some n → seq ≤ n) := by
  rw [← Bool.not_eq_true,terminal_iff]
  simp

theorem stays_terminal {later higher : Nat} (ht : close ≤ later) (hs : seq ≤ higher)
    (h : isTerminal close seq expiration tx = true) :
    isTerminal later higher expiration tx = true := by
  apply terminal_iff.mpr
  rcases terminal_iff.mp h with ⟨t,e,b⟩|⟨n,e,b⟩
  · exact .inl ⟨t,e,Nat.le_trans b ht⟩
  exact .inr ⟨n,e,Nat.lt_of_lt_of_le b hs⟩

def Allowed (n : Nat) := n ≠ 95 ∧ n ≠ 94 ∧ n ≠ 100 ∧ n ≠ 101 ∧ n ≠ 102

theorem ordinary_iff {n : Nat} : ordinary n = true ↔ Allowed n := by
  simp [ordinary,pseudo,Allowed,and_assoc]

theorem inner_iff {kind : Option Nat} :
    innerOK kind = true ↔ ∃ n, kind = some n ∧ Allowed n ∧ n ≠ 71 := by
  cases kind <;> simp [innerOK,ordinary_iff]

theorem valid_iff : isValidProposalTxnType tx = true ↔
    ∃ n, tx.kind = some n ∧ Allowed n ∧ (tx.flags.getD 0 &&& 0x40000000) = 0 ∧
    (n = 71 → ∀ i ∈ tx.inner, ∃ m, i = some m ∧ Allowed m ∧ m ≠ 71) := by
  cases h : tx.kind with
  | none => simp [isValidProposalTxnType,h]
  | some n =>
    by_cases b : n = 71 <;>
      simp [isValidProposalTxnType,h,ordinary_iff,List.all_eq_true,inner_iff,and_assoc,b]

theorem proxy_iff : proxy tx = some k ↔
    tx.sequence = 0 ∧ tx.ticket = some k.2 ∧ tx.account = k.1 := by
  cases k
  by_cases h : tx.sequence = 0 <;> cases ht : tx.ticket <;> simp [proxy,h,ht,and_comm]

theorem consume_iff : canConsumeTicket lookup tx = true ↔
    ∃ key, proxy tx = some key ∧ ∀ found, lookup key = some found → payloadMatches found.tx tx = true := by
  cases h : proxy tx with
  | none => simp [canConsumeTicket,h]
  | some key => cases ht : lookup key <;> simp [canConsumeTicket,h,ht]

theorem reserved (paid : proxy tx = some k) (found : lookup k = some r) :
    canConsumeTicket lookup tx = payloadMatches r.tx tx := by
  simp [canConsumeTicket,paid,found]

theorem released (paid : proxy tx = some k) (absent : lookup k = none) :
    canConsumeTicket lookup tx = true := by
  simp [canConsumeTicket,paid,absent]

theorem payload_iff : payloadMatches p x = true ↔
    p.kind = x.kind ∧ p.flags = x.flags ∧ p.inner = x.inner ∧ p.account = x.account ∧
    p.delegate = x.delegate ∧ p.sequence = x.sequence ∧ p.ticket = x.ticket ∧
    p.lastLedger = x.lastLedger ∧ p.payload = x.payload := by
  simp [payloadMatches,binding]

end XRPL.ProposalHelpers
