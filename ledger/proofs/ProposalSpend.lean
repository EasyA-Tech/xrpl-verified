import ProposalPayload
import TicketBook

/-! Link a proposal and a ticketed transaction to the common transaction
    checks, TicketBook reservation bytes, reserve release and ticket removal. -/
namespace XRPL.ProposalSpend

open ProposalHelpers
open ProposalPayload (Part Reader WellFormed blob)

def projected (r : Row) : TicketBook.Proposal :=
  ⟨r.owner,⟨r.page % 2^64,Nat.mod_lt _ (by decide)⟩,r.sponsor,
    decide (r.tx.kind = some 71),blob r.tx⟩

def request (tx : Tx) (id : SHAMap.Digest) (fee : Int) : TicketBook.Tx :=
  ⟨tx.sequence,tx.ticket,blob tx,id,fee⟩

def check (s : TicketBook.State) (lookup : Ticket → Option Row) (tx : Tx) (cosign : Bool) :=
  CommonStages.checkSeqProxy (some (TicketBook.project s).next) tx.sequence tx.ticket
    (TicketBook.find s (tx.ticket.getD 0)).isSome cosign (canConsumeTicket lookup tx)

def deletion (s : TicketBook.State) (d : TicketBook.Removals) (k : Nat) (r : Row) : DeleteFacts :=
  ⟨true,true,d.proposal k (projected r),(TicketBook.rootAt s r.owner).isSome⟩

variable {s : TicketBook.State} {d : TicketBook.Removals} {r : Row} {tx : Tx}
  {decodeInner : List Part → List (Option Nat)} {reader : Reader}
  {lookup : Ticket → Option Row} {id : SHAMap.Digest} {fee : Int} {k : Nat}

theorem projected_page (ok : r.page < 2^64) : (projected r).page.val = r.page :=
  Nat.mod_eq_of_lt ok

theorem projected_count (r : Row) :
    (if (projected r).batch then 10 else 5) = proposalOwnerCount r.tx := by
  simp [projected,proposalOwnerCount]

theorem ticket_key (paid : proxy tx = some (tx.account,k)) :
    tx.sequence = 0 ∧ tx.ticket = some k := by
  obtain ⟨z,t,_⟩ := proxy_iff.mp paid
  exact ⟨z,t⟩

theorem request_ticket (paid : proxy tx = some (tx.account,k)) :
    TicketBook.proxy (request tx id fee) = .ticket k := by
  obtain ⟨z,t⟩ := ticket_key paid
  simp [TicketBook.proxy,Authorization.decode,request,z,t]

theorem match_bytes (ok : WellFormed decodeInner reader r.tx)
    (good : WellFormed decodeInner reader tx)
    (link : TicketBook.reserved s k = some (projected r)) :
    TicketBook.matchesPayload s k (blob tx) = payloadMatches r.tx tx := by
  rw [Bool.eq_iff_iff]
  simp [TicketBook.matchesPayload,link,projected,ProposalPayload.blob_iff ok good]

theorem check_agrees (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = some r)
    (link : TicketBook.reserved s k = some (projected r))
    (ok : WellFormed decodeInner reader r.tx) (good : WellFormed decodeInner reader tx)
    (cosign : Bool) :
    check s lookup tx cosign = TicketBook.check s cosign (request tx id fee) := by
  obtain ⟨_,t⟩ := ticket_key paid
  simp only [check,TicketBook.check,request,t,Option.getD_some,reserved paid found,
    match_bytes ok good link]

theorem unreserved (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = none) (free : TicketBook.reserved s k = none)
    (cosign : Bool) :
    check s lookup tx cosign = TicketBook.check s cosign (request tx id fee) := by
  obtain ⟨_,t⟩ := ticket_key paid
  simp [check,TicketBook.check,TicketBook.matchesPayload,request,t,free,released paid found]

theorem check_reserved (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = some r) :
    check s lookup tx true = .success ↔
      k < (TicketBook.project s).next ∧ (TicketBook.find s k).isSome = true ∧
      binding r.tx = binding tx := by
  obtain ⟨z,t⟩ := ticket_key paid
  simp [check,z,t,CommonStages.ticket_success,reserved paid found,payloadMatches]

theorem check_ledger (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = some r)
    (pass : check s lookup tx true = .success) (height : Nat) :
    CommonStages.checkPriorTxAndLastLedger (some none) none height tx.lastLedger false = .success ↔
      ∀ n, r.tx.lastLedger = some n → height ≤ n := by
  have bind := ((check_reserved paid found).mp pass).2.2
  have same := congrArg Tx.lastLedger bind
  change r.tx.lastLedger = tx.lastLedger at same
  simp [CommonStages.prior_success,same]

theorem mismatch (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = some r)
    (past : k < (TicketBook.project s).next)
    (live : (TicketBook.find s k).isSome = true)
    (ne : binding r.tx ≠ binding tx) :
    check s lookup tx true = .ticketReserved := by
  obtain ⟨z,t⟩ := ticket_key paid
  simpa [check,z,t,reserved paid found,payloadMatches,ne,live] using
    CommonStages.reserved_ticket past

theorem cleanup_agrees (s : TicketBook.State) (d : TicketBook.Removals)
    (k : Nat) (r : Row) :
    (deleteProposal (some r) (deletion s d k r)).code =
      TicketBook.delProposal s d k (some (projected r)) := by
  cases hr : TicketBook.rootAt s r.owner <;> cases h : d.proposal k (projected r) <;>
    simp [deleteProposal,deletion,TicketBook.delProposal,h,hr,show (projected r).owner = r.owner from rfl]

theorem cleanup_iff (link : TicketBook.reserved s k = some (projected r)) :
    TicketBook.consumeCode s true d (.ticket k) = 0 ↔
      (∃ row, TicketBook.find s k = some row ∧ d.ticket row = true) ∧
      s.count.isSome = true ∧ (deleteProposal (some r) (deletion s d k r)).code = 0 := by
  rw [TicketBook.consumption]
  simp [TicketBook.linked,link,delete_iff,deletion,show (projected r).owner = r.owner from rfl]

theorem release (link : TicketBook.reserved s k = some (projected r))
    (account : Nat) (a : AccountCreation.Account) :
    TicketBook.freed s true account a (.ticket k) =
    TicketBook.release (TicketBook.release a account (TicketBook.owner s)
      ((TicketBook.find s k).bind TicketBook.Row.sponsor) 1)
      account r.owner r.sponsor (proposalOwnerCount r.tx) := by
  simp only [TicketBook.freed,TicketBook.linked,if_true,link,projected_count]
  rfl


theorem check_ticket (paid : proxy tx = some (tx.account,k)) (cosign : Bool) :
    check s lookup tx cosign = .success ↔
      k < (TicketBook.project s).next ∧ (TicketBook.find s k).isSome = true ∧
      (cosign = true → ∀ r, lookup (tx.account,k) = some r → binding r.tx = binding tx) := by
  obtain ⟨z,t⟩ := ticket_key paid
  simp [check,z,t,CommonStages.ticket_success,consume_iff,paid,payloadMatches]

theorem check_unreserved (paid : proxy tx = some (tx.account,k))
    (absent : lookup (tx.account,k) = none) (cosign : Bool) :
    check s lookup tx cosign = .success ↔
      k < (TicketBook.project s).next ∧ (TicketBook.find s k).isSome = true := by
  simp [check_ticket paid,absent]

theorem no_orphan {n : Nat}
    (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = some r)
    (link : TicketBook.reserved s k = some (projected r))
    (ok : WellFormed decodeInner reader r.tx) (good : WellFormed decodeInner reader tx)
    (coherent : TicketBook.Coherent s) (pass : check s lookup tx true = .success)
    (fit : Authorization.Fits (TicketBook.project s) (.ticket k) n)
    (id : SHAMap.Digest) (pages : TicketBook.Pages) (fee : Int) :
    TicketBook.find (TicketBook.post s true (request tx id fee) n pages fee) k = none ∧
    TicketBook.reserved (TicketBook.post s true (request tx id fee) n pages fee) k = none := by
  have valid : TicketBook.check s true (request tx id fee) = .success :=
    (check_agrees paid found link ok good true).symm.trans pass
  apply TicketBook.no_orphan coherent valid _ (request_ticket paid)
  rwa [request_ticket paid]

theorem spend {n : Nat}
    (paid : proxy tx = some (tx.account,k))
    (found : lookup (tx.account,k) = some r)
    (link : TicketBook.reserved s k = some (projected r))
    (ok : WellFormed decodeInner reader r.tx) (good : WellFormed decodeInner reader tx)
    (coherent : TicketBook.Coherent s) (pass : check s lookup tx true = .success)
    (successful : TicketBook.consumeCode s true d (.ticket k) = 0)
    (fit : Authorization.Fits (TicketBook.project s) (.ticket k) n)
    (id : SHAMap.Digest) (pages : TicketBook.Pages) (fee : Int) :
    ProposalPayload.bytes r.tx = ProposalPayload.bytes tx ∧
    deleteProposal (some r) (deletion s d k r) = ⟨0,none,-(proposalOwnerCount r.tx : Int)⟩ ∧
    TicketBook.find (TicketBook.post s true (request tx id fee) n pages fee) k = none ∧
    TicketBook.reserved (TicketBook.post s true (request tx id fee) n pages fee) k = none := by
  have rights := ((check_reserved paid found).mp pass).2.2
  have gone := ((cleanup_iff link).mp successful).2.2
  exact ⟨(ProposalPayload.bytes_iff ok.1 good.1 ok.2.1 good.2.1).mpr
    (decide_eq_true rights),deleted gone,no_orphan paid found link ok good coherent pass fit id pages fee⟩

end XRPL.ProposalSpend
