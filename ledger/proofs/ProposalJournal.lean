import ProposalApply
import ProposalCancel
import ProposalSpend
import InvariantProposal

/-! Project typed changes onto the release's ValidTransactionProposal
    invariant. Other edited objects can be filtered out when they are
    neither proposal changes nor deleted tickets. -/
namespace XRPL.ProposalJournal

open ProposalHelpers InvariantProposal
open InvariantSponsor (Coordinates)
abbrev Edit := InvariantSponsor.Row

def coords (key : Ticket) : Coordinates :=
  ⟨BitVec.ofNat 160 key.1,BitVec.ofNat 32 key.2⟩

def key (tx : Tx) : Ticket := (tx.account,tx.ticket.getD 0)

def address (env : Env) (k : Ticket) := env.hash (proposalInput (coords k))

def issue (env : Env) (r : Row) : Edit :=
  (address env (key r.tx),
    ⟨⟨none,.other,false⟩,{newOther := 145,sponsor := r.sponsor.isSome}⟩,
    {newObject := {proposedType := r.tx.kind.getD 0},signatures := {}})

def remove (env : Env) (r : Row) : Edit :=
  (address env (key r.tx),
    ⟨⟨some .other,.other,true⟩,{oldOther := 145,newOther := 145}⟩,
    {oldObject := {proposedType := r.tx.kind.getD 0},oldSponsor := r.sponsor.isSome,
      oldTicket := coords (key r.tx)})

def spent (env : Env) (k : Ticket) : Edit :=
  (env.hash (ticketInput (coords k)),
    ⟨⟨some .other,.other,true⟩,{oldOther := 84,newOther := 84}⟩,
    {finalTicket := coords k})

variable {env : Env} {r : Row} {rules : Activation.Rules} {kind : Nat} {rc : Int}
  {k : Ticket} {rs : List Edit}

theorem coords_exact (account : k.1 < 2^160) (number : k.2 < 2^32) :
    (coords k).account.toNat = k.1 ∧ (coords k).number.toNat = k.2 := by
  simp [coords,Nat.mod_eq_of_lt account,Nat.mod_eq_of_lt number]

theorem key_exact {tx : Tx} (h : proxy tx = some k) : key tx = k := by
  obtain ⟨_,t,a⟩ := proxy_iff.mp h
  simp [key,t,a]

theorem address_exact {j : Ticket} (account : k.1 < 2^160) (number : k.2 < 2^32)
    (account' : j.1 < 2^160) (number' : j.2 < 2^32)
    (eq : proposalInput (coords k) = proposalInput (coords j)) : k = j := by
  have same := proposal_injective eq
  obtain ⟨a,n⟩ := coords_exact account number
  obtain ⟨b,m⟩ := coords_exact account' number'
  rw [same,b] at a
  rw [same,m] at n
  exact Prod.ext a.symm n.symm

theorem reserve_cost (r : Row) :
    InvariantSponsor.cost 145 {proposedType := r.tx.kind.getD 0} =
      BitVec.ofNat 32 (proposalOwnerCount r.tx) := by
  cases e : r.tx.kind with
  | none => simp [InvariantSponsor.cost,proposalOwnerCount,e]
  | some n =>
    by_cases fixed : n = 71 <;> simp [InvariantSponsor.cost,proposalOwnerCount,e,fixed]

theorem empty (failure : rc ≠ 0) :
    InvariantProposal.check rules kind rc env [] = true := by
  apply (check_iff (by decide)).mpr
  intro _
  simp [Good,Effects,count,failure]

theorem cancelled (env : Env) (rules : Activation.Rules) (r : Row) :
    InvariantProposal.check rules 94 0 env [remove env r] = true := by
  apply (check_iff (show [remove env r].length < 2^32 by simp)).mpr
  intro _
  have del : erased (remove env r) = true := rfl
  have t : ticketDeleted (remove env r) = false := rfl
  have a : created (remove env r) = false := rfl
  have m : modified (remove env r) = false := rfl
  have l : live (remove env r) = false := rfl
  simp [Good,Effects,count,Paired,a,m,l,t,del]

theorem created_row (env : Env) (rules : Activation.Rules) (r : Row)
    (unsigned : hasSignatureField r.tx = false) :
    r.tx.signers = none ∧ r.tx.counterpartySignature = none ∧ r.tx.sponsorSignature = none ∧
      r.tx.batchSigners = none ∧ InvariantProposal.check rules 95 0 env [issue env r] = true := by
  obtain ⟨_,direct,batch,counterparty,sponsor⟩ := unsigned_iff.mp unsigned
  refine ⟨direct,counterparty,sponsor,batch,?_⟩
  apply (check_iff (show [issue env r].length < 2^32 by simp)).mpr
  intro _
  have del : erased (issue env r) = false := rfl
  have t : ticketDeleted (issue env r) = false := rfl
  have a : created (issue env r) = true := rfl
  have m : modified (issue env r) = false := rfl
  have l : live (issue env r) = true := rfl
  have arrays : ProposalArrays.Good (issue env r).2.2.signatures :=
    ProposalArrays.arrays_iff.mp rfl
  simp [Good,Effects,count,a,m,l,t,del,arrays]

theorem paired (other : kind ≠ 95) (notCancel : kind ≠ 94)
    (absent : env.existsProposal (address env (key r.tx)) = false) (rules : Activation.Rules)
    (rc : Int) :
    InvariantProposal.check rules kind rc env [spent env (key r.tx),remove env r] = true := by
  apply (check_iff (show [spent env (key r.tx),remove env r].length < 2^32 by simp)).mpr
  intro _
  have del : erased (remove env r) = true := rfl
  have t : ticketDeleted (remove env r) = false := rfl
  have a : created (remove env r) = false := rfl
  have m : modified (remove env r) = false := rfl
  have l : live (remove env r) = false := rfl
  have del' : erased (spent env (key r.tx)) = false := rfl
  have t' : ticketDeleted (spent env (key r.tx)) = true := rfl
  have a' : created (spent env (key r.tx)) = false := rfl
  have m' : modified (spent env (key r.tx)) = false := rfl
  have l' : live (spent env (key r.tx)) = false := rfl
  have eq : (spent env (key r.tx)).1 = ticketKey env.hash (remove env r) := rfl
  have gone : env.existsProposal (proposalKey env.hash (spent env (key r.tx))) = false := absent
  simp [Good,Effects,count,Paired,a,m,l,t,del,a',m',l',t',del',eq,gone,other,notCancel]


def relevant (v : Edit) := proposal v || ticketDeleted v

theorem irrelevant {v : Edit} (no : relevant v = false) (h : SHAMap.Hash) (s : Cursor) :
    visit h s v = s := by
  obtain ⟨p,t⟩ := Bool.or_eq_false_iff.mp no
  simp [visit,bump,keep,created,modified,erased,bad,live,p,t]

theorem frame_scan (h : SHAMap.Hash) (s : Cursor) (rs : List Edit) :
    rs.foldl (visit h) s = (rs.filter relevant).foldl (visit h) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons v rs ih =>
    cases hv : relevant v
    · simp [hv,irrelevant hv,ih]
    simp [hv,ih]

theorem frame (rules : Activation.Rules) (kind : Nat) (rc : Int) (env : Env)
    (rs : List Edit) : InvariantProposal.check rules kind rc env rs =
      InvariantProposal.check rules kind rc env (rs.filter relevant) := by
  have h : scan env.hash rs = scan env.hash (rs.filter relevant) := frame_scan _ _ _
  unfold InvariantProposal.check
  rw [h]

def canceledRows (env : Env) (r : Row) (res : DeleteResult) :=
  if res.row.isNone then [remove env r] else []

def createdRows (env : Env) (res : DeleteResult) :=
  match res.row with
  | none => []
  | some r => [issue env r]

theorem cancel_check {id account close seq : Nat} {facts : DeleteFacts}
    (edits : rs.filter relevant = canceledRows env r
      (ProposalCancel.execute id account close seq (some r) facts)) :
    InvariantProposal.check rules 94
      (ProposalCancel.execute id account close seq (some r) facts).code env rs = true := by
  rw [frame,edits]
  by_cases ok : (ProposalCancel.execute id account close seq (some r) facts).code = 0
  · rw [ProposalCancel.effect ok]
    exact cancelled env rules r
  rw [canceledRows,(ProposalCancel.rollback ok).1]
  exact empty ok

theorem create_check {x : ProposalCreate.Packet} {inner : Option Int} {localOK : Bool}
    {view : ProposalCreate.View} {facts : ProposalApply.Facts}
    (edits : rs.filter relevant = createdRows env (ProposalApply.execute x inner localOK view facts)) :
    InvariantProposal.check rules 95
      (ProposalApply.execute x inner localOK view facts).code env rs = true := by
  rw [frame,edits]
  by_cases ok : (ProposalApply.execute x inner localOK view facts).code = 0
  · obtain ⟨page,_,result⟩ := ProposalApply.effect ok
    obtain ⟨hf,_,_⟩ := ProposalApply.execute_iff.mp ok
    have unsigned := (ProposalCreate.flight_iff.mp hf).2.2.2.2.1
    rw [result]
    exact (created_row env rules (ProposalApply.newRow x facts page) unsigned).2.2.2.2
  rw [createdRows,(ProposalApply.rollback ok).1]
  exact empty ok

theorem spend_check {s : TicketBook.State} {tx : Tx} {n number : Nat}
    {decode : List ProposalPayload.Part → List (Option Nat)} {reader : ProposalPayload.Reader}
    {lookup : Ticket → Option Row} {id : SHAMap.Digest} {fee : Int} {pages : TicketBook.Pages}
    (paid : proxy tx = some (tx.account,number))
    (found : lookup (tx.account,number) = some r)
    (link : TicketBook.reserved s number = some (ProposalSpend.projected r))
    (ok : ProposalPayload.WellFormed decode reader r.tx)
    (good : ProposalPayload.WellFormed decode reader tx)
    (coherent : TicketBook.Coherent s) (pass : ProposalSpend.check s lookup tx true = .success)
    (fit : Authorization.Fits (TicketBook.project s) (.ticket number) n)
    (readback : env.existsProposal (address env (tx.account,number)) =
      (TicketBook.reserved (TicketBook.post s true (ProposalSpend.request tx id fee) n pages fee)
        number).isSome)
    (valid : isValidProposalTxnType r.tx = true) (typed : tx.kind = some kind)
    (edits : (rs.filter relevant).Perm [spent env (tx.account,number),remove env r])
    (rules : Activation.Rules) (rc : Int) :
    InvariantProposal.check rules kind rc env rs = true := by
  have equal := ((ProposalSpend.check_reserved paid found).mp pass).2.2
  have sameKind := congrArg Tx.kind equal
  change r.tx.kind = tx.kind at sameKind
  have sameKey := congrArg key equal
  change key r.tx = key tx at sameKey
  rw [key_exact paid] at sameKey
  obtain ⟨j,stored,allowed,_⟩ := valid_iff.mp valid
  have ty : kind = j := Option.some.inj ((sameKind.trans typed).symm.trans stored)
  have away := (ProposalSpend.no_orphan paid found link ok good coherent pass fit id pages fee).2
  rw [away] at readback
  rw [frame,InvariantProposal.perm edits (by rw [edits.length_eq]; simp),←sameKey,ty]
  exact paired allowed.1 allowed.2.1 (by rw [sameKey]; exact readback) rules rc

end XRPL.ProposalJournal
