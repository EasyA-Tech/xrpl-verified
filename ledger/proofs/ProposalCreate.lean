import ProposalHelpers

/-! TransactionProposalCreate after decoding and before ledger application. -/
namespace XRPL.ProposalCreate
open ProposalHelpers

structure Packet where
  account : Nat
  ticket : Option Nat
  expiration : Nat
  tx : Tx
  deriving DecidableEq, Repr

def key (x : Packet) : Ticket := (x.tx.account, x.tx.ticket.getD 0)

inductive SignerList where
  | absent
  | corrupt
  | entries (accounts : List Nat)
  deriving DecidableEq, Repr

structure View where
  close : Nat
  seq : Nat
  targetExists : Bool
  pseudo : Bool
  targetSigners : SignerList
  grant : Int
  delegateExists : Bool
  delegateSigners : SignerList
  ticketExists : Bool
  duplicate : Bool
  deriving DecidableEq, Repr

def gate (enabled : Bool) : Int := if enabled then 0 else -273

def shape (x : Packet) : Int :=
  if !(isValidProposalTxnType x.tx) then -277
  else if hasSignatureField x.tx then -272
  else if !(hasEmptySigningPubKey x.tx) then -272
  else if x.tx.ticket.isNone || x.tx.sequence != 0 then -263
  else if x.ticket.isSome && x.tx.account == x.account && x.tx.ticket == x.ticket then -299
  else 0

/-- None records a caught exception during construction or inner validation.
    A nonzero inner TER is propagated ahead of local and proposal checks. -/
def flight (x : Packet) (inner : Option Int) (localOK : Bool) : Int :=
  if x.expiration = 0 then -296
  else match inner with
    | none => -299
    | some code =>
      if code ≠ 0 then code
      else if !localOK then -299
      else shape x

def authorizedFor (proposer account : Nat) (s : SignerList) : Option Bool :=
  if proposer = account then some true
  else match s with
    | .absent => some false
    | .corrupt => none
    | .entries ids => some (ids.contains proposer)

def delegated (x : Packet) (v : View) : Int :=
  match x.tx.delegate with
  | none => 139
  | some d =>
    if v.grant ≠ 0 then 139
    else if !v.delegateExists then -192
    else match authorizedFor x.account d v.delegateSigners with
      | none => -195
      | some false => 139
      | some true => 0

def authorize (x : Packet) (v : View) : Int :=
  match authorizedFor x.account x.tx.account v.targetSigners with
  | none => -195
  | some true => 0
  | some false => delegated x v

def past (x : Packet) (v : View) : Bool :=
  decide (x.expiration ≤ v.close) || x.tx.lastLedger.any (fun bound => decide (bound ≤ v.seq))

def claim (x : Packet) (v : View) : Int :=
  if past x v then 148
  else if !v.targetExists then 138
  else if v.pseudo then 139
  else if authorize x v ≠ 0 then authorize x v
  else if !v.ticketExists then -180
  else if v.duplicate then 149
  else 0

theorem gate_iff {enabled : Bool} : gate enabled = 0 ↔ enabled = true := by
  cases enabled <;> decide

variable {x : Packet} {v : View} {inner : Option Int} {localOK : Bool} {t : Int}

theorem branch (p : Prop) [Decidable p] (a b t : Int) :
    (if p then a else b) = t ↔ (p ∧ a = t) ∨ (¬p ∧ b = t) := by
  by_cases h : p <;> simp [h]

theorem shape_iff : shape x = 0 ↔
    isValidProposalTxnType x.tx = true ∧ hasSignatureField x.tx = false ∧
    hasEmptySigningPubKey x.tx = true ∧ x.tx.ticket ≠ none ∧ x.tx.sequence = 0 ∧
    (x.tx.account = x.account → x.tx.ticket ≠ x.ticket) := by
  cases h : x.ticket <;> cases a : x.tx.ticket <;>
    simp [shape,branch,h,a,and_assoc]

theorem flight_iff : flight x inner localOK = 0 ↔
    0 < x.expiration ∧ inner = some 0 ∧ localOK = true ∧
    isValidProposalTxnType x.tx = true ∧ hasSignatureField x.tx = false ∧
    hasEmptySigningPubKey x.tx = true ∧ x.tx.ticket ≠ none ∧ x.tx.sequence = 0 ∧
    (x.tx.account = x.account → x.tx.ticket ≠ x.ticket) := by
  cases inner <;> simp [flight,branch,shape_iff,Nat.pos_iff_ne_zero]

theorem past_iff : past x v = false ↔ v.close < x.expiration ∧
    ∀ bound, x.tx.lastLedger = some bound → v.seq < bound := by
  cases h : x.tx.lastLedger <;> simp [past,h]

theorem claim_iff : claim x v = 0 ↔ past x v = false ∧ v.targetExists = true ∧
    v.pseudo = false ∧ authorize x v = 0 ∧ v.ticketExists = true ∧ v.duplicate = false := by
  simp [claim,branch]

theorem proxy_key (ok : flight x inner localOK = 0) :
    proxy x.tx = some (key x) ∧ x.tx.ticket = some (key x).2 := by
  obtain ⟨_,_,_,_,_,_,ticket,seq,_⟩ := flight_iff.mp ok
  cases h : x.tx.ticket with
  | none => contradiction
  | some n => simp [proxy,key,seq,h]

theorem ticket_distinct (ok : flight x inner localOK = 0) :
    x.ticket.map (fun n => (x.account,n)) ≠ some (key x) := by
  obtain ⟨_,_,_,_,_,_,_,_,disjoint⟩ := flight_iff.mp ok
  have h := (proxy_key ok).2
  cases g : x.ticket with
  | none => simp
  | some n =>
    intro eq
    obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj eq)
    exact disjoint a.symm (by rw [g,b]; exact h)

theorem live_next (ok : claim x v = 0) :
    isTerminal v.close (v.seq + 1) (some x.expiration) x.tx = false := by
  have h := (claim_iff.mp ok).1
  cases a : x.tx.lastLedger <;> simp [isTerminal,expired,past,a] at h ⊢ <;> omega

theorem equality_edge (live : v.close < x.expiration)
    (edge : x.tx.lastLedger = some v.seq) :
    claim x v = 148 ∧ isTerminal v.close v.seq (some x.expiration) x.tx = false := by
  simp [claim,past,isTerminal,expired,edge,live,Nat.not_le.mpr live]

def Member (who account : Nat) (s : SignerList) : Prop :=
  who = account ∨ ∃ ids, s = .entries ids ∧ who ∈ ids

def Corrupt (who account : Nat) (s : SignerList) : Prop :=
  who ≠ account ∧ s = .corrupt

theorem member_iff {who account : Nat} {s : SignerList} :
    authorizedFor who account s = some true ↔ Member who account s := by
  by_cases self : who = account <;> cases s <;> simp [authorizedFor,Member,self]

theorem corrupt_iff {who account : Nat} {s : SignerList} :
    authorizedFor who account s = none ↔ Corrupt who account s := by
  by_cases self : who = account <;> cases s <;> simp [authorizedFor,Corrupt,self]

theorem denied_iff {who account : Nat} {s : SignerList} :
    authorizedFor who account s = some false ↔
      ¬Member who account s ∧ ¬Corrupt who account s := by
  rw [← member_iff,← corrupt_iff]
  cases authorizedFor who account s with
  | none => simp
  | some v => cases v <;> simp

def Grant (x : Packet) (v : View) : Prop :=
  ∃ d, x.tx.delegate = some d ∧ v.grant = 0 ∧ v.delegateExists = true ∧
    Member x.account d v.delegateSigners

theorem delegated_iff : delegated x v = 0 ↔ Grant x v := by
  cases d : x.tx.delegate with
  | none => simp [delegated,d,Grant]
  | some a =>
    simp [delegated,d,Grant,branch,← member_iff]
    cases authorizedFor x.account a v.delegateSigners with
    | none => simp
    | some z => cases z <;> simp

def Authorized (x : Packet) (v : View) : Prop :=
  Member x.account x.tx.account v.targetSigners ∨
  (¬Corrupt x.account x.tx.account v.targetSigners ∧ Grant x v)

theorem authorize_iff : authorize x v = 0 ↔ Authorized x v := by
  simp only [authorize,Authorized,← member_iff,← corrupt_iff]
  cases authorizedFor x.account x.tx.account v.targetSigners with
  | none => simp
  | some z => cases z <;> simp [delegated_iff]

theorem claim_accept : claim x v = 0 ↔
    v.close < x.expiration ∧ (∀ bound, x.tx.lastLedger = some bound → v.seq < bound) ∧
    v.targetExists = true ∧ v.pseudo = false ∧ Authorized x v ∧
    v.ticketExists = true ∧ v.duplicate = false := by
  simp only [claim_iff,past_iff,authorize_iff,and_assoc]

theorem direct (h : x.account = x.tx.account) : authorize x v = 0 :=
  authorize_iff.mpr (.inl (.inl h))

theorem grant_needed (h : claim x v = 0)
    (notDirect : ¬Member x.account x.tx.account v.targetSigners) : Grant x v :=
  ((claim_accept.mp h).2.2.2.2.1.resolve_left notDirect).2

theorem delegate_denied (h : authorizedFor x.account x.tx.account v.targetSigners = some false)
    (bad : v.grant ≠ 0) : authorize x v = 139 := by
  cases d : x.tx.delegate <;> simp [authorize,h,delegated,d,bad]

theorem target_corrupt (h : Corrupt x.account x.tx.account v.targetSigners) :
    authorize x v = -195 := by
  simp [authorize,corrupt_iff.mpr h]

theorem flight_result : flight x inner localOK = t ↔
    (x.expiration = 0 ∧ -296 = t) ∨ (0 < x.expiration ∧
      ((inner = none ∧ -299 = t) ∨ (∃ n, inner = some n ∧
        ((n ≠ 0 ∧ n = t) ∨ (n = 0 ∧
          ((localOK = false ∧ -299 = t) ∨ (localOK = true ∧ shape x = t))))))) := by
  cases inner <;> simp [flight,branch,Nat.pos_iff_ne_zero,or_comm]

theorem shape_result : shape x = t ↔
    (isValidProposalTxnType x.tx = false ∧ -277 = t) ∨
    (isValidProposalTxnType x.tx = true ∧
      (((hasSignatureField x.tx = true ∨ hasEmptySigningPubKey x.tx = false) ∧ -272 = t) ∨
      (hasSignatureField x.tx = false ∧ hasEmptySigningPubKey x.tx = true ∧
        (((x.tx.ticket = none ∨ x.tx.sequence ≠ 0) ∧ -263 = t) ∨
        (x.tx.ticket ≠ none ∧ x.tx.sequence = 0 ∧
          (((x.tx.account = x.account ∧ x.tx.ticket = x.ticket) ∧ -299 = t) ∨
          ((x.tx.account = x.account → x.tx.ticket ≠ x.ticket) ∧ 0 = t))))))) := by
  cases h : hasSignatureField x.tx <;> cases k : hasEmptySigningPubKey x.tx <;>
    simp [shape,branch,h,k,and_assoc]
  cases a : x.tx.ticket <;> cases b : x.ticket <;> simp [a,b,and_assoc]

theorem bad_expiration (h : x.expiration = 0) : flight x inner localOK = -296 := by
  simp [flight,h]

theorem inner_error (h : 0 < x.expiration) (bad : t ≠ 0) :
    flight x (some t) localOK = t := by
  simp [flight,Nat.ne_of_gt h,bad]

theorem inner_failed (h : 0 < x.expiration) :
    flight x none localOK = -299 ∧ flight x (some 0) false = -299 := by
  simp [flight,Nat.ne_of_gt h]

theorem delegated_result : delegated x v = t ↔
    (x.tx.delegate = none ∧ 139 = t) ∨
    ∃ d, x.tx.delegate = some d ∧
      ((v.grant ≠ 0 ∧ 139 = t) ∨
      (v.grant = 0 ∧ ((v.delegateExists = false ∧ -192 = t) ∨
        (v.delegateExists = true ∧
          ((authorizedFor x.account d v.delegateSigners = none ∧ -195 = t) ∨
           (authorizedFor x.account d v.delegateSigners = some false ∧ 139 = t) ∨
           (authorizedFor x.account d v.delegateSigners = some true ∧ 0 = t)))))) := by
  cases d : x.tx.delegate with
  | none => simp [d,delegated]
  | some a =>
    cases k : authorizedFor x.account a v.delegateSigners with
    | none => simp [d,delegated,branch,k,or_comm]
    | some z => cases z <;> simp [d,delegated,branch,k,or_comm]

theorem authorize_result : authorize x v = t ↔
    (authorizedFor x.account x.tx.account v.targetSigners = none ∧ -195 = t) ∨
    (authorizedFor x.account x.tx.account v.targetSigners = some true ∧ 0 = t) ∨
    (authorizedFor x.account x.tx.account v.targetSigners = some false ∧ delegated x v = t) := by
  cases g : authorizedFor x.account x.tx.account v.targetSigners with
  | none => simp [authorize,g]
  | some z => cases z <;> simp [authorize,g]

theorem claim_result : claim x v = t ↔
    (past x v = true ∧ 148 = t) ∨
    (past x v = false ∧ ((v.targetExists = false ∧ 138 = t) ∨
      (v.targetExists = true ∧ ((v.pseudo = true ∧ 139 = t) ∨
      (v.pseudo = false ∧ ((authorize x v ≠ 0 ∧ authorize x v = t) ∨
      (authorize x v = 0 ∧ ((v.ticketExists = false ∧ -180 = t) ∨
      (v.ticketExists = true ∧ ((v.duplicate = true ∧ 149 = t) ∨
      (v.duplicate = false ∧ 0 = t))))))))))) := by
  simp [claim,branch,or_comm]

theorem refusal (ne : t ≠ 0) : claim x v = t ↔
    (past x v = true ∧ 148 = t) ∨
    (past x v = false ∧ ((v.targetExists = false ∧ 138 = t) ∨
      (v.targetExists = true ∧ ((v.pseudo = true ∧ 139 = t) ∨
      (v.pseudo = false ∧ (authorize x v = t ∨
      (authorize x v = 0 ∧ ((v.ticketExists = false ∧ -180 = t) ∨
      (v.ticketExists = true ∧ v.duplicate = true ∧ 149 = t))))))))) := by
  have hit : (authorize x v ≠ 0 ∧ authorize x v = t) ↔ authorize x v = t :=
    ⟨And.right,fun e => ⟨e.symm ▸ ne,e⟩⟩
  simp only [claim_result,hit,Ne.symm ne,and_false,or_false]

theorem claim_expired_iff : claim x v = 148 ↔
    x.expiration ≤ v.close ∨ ∃ bound, x.tx.lastLedger = some bound ∧ bound ≤ v.seq := by
  cases e : x.tx.lastLedger <;>
    simp [refusal,authorize_result,delegated_result,past,e]

theorem missing_iff : claim x v = 138 ↔ past x v = false ∧ v.targetExists = false := by
  simp [refusal,authorize_result,delegated_result]

theorem forbidden_iff : claim x v = 139 ↔
    past x v = false ∧ v.targetExists = true ∧
    (v.pseudo = true ∨ v.pseudo = false ∧ authorize x v = 139) := by
  simp [refusal]

def Reached (x : Packet) (v : View) : Prop :=
  past x v = false ∧ v.targetExists = true ∧ v.pseudo = false

theorem bad_ledger_iff : claim x v = -195 ↔ Reached x v ∧
    (Corrupt x.account x.tx.account v.targetSigners ∨
     (authorizedFor x.account x.tx.account v.targetSigners = some false ∧
       ∃ d, x.tx.delegate = some d ∧ v.grant = 0 ∧ v.delegateExists = true ∧
         Corrupt x.account d v.delegateSigners)) := by
  simp [refusal,authorize_result,delegated_result,Reached,and_assoc,← corrupt_iff]

theorem internal_iff : claim x v = -192 ↔ Reached x v ∧
    authorizedFor x.account x.tx.account v.targetSigners = some false ∧
    x.tx.delegate ≠ none ∧ v.grant = 0 ∧ v.delegateExists = false := by
  cases d : x.tx.delegate <;> simp [refusal,authorize_result,delegated_result,Reached,d,and_assoc]

theorem no_ticket_iff : claim x v = -180 ↔ Reached x v ∧
    authorize x v = 0 ∧ v.ticketExists = false := by
  simp [refusal,authorize_result,delegated_result,Reached,and_assoc]

theorem duplicate_iff : claim x v = 149 ↔ Reached x v ∧
    authorize x v = 0 ∧ v.ticketExists = true ∧ v.duplicate = true := by
  simp [refusal,authorize_result,delegated_result,Reached,and_assoc]

theorem replay (ok : claim x v = 0) : claim x {v with duplicate := true} = 149 := by
  obtain ⟨live,hit,target,allowed,existsTicket,_⟩ := claim_iff.mp ok
  exact duplicate_iff.mpr ⟨⟨live,hit,target⟩,allowed,existsTicket,rfl⟩


end XRPL.ProposalCreate
