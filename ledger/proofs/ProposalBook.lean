import ProposalApply
import ProposalAdmission
import ProposalCancel
import ProposalSpend

/-! Projected histories with no ticket issuance. Events change one target slot.
    The decision to retain that particular effect comes from its enclosing view. -/
namespace XRPL.ProposalBook

open ProposalHelpers ProposalCreate
open ProposalApply (Facts newRow)

structure State where
  tickets : Ticket → Bool
  rows : Ticket → Option Row

structure Launch where
  tx : Packet
  request : GateDispatch.Request
  validity : CommonFlight.Validity
  inner : Option ProposalAdmission.Inner
  ledger : ProposalAuthority.Ledger
  facts : Facts

structure Cancel where
  slot : Ticket
  who : Nat
  close : Nat
  seq : Nat
  facts : DeleteFacts

inductive Use where
  | ordinary (tx : Tx) (next : Nat)
  | sweep (ticket : Ticket)

def Use.slot : Use → Ticket
  | .ordinary tx _ => (tx.account, tx.ticket.getD 0)
  | .sweep k => k

inductive Action where
  | create (req : Launch)
  | cancel (req : Cancel)
  | consume (why : Use) (ticketOK : Bool) (facts : DeleteFacts)

def Action.slot : Action → Ticket
  | .create req => key req.tx
  | .cancel req => req.slot
  | .consume why _ _ => why.slot

structure Event where
  action : Action
  retain : Bool

def slot (e : Event) := e.action.slot

structure Config where
  rules : Activation.Rules
  id : Ticket → Nat

def on (c : Config) := Activation.enabled c.rules AmendmentTable.featureCosign.id

def reads (s : State) (u : Launch) : ProposalAuthority.Ledger :=
  {u.ledger with tickets := s.tickets, proposals := s.rows}

def admitCode (c : Config) (s : State) (u : Launch) :=
  ProposalAdmission.admission c.rules u.tx u.request u.validity u.inner (reads s u)

def launch (c : Config) (s : State) (u : Launch) : DeleteResult :=
  if admitCode c s u = 0 then ProposalApply.apply u.tx u.facts
  else ⟨admitCode c s u,s.rows (key u.tx),0⟩

def cancel (c : Config) (s : State) (u : Cancel) :=
  ProposalCancel.execute (c.id u.slot) u.who u.close u.seq (s.rows u.slot) u.facts

def allowed (s : State) : Use → Bool
  | .sweep _ => true
  | .ordinary tx next => decide (tx.ticket.getD 0 < next) && canConsumeTicket s.rows tx

def cleanup (s : State) (k : Ticket) (f : DeleteFacts) : DeleteResult :=
  match s.rows k with
  | none => ⟨0,none,0⟩
  | some r => deleteProposal (some r) f

structure Effect where
  row : Option Row
  consumed : Bool
  delta : Int
  deriving DecidableEq, Repr

def select (r : DeleteResult) (used : Bool) : Option Effect :=
  if r.code = 0 then some ⟨r.row,used,r.delta⟩ else none

def attempt (c : Config) (s : State) : Action → Option Effect
  | .create u => if u.request.dry then none else select (launch c s u) false
  | .cancel u => select (cancel c s u) false
  | .consume use pass f =>
    if s.tickets use.slot && allowed s use && pass then select (cleanup s use.slot f) true
    else none

def decision (c : Config) (s : State) (e : Event) : Option Effect :=
  if on c && e.retain then attempt c s e.action else none

def put (s : State) (k : Ticket) (r : Effect) : State :=
  ⟨fun q => if q = k && r.consumed then false else s.tickets q,
   fun q => if q = k then r.row else s.rows q⟩

def step (c : Config) (s : State) (e : Event) : State :=
  match decision c s e with
  | none => s
  | some r => put s (slot e) r

variable {c : Config} {s : State} {e : Event} {u : Launch} {b : Cancel}
    {k : Ticket} {r : Effect} {why : Use} {f : DeleteFacts} {pass : Bool}

theorem disabled (off : on c = false) : step c s e = s := by
  simp [step,decision,off]

theorem discarded (drop : e.retain = false) : step c s e = s := by
  simp [step,decision,drop]

theorem selected {res : DeleteResult} {used : Bool} :
    select res used = some r ↔ res.code = 0 ∧ r = ⟨res.row,used,res.delta⟩ := by
  by_cases h : res.code = 0 <;> simp [select,h,eq_comm]

theorem decision_iff : decision c s e = some r ↔
    on c = true ∧ e.retain = true ∧ attempt c s e.action = some r := by
  cases a : on c <;> cases b : e.retain <;> simp [decision,a,b]

theorem created : attempt c s (.create u) = some r ↔
    u.request.dry = false ∧ admitCode c s u = 0 ∧ u.facts.found = true ∧ u.facts.reserve = 0 ∧
    ∃ page, u.facts.page = some page ∧
      r = ⟨some (newRow u.tx u.facts page),false,proposalOwnerCount u.tx.tx⟩ := by
  cases hd : u.request.dry with
  | true => simp [attempt, hd]
  | false =>
    by_cases h : admitCode c s u = 0
    · cases a : u.facts.found <;> by_cases b : u.facts.reserve = 0 <;>
        cases d : u.facts.page <;>
        simp [attempt,hd,selected,launch,h,ProposalApply.apply,a,b,d,ProposalApply.stop]
    · simp [attempt,hd,selected,launch,h]

theorem action_consume : attempt c s (.consume why pass f) = some r ↔
    s.tickets why.slot = true ∧ allowed s why = true ∧ pass = true ∧
    (cleanup s why.slot f).code = 0 ∧
    r = ⟨(cleanup s why.slot f).row,true,(cleanup s why.slot f).delta⟩ := by
  simp only [attempt, Bool.and_eq_true, and_assoc]
  split
  · next h => simp [h.1,h.2.1,h.2.2,selected]
  · next h =>
      simp only [reduceCtorEq,false_iff]
      exact fun g => h ⟨g.1,g.2.1,g.2.2.1⟩

theorem frame (away : k ≠ slot e) :
    (step c s e).tickets k = s.tickets k ∧ (step c s e).rows k = s.rows k := by
  unfold step
  split <;> simp [put,away]

end XRPL.ProposalBook
