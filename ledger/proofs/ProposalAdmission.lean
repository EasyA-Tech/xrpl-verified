import ProposalAuthority
import GateDispatch
import LocalChecks

/-! Compose typed proposal submission with the common dispatcher and local checks.
    The caller supplies the proposed type's specific checks and decoded nodes. -/
namespace XRPL.ProposalAdmission
open ProposalCreate ProposalHelpers
open GateDispatch (Request Calls)
open Activation (Rules enabled)
open AmendmentTable (featureCosign)
open CommonFlight (Validity)

structure Inner where
  request : Request
  calls : Calls
  observations : LocalChecks.Data
  fields : List Nested.Node

def proposed (x : Packet) (p : Inner) : Request :=
  let tx := p.request.tx
  let sig := {tx.sig with
    key := x.tx.pubKey, signature := x.tx.txnSignature,
    signers := if x.tx.signers.isSome then some (tx.sig.signers.getD []) else none}
  {p.request with
    dry := true, proposal := true, parent := false, sequence := x.tx.sequence,
    tx := {tx with
      kind := x.tx.kind.getD 0, flags := x.tx.flags.getD 0,
      src := x.tx.account, delegate := x.tx.delegate, ticket := x.tx.ticket.isSome,
      sponsorSig := if x.tx.sponsorSignature.isSome then some (tx.sponsorSig.getD {}) else none,
      sig := sig}}

def innerCode (r : Rules) (x : Packet) (p : Inner) :=
  GateDispatch.check r (proposed x p) p.calls

def locally (x : Packet) (p : Inner) :=
  LocalChecks.localChecks p.observations (x.tx.kind.getD 0) p.fields

def inspect (r : Rules) (x : Packet) : Option Inner → Int
  | none => flight x none false
  | some p => flight x (some (innerCode r x p)) (locally x p)

def request (x : Packet) (q : Request) : Request :=
  {q with tx := {q.tx with kind := 95, src := x.account, ticket := x.ticket.isSome}}

def calls (v : Validity) (specific : Int) : Calls :=
  {extra := true, mask := 0x3fffffff, delegable := false, granular := false,
   validity := v, specific := specific, post := 0, threw := false}

def run (r : Rules) (x : Packet) (q : Request) (v : Validity) (p : Option Inner) : Int :=
  GateDispatch.check r (request x q) (calls v (inspect r x p))

def Outer (r : Rules) (x : Packet) (q : Request) (v : Validity) : Prop :=
  let ctx := GateDispatch.context r (request x q) (calls v 0)
  (q.proposal = true → q.dry = true) ∧
    CommonFlight.preflight1 ctx (request x q).tx = 0 ∧
    CommonFlight.preflightUniversal ctx (request x q).tx = 0 ∧
    CommonFlight.preflight2 ctx (request x q).tx = 0

variable {x : Packet} {p : Inner} {r : Rules} {q : Request} {v : Validity} {i : Option Inner}

theorem registration : Activation.gate 95 = some featureCosign.id ∧
    Activation.gate 94 = some featureCosign.id ∧
    featureCosign.supported = false ∧ featureCosign.vote = .no := by decide

theorem typed (r : Rules) :
    Activation.typeGate r 95 = some (enabled r featureCosign.id) ∧
    Activation.typeGate r 94 = some (enabled r featureCosign.id) := by
  have nz : featureCosign.id ≠ 0 := by decide
  simp [Activation.typeGate,registration.1,registration.2.1,nz]

theorem run_iff : run r x q v i = 0 ↔
    gate (enabled r featureCosign.id) = 0 ∧ Outer r x q v ∧ inspect r x i = 0 := by
  rw [run,GateDispatch.check_iff]
  have ordinary : Activation.change 95 = false := by decide
  simp [request,calls,GateDispatch.generic,CommonFlight.invoke_iff,ordinary,(typed r).1,
    gate_iff,Outer,GateDispatch.context,and_assoc,and_comm,and_left_comm]

theorem disabled (normal : q.proposal = true → q.dry = true)
    (off : enabled r featureCosign.id = false) : run r x q v i = -273 := by
  have clean : (q.proposal && !q.dry) = false := by simpa using normal
  have ordinary : Activation.change 95 = false := by decide
  simp only [run,GateDispatch.check,request,calls,clean,Bool.false_eq_true,if_false,
    Activation.dispatch,(typed r).1,off,ordinary,Bool.not_false,if_true]

theorem inspect_iff : inspect r x i = 0 ↔
    0 < x.expiration ∧ shape x = 0 ∧
    ∃ proposedTx, i = some proposedTx ∧ innerCode r x proposedTx = 0 ∧
      LocalChecks.Valid proposedTx.observations (x.tx.kind.getD 0) proposedTx.fields := by
  cases i <;> simp [inspect,flight_iff,shape_iff,locally,LocalChecks.local_iff,
    and_assoc,and_left_comm,and_comm]

theorem dry_pass (unsigned : hasSignatureField x.tx = false) :
    CommonFlight.preflight2 (GateDispatch.context r (proposed x p) p.calls)
        (proposed x p).tx = 0 := by
  obtain ⟨sig,signers,_⟩ := unsigned_iff.mp unsigned
  simp [CommonFlight.preflight2,CommonFlight.simulation,GateDispatch.context,proposed,sig,signers]

theorem caught (pos : 0 < x.expiration) : inspect r x none = -299 :=
  (inner_failed (localOK := false) pos).1

theorem inner_threw (pos : 0 < x.expiration) (threw : p.calls.threw = true) :
    inspect r x (some p) = -193 := by
  have err : innerCode r x p = -193 := by
    simp [innerCode,GateDispatch.check,proposed,threw]
  rw [inspect,err]
  exact inner_error pos (by decide)

def InnerPass (r : Rules) (x : Packet) (p : Inner) : Prop :=
  let req := proposed x p
  let c := GateDispatch.context r req p.calls
  p.calls.threw = false ∧ Activation.typeGate r (x.tx.kind.getD 0) = some true ∧
  p.calls.extra = true ∧ CommonFlight.preflight1 c req.tx = 0 ∧
  CommonFlight.preflightUniversal c req.tx = 0 ∧ p.calls.specific = 0 ∧ p.calls.post = 0

theorem ordinary (valid : shape x = 0) : Activation.change (x.tx.kind.getD 0) = false := by
  obtain ⟨k,eq,⟨_,_,a,b,c⟩,_⟩ := ProposalHelpers.valid_iff.mp (shape_iff.mp valid).1
  simp [Activation.change,eq,a,b,c]

theorem inner_iff (valid : shape x = 0) : innerCode r x p = 0 ↔ InnerPass r x p := by
  have h : Activation.change (proposed x p).tx.kind = false := ordinary valid
  have sim := dry_pass (r := r) (p := p) (shape_iff.mp valid).2.1
  have prop : (proposed x p).dry = true := rfl
  have kind : (proposed x p).tx.kind = x.tx.kind.getD 0 := rfl
  have extra : (GateDispatch.context r (proposed x p) p.calls).extraFeatures = p.calls.extra := rfl
  have gateOn : (GateDispatch.context r (proposed x p) p.calls).txFeature = true := rfl
  rw [innerCode,GateDispatch.check_iff]
  simp only [prop,implies_true,true_and,h,Bool.false_eq_true,false_and,false_or,GateDispatch.generic,
    CommonFlight.invoke_iff,sim,extra,gateOn,InnerPass,← kind]
  simp only [and_assoc,and_left_comm,and_comm,and_self]
  exact ⟨And.right,fun g => ⟨g.1,g⟩⟩

theorem inspect_some : inspect r x (some p) = 0 ↔
    0 < x.expiration ∧ shape x = 0 ∧ InnerPass r x p ∧
      LocalChecks.Valid p.observations (x.tx.kind.getD 0) p.fields := by
  rw [inspect_iff]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  simp [inner_iff h]

theorem registered_inner (ok : inspect r x (some p) = 0) :
    ∃ k, x.tx.kind = some k ∧ k ∈ Catalog.transactions ∧ ProposalHelpers.Allowed k ∧
      Activation.typeGate r k = some true := by
  obtain ⟨_,valid,pass,_⟩ := inspect_some.mp ok
  obtain ⟨k,eq,allowed,_⟩ := ProposalHelpers.valid_iff.mp (shape_iff.mp valid).1
  have accepted := GateDispatch.registered ((inner_iff valid).mpr pass)
  simp only [proposed,eq,Option.getD_some] at accepted
  exact ⟨k,eq,accepted.1,allowed,accepted.2⟩

/-- Compose preflight and the specific preclaim call, assuming all intervening
    checks returned success and use these same observations. -/
def admission (r : Rules) (x : Packet) (q : Request) (v : Validity) (i : Option Inner)
    (l : ProposalAuthority.Ledger) : Int :=
  if run r x q v i ≠ 0 then run r x q v i else claim x (ProposalAuthority.view x l)

variable {l : ProposalAuthority.Ledger}

theorem admission_iff : admission r x q v i l = 0 ↔
    Activation.Active r featureCosign.id ∧ Outer r x q v ∧ 0 < x.expiration ∧ shape x = 0 ∧
    (∃ c, i = some c ∧ InnerPass r x c ∧
      LocalChecks.Valid c.observations (x.tx.kind.getD 0) c.fields) ∧
    l.close < x.expiration ∧ (∀ b, x.tx.lastLedger = some b → l.seq < b) ∧
    l.accounts x.tx.account = some false ∧ ProposalAuthority.Eligible x l ∧
    l.tickets (key x) = true ∧ l.proposals (key x) = none := by
  have stages : admission r x q v i l = 0 ↔
      run r x q v i = 0 ∧ claim x (ProposalAuthority.view x l) = 0 := by
    simp [admission,branch]
  rw [stages,run_iff,gate_iff,Activation.enabled_iff,ProposalAuthority.claim_iff]
  cases i with
  | none => simp [inspect,flight_iff]
  | some p => simp [inspect_some,and_assoc]


end XRPL.ProposalAdmission
