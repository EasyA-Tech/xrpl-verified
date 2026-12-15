import DelegateGrant
import CredDispatch
import CredDomainDispatch
import OracleLedger
import DIDLedger

/-! A common preflight and delegation check for nine whole-permission
    transactions, followed by the existing projected transaction outcomes. -/
namespace XRPL.DelegateTypes
open GateDispatch (Request Calls)
open CommonFlight (Validity)
open DelegateGrant (Table allows)
open Activation (Rules)

def kinds := [49,50,51,52,58,59,60,62,63]

theorem declarations : ∀ k ∈ kinds, k ∈ DelegateRegistry.full ∧
    DelegateRegistry.hasGranular k = false ∧ Activation.change k = false ∧ k < 65536 := by
  decide

structure Packet where
  r : Rules
  q : Request
  c : Calls
  selected : q.tx.kind ∈ kinds
  full : c.delegable = true
  simple : c.granular = false

def check (t : Table) (p : Packet) := DelegateGrant.check t p.r p.q p.c

variable {t : Table} {p : Packet} {r : Rules} {q : Request} {v : Validity}
  {d : Nat}

theorem pass_iff : check t p = 0 ↔
    GateDispatch.check p.r p.q p.c = 0 ∧ allows t p.q.tx.src p.q.tx.delegate p.q.tx.kind :=
  DelegateGrant.check_iff (declarations _ p.selected).2.1

theorem delegated (sent : p.q.tx.delegate = some d) (pass : check t p = 0) :
    Activation.Active p.r AmendmentTable.featurePermissionDelegationV1_1.id ∧
    DelegateRegistry.delegable p.r (p.q.tx.kind+1) = true ∧ d ≠ p.q.tx.src ∧
    ∃ row, t p.q.tx.src d = some row ∧ p.q.tx.kind+1 ∈ row.permissions := by
  obtain ⟨full,only,reg,small⟩ := declarations _ p.selected
  obtain ⟨active,other,held⟩ := DelegateGrant.delegated only reg sent pass
  have live := (GateDispatch.registered (pass_iff.mp pass).1).2
  exact ⟨active,(DelegateRegistry.whole_iff small).mpr ⟨full,live⟩,other,held⟩

def credential (r : Rules) (q : Request) (v : Validity) (x : CredActions.Packet) : Packet :=
  ⟨r, CredDispatch.request q x, CredDispatch.calls r v x, by
    change CredDispatch.kind x.action ∈ kinds
    cases x.action <;> simp only [CredDispatch.kind] <;> decide, rfl, rfl⟩

def domain (q : Request) (v : Validity) (e : CredDomainBook.Event) : Packet :=
  ⟨e.rules, CredDomainDispatch.request q e.action, CredDomainDispatch.calls e v, by
    rw [CredDomainDispatch.request_kind]
    cases e.action <;> simp only [CredDomainDispatch.kind] <;> decide, rfl, rfl⟩

def oracle (e : OracleLedger.Event) : Packet :=
  ⟨e.ctx.rules, OracleDispatch.request e.ctx.request e.op, OracleDispatch.calls e.ctx.validity e.op, by
    change OracleDispatch.kind e.op ∈ kinds
    cases e.op <;> simp only [OracleDispatch.kind] <;> decide, rfl, rfl⟩

def didFlight : DID.Action → Int
  | .put x => DID.preflight x
  | .delete => 0

def did (r : Rules) (q : Request) (v : Validity) (s : DID.State) (a : DID.Action) : Packet :=
  ⟨r, {q with tx := {q.tx with kind := DIDLedger.kind a, src := s.owner}},
   ⟨true,0x3fffffff,true,false,v,didFlight a,0,false⟩, by
    change DIDLedger.kind a ∈ kinds
    cases a <;> simp only [DIDLedger.kind] <;> decide, rfl, rfl⟩

def owner : CredDomainBook.Action → Nat
  | .set x _ => x.account
  | .erase _ id => id

variable {x : CredActions.Packet} {old : Option CredActions.Row} {f : CredActions.Facts}
  {w : CredDomainBook.State} {e : CredDomainBook.Event}
  {u : OracleLedger.World} {o : OracleLedger.Event}
  {s : DID.State} {a : DID.Action} {cfg : DID.Config}

theorem credential_iff : check t (credential r q v x) = 0 ↔
    CredDispatch.run r q v x = 0 ∧ allows t x.account q.tx.delegate (CredDispatch.kind x.action) :=
  pass_iff

theorem domain_iff : check t (domain q v e) = 0 ↔
    CredDomainDispatch.run q v e = 0 ∧
      allows t (owner e.action) q.tx.delegate (CredDomainDispatch.kind e.action) := by
  rw [pass_iff]
  change CredDomainDispatch.run q v e = 0 ∧
      allows t (CredDomainDispatch.request q e.action).tx.src
        (CredDomainDispatch.request q e.action).tx.delegate
        (CredDomainDispatch.request q e.action).tx.kind ↔ _
  cases e.action <;> rfl

theorem oracle_iff : check t (oracle o) = 0 ↔
    OracleLedger.run o = 0 ∧
    allows t (OracleDispatch.source o.op) o.ctx.request.tx.delegate (OracleDispatch.kind o.op) :=
  pass_iff

def evaluate (t : Table) (r : Rules) (q : Request) (v : Validity) (x : CredActions.Packet)
    (old : Option CredActions.Row) (f : CredActions.Facts) :=
  let code := check t (credential r q v x)
  if code = 0 then CredActions.execute x old (CredDispatch.facts r f) else CredActions.stop code old

theorem evaluate_iff : (evaluate t r q v x old f).code = 0 ↔
    (CredDispatch.evaluate r q v x old f).code = 0 ∧
      allows t x.account q.tx.delegate (CredDispatch.kind x.action) := by
  have success : (evaluate t r q v x old f).code = 0 ↔ check t (credential r q v x) = 0 ∧
      (CredActions.execute x old (CredDispatch.facts r f)).code = 0 := by
    by_cases ok : check t (credential r q v x) = 0 <;>
      simp [evaluate,ok,CredActions.stop]
  rw [success,credential_iff]
  by_cases ok : CredDispatch.run r q v x = 0 <;>
    simp [CredDispatch.evaluate,ok,CredActions.stop,and_comm]

theorem credential_denied
    (denied : ¬allows t x.account q.tx.delegate (CredDispatch.kind x.action)) :
    evaluate t r q v x old f = CredActions.stop (check t (credential r q v x)) old := by
  have err : check t (credential r q v x) ≠ 0 := fun h => denied (credential_iff.mp h).2
  exact if_neg err

def domainStep (t : Table) (q : Request) (v : Validity) (w : CredDomainBook.State)
    (e : CredDomainBook.Event) : CredDomainBook.State :=
  if check t (domain q v e) = 0 then CredDomainBook.step w (CredDomainDispatch.checked q v e) else w

theorem domain_step : domainStep t q v w e =
    if check t (domain q v e) = 0 ∧ q.dry = false ∧ CredDomainBook.retained w e = true
    then CredDomainBook.step w e else w := by
  by_cases pass : check t (domain q v e) = 0
  · have ok := (domain_iff.mp pass).1
    cases dry : q.dry
    · by_cases saved : CredDomainBook.retained w e = true
      · simp [domainStep,pass,CredDomainDispatch.checked,dry,saved,ok]
      simp [domainStep,pass,CredDomainDispatch.checked,dry,saved,ok,CredDomainBook.step]
    have failed : CredDomainBook.retained w (CredDomainDispatch.checked q v e) ≠ true := by
      simp [CredDomainDispatch.checked_iff,dry]
    simp [domainStep,pass,dry,CredDomainBook.step,failed]
  simp [domainStep,pass]

theorem domain_backed (valid : CredDomainBook.Backed w) :
    CredDomainBook.Backed (domainStep t q v w e) := by
  unfold domainStep
  split
  · exact CredDomainBook.preserved valid _
  exact valid

def oracleStep (t : Table) (u : OracleLedger.World) (o : OracleLedger.Event) :=
  if check t (oracle o) = 0 then OracleLedger.step u o else u

theorem oracle_step : oracleStep t u o =
    if OracleLedger.Kept u o ∧ check t (oracle o) = 0 then OracleLedger.step u o else u := by
  by_cases saved : OracleLedger.Kept u o
  · simp [oracleStep,saved]
  simp [oracleStep,saved,OracleLedger.discarded saved]

theorem oracle_coherent (valid : OracleLedger.Coherent u) :
    OracleLedger.Coherent (oracleStep t u o) := by
  unfold oracleStep
  split
  · exact OracleLedger.coherent valid _
  exact valid

def Common (p : Packet) :=
  let ctx := GateDispatch.context p.r p.q p.c
  let x := p.q.tx
  (p.q.proposal = true → p.q.dry = true) ∧
    CommonFlight.preflight1 ctx x = 0 ∧ CommonFlight.preflightUniversal ctx x = 0 ∧
      CommonFlight.preflight2 ctx x = 0

theorem did_iff : check t (did r q v s a) = 0 ↔
    Activation.Active r AmendmentTable.featureDID.id ∧
    Common (did r q v s a) ∧ didFlight a = 0 ∧ allows t s.owner q.tx.delegate (DIDLedger.kind a) := by
  have reg : Activation.change (DIDLedger.kind a) = false :=
    (declarations _ (did r q v s a).selected).2.2.1
  rw [pass_iff,GateDispatch.check_iff,GateDispatch.generic,CommonFlight.invoke_iff]
  simp only [did,Common,GateDispatch.context,reg,DIDLedger.admission,Bool.false_eq_true,
    false_and,false_or,true_and,and_true,and_assoc,and_comm,and_left_comm]

def didStep (t : Table) (r : Rules) (q : Request) (v : Validity)
    (cfg : DID.Config) (s : DID.State) (a : DID.Action) : DID.State :=
  if check t (did r q v s a) = 0 ∧ q.dry = false then
    DID.retain s (DID.run (DIDLedger.configure r cfg) s a)
  else s

theorem did_preserved {n : Nat} (old : DID.coherent n s) (room : n < DID.maxCount)
    (live : DID.live s) (fix : Activation.Active r AmendmentTable.fixEmptyDID.id) :
    DID.coherent n (didStep t r q v cfg s a) ∧ DID.live (didStep t r q v cfg s a) := by
  unfold didStep
  split
  · exact DID.preserved old room live ((DIDLedger.switches r cfg).1.mpr fix)
  exact ⟨old,live⟩

theorem did_changed (h : didStep t r q v cfg s a ≠ s) :
    (DIDLedger.attempt r cfg s a).code = 0 ∧ q.dry = false ∧
      allows t s.owner q.tx.delegate (DIDLedger.kind a) := by
  unfold didStep at h
  split at h
  · rename_i pass
    obtain ⟨live,_,_,yes⟩ := did_iff.mp pass.1
    exact ⟨(DIDLedger.admitted_iff ..).mpr ⟨live,by
      apply Classical.byContradiction
      intro failure
      exact h (DID.discarded failure)⟩,pass.2,yes⟩
  exact (h rfl).elim

end XRPL.DelegateTypes
