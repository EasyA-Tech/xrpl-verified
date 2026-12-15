import CredDomainBook
import GateDispatch

/-! Ordinary dispatch with the declared type, the Set-only Credentials
    dependency and the default universal-flags mask. -/
namespace XRPL.CredDomainDispatch
open CredDomain CredDomainBook
open GateDispatch (Request Calls context check)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)

def kind : Action → Nat
  | .set .. => 62
  | .erase .. => 63

def request (q : Request) : Action → Request
  | .set x _ => {q with
    tx := {q.tx with kind := 62,src := x.account,ticket := x.ticket.isSome},
    sequence := x.sequence}
  | .erase _ account => {q with tx := {q.tx with kind := 63,src := account}}

def need (rules : Activation.Rules) : Action → Bool
  | .set .. => extra (Activation.enabled rules AmendmentTable.featureCredentials.id)
  | .erase .. => true

def active (e : Event) :=
  match e.action with
  | .set .. => setGate e.rules
  | .erase .. => deleteGate e.rules

def specific : Action → Int
  | .set x _ => flight CredDomainKeys.digest x
  | .erase id _ => deleteFlight id

def calls (e : Event) (v : Validity) : Calls :=
  ⟨need e.rules e.action,0x3fffffff,true,false,v,specific e.action,0,false⟩

def run (q : Request) (v : Validity) (e : Event) :=
  check e.rules (request q e.action) (calls e v)

def Common (q : Request) (v : Validity) (e : Event) :=
  let tx := (request q e.action).tx
  let ctx := context e.rules (request q e.action) (calls e v)
  (q.proposal = true → q.dry = true) ∧
    preflight1 ctx tx = 0 ∧ preflightUniversal ctx tx = 0 ∧ preflight2 ctx tx = 0

def checked (q : Request) (v : Validity) (e : Event) : Event :=
  {e with retain := e.retain && !q.dry && run q v e == 0}

variable {q : Request} {v : Validity} {e : Event} {s : State}

theorem regular : Activation.change 62 = false ∧ Activation.change 63 = false := by decide

theorem request_kind (q : Request) (a : Action) : (request q a).tx.kind = kind a := by
  cases a <;> rfl

theorem dispatch_kind (a : Action) (r : Activation.Rules) :
    Activation.typeGate r (kind a) = some (deleteGate r) ∧ Activation.change (kind a) = false := by
  cases a with
  | set => exact ⟨(gates r).1,regular.1⟩
  | erase => exact ⟨(gates r).2.1,regular.2⟩

theorem active_iff : active e = true ↔
    deleteGate e.rules = true ∧ (calls e v).extra = true := by
  cases h : e.action <;> simp [active,h,calls,need,deleteGate,setGate]

theorem run_iff : run q v e = 0 ↔ active e = true ∧ Common q v e ∧ specific e.action = 0 := by
  let a := request q e.action
  let c := calls e v
  let b := context e.rules a c
  have txF : (context e.rules a c).txFeature = true := rfl
  have extraF : (context e.rules a c).extraFeatures = c.extra := rfl
  have invalid : c.threw = false := rfl
  have endOK : c.post = 0 := rfl
  have requestProposal : a.proposal = q.proposal := by unfold a; cases e.action <;> rfl
  have requestDry : a.dry = q.dry := by unfold a; cases e.action <;> rfl
  change check e.rules a c = 0 ↔ active e = true ∧
    ((q.proposal = true → q.dry = true) ∧ preflight1 b a.tx = 0 ∧
      preflightUniversal b a.tx = 0 ∧ preflight2 b a.tx = 0) ∧ c.specific = 0
  rw [GateDispatch.check_iff,active_iff (v := v),requestProposal,requestDry,request_kind,
    (dispatch_kind _ _).1,(dispatch_kind _ e.rules).2]
  change _ ↔ (deleteGate e.rules = true ∧ c.extra = true) ∧ _
  rw [GateDispatch.generic,CommonFlight.invoke_iff]
  simp only [txF,extraF,invalid,endOK,Option.some.injEq,Bool.false_eq_true,false_and,
    false_or,true_and,and_true,and_assoc,and_comm,and_left_comm,and_self,and_self_left,b]

theorem retained_features (pass : retained s e = true) :
    active e = true ∧ specific e.action = 0 := by
  obtain ⟨_,gate,ok⟩ := retained_iff.mp pass
  cases h : e.action with
  | set x issuer =>
    have live : setGate e.rules = true := by
      simp only [eligible,h,Bool.and_eq_true] at gate
      exact gate.1
    simp only [result,h] at ok
    exact ⟨by simp [active,h,live],(success ok).1⟩
  | erase id account =>
    simp only [eligible,h] at gate
    simp only [result,h] at ok
    exact ⟨by simp [active,h,gate],deleteFlight_iff.mpr (remove_iff.mp ok).1⟩

theorem checked_iff : retained s (checked q v e) = true ↔
    retained s e = true ∧ q.dry = false ∧ Common q v e := by
  have targetSame : target (checked q v e) = target e := by
    simp [target,checked,observed]
  have eligibleSame : eligible s (checked q v e) = eligible s e := by
    rw [eligible,eligible,targetSame]; rfl
  have resultSame : result s (checked q v e) = result s e := by
    simp only [result,targetSame]; rfl
  rw [retained_iff,eligibleSame,resultSame]
  have ekeep : (checked q v e).retain = true ↔
      e.retain = true ∧ q.dry = false ∧ run q v e = 0 := by simp [checked,and_assoc]
  rw [ekeep,run_iff]
  constructor
  · rintro ⟨⟨keep,dry,_,checkOK,_⟩,possible,ok⟩
    exact ⟨retained_iff.mpr ⟨keep,possible,ok⟩,dry,checkOK⟩
  rintro ⟨kept,dry,checkOK⟩
  obtain ⟨enabled,pass⟩ := retained_features kept
  obtain ⟨keep,possible,ok⟩ := retained_iff.mp kept
  exact ⟨⟨keep,dry,enabled,checkOK,pass⟩,possible,ok⟩

end XRPL.CredDomainDispatch
