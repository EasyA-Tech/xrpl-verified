import GateDispatch
import BatchExecution

/-! Scalar decision order of applySteps.cpp. Context and stage outcomes
    stand for the transaction-specific observations at a fixed entry. -/
namespace XRPL.ApplySteps
open GateDispatch CommonStages
open BatchExecution (Event Step)

structure Details where
  seq : Early
  prior : Early
  sponsor : Early
  permission : Early
  sign : Early
  base : Base
  feeTest : Int → Int
  specific : Int
  threw : Bool

def general (src : Nat) (d : Details) :=
  common src (preSig d.seq d.prior d.sponsor d.permission d.sign) d.base d.feeTest

def claim (flight : Int) (src : Nat) (d : Details) : Int :=
  if flight ≠ 0 then flight else
  if d.threw then code .exception else
  let result := general src d
  if result ≠ 0 then result else d.specific

def current (x y : Snapshot) (q : Request) (old now : Calls) (d : Details) :=
  claim (refreshed x y q old now) q.tx.src d

def EarlyOK (d : Details) : Prop :=
  d.seq = .success ∧ d.prior = .success ∧ d.sponsor = .success ∧
  d.permission = .success ∧ d.sign = .success

def Funded (d : Details) :=
  EarlyOK d ∧ ∃ n, d.base = .calculated n ∧ d.feeTest n = 0

inductive Action where
  | stop (ter : Int)
  | invoke (pre : Int) (base : Int)
  deriving DecidableEq, Repr

def next (before now : Nat) (retry : Bool) (pre : Int) (base : Base) : Action :=
  if before ≠ now then .stop (code .exception)
  else if !likely retry pre then .stop pre
  else match base with
       | .calculated n => .invoke pre n
       | _ => .stop (code .internal)

def finish {σ : Type} (state : σ) (call : Int → Int → Option (Step σ)) : Action → Step σ
  | .stop e => ⟨⟨e,false⟩,state⟩
  | .invoke pre n => (call pre n).getD ⟨⟨code .exception,false⟩,state⟩

variable {src before now : Nat} {flight pre n : Int} {d : Details}
  {retry : Bool} {b : Base} {x y : Snapshot} {q : Request} {old fresh : Calls}
  {σ : Type} {state : σ} {call : Int → Int → Option (Step σ)}

theorem common_pass : general src d = 0 ↔ src = 0 ∨ Funded d := by
  rw [general,common_iff,preSig_iff]
  rfl

theorem claim_iff : claim flight src d = 0 ↔ flight = 0 ∧ d.threw = false ∧
    (src = 0 ∨ Funded d) ∧ d.specific = 0 := by
  rw [← common_pass]
  by_cases h : general src d = 0 <;> simp [claim,ite_eq_iff,code,h]

theorem claim_tec (notTec : flight ≤ 0) :
    100 ≤ claim flight src d ↔ flight = 0 ∧ d.threw = false ∧
    ((src ≠ 0 ∧ EarlyOK d ∧ ∃ n, d.base = .calculated n ∧ 100 ≤ d.feeTest n) ∨
      ((src = 0 ∨ Funded d) ∧ 100 ≤ d.specific)) := by
  constructor
  · intro c
    unfold claim at c
    split at c
    · omega
    rename_i ok
    split at c
    · simp [code] at c
    rename_i returned
    refine ⟨by omega,Bool.eq_false_iff.mpr returned,?_⟩
    dsimp only at c
    split at c
    · obtain ⟨nz,a,g,e,f,h,paid⟩ := common_tec c
      exact Or.inl ⟨nz,⟨a,g,e,f,h⟩,paid⟩
    rename_i success
    exact Or.inr ⟨common_pass.mp (by omega),c⟩
  rintro ⟨rfl,returned,case1|case2⟩
  · obtain ⟨nz,early,n,hit,hard⟩ := case1
    have good := (preSig_iff ..).mpr early
    have no : d.feeTest n ≠ 0 := by omega
    simp [claim,general,common,nz,good,hit,no,hard,returned]
  simp [claim,returned,common_pass.mpr case2.1,case2.2]

theorem current_iff (ok : Consistent x y) (steady : same x y = true → old = fresh) :
    current x y q old fresh d = 0 ↔
    check y.rules q fresh = 0 ∧ d.threw = false ∧
    (q.tx.kind ∈ [100,101,102] ∨ Funded d) ∧ d.specific = 0 := by
  rw [current,matches_current ok steady,claim_iff]
  exact and_congr_right fun h => by rw [no_zero h]

theorem current_known (ok : Consistent x y) (steady : same x y = true → old = fresh)
    (success : current x y q old fresh d = 0) :
    q.tx.kind ∈ Catalog.transactions ∧ Activation.typeGate y.rules q.tx.kind = some true :=
  registered ((current_iff ok steady).mp success).1

theorem invoke_iff : next before now retry pre b = .invoke pre n ↔
    before = now ∧ (pre = 0 ∨ 100 ≤ pre ∧ retry = false) ∧ b = .calculated n := by
  cases b <;> simp [next,ite_eq_iff,likely_iff]

theorem mismatch (h : before ≠ now) :
    next before now retry pre b = .stop (-193) := by simp [next,h,code]

theorem retry_tec (hard : 100 ≤ pre) (b : Base) (now : Nat) :
    next now now true pre b = .stop pre := by
  have nz : pre ≠ 0 := by omega
  simp [next,likely,nz]

theorem base_failure (go : likely retry pre = true) (now : Nat)
    (bad : b = .unknown ∨ b = .exception) :
    next now now retry pre b = .stop (-192) := by
  rcases bad with rfl|rfl <;> simp [next,go,code]

theorem finish_iff :
    (finish state call (next before now retry pre b)).event.applied = true ↔
      before = now ∧ (pre = 0 ∨ 100 ≤ pre ∧ retry = false) ∧
        ∃ n out, b = .calculated n ∧ call pre n = some out ∧ out.event.applied = true := by
  by_cases height : before = now
  · subst before
    by_cases go : likely retry pre = true
    · have h := (likely_iff ..).mp go
      cases b with
      | calculated n =>
        cases ret : call pre n <;> simp [next,go,finish,ret,h]
      | unknown | exception => simp [next,go,finish]
    have h := mt (likely_iff ..).mpr go
    simp [next,go,finish,h]
  simp [next,height,finish]

theorem invocation_facts (notTec : flight ≤ 0)
    (success : (finish state call (next before now retry (claim flight src d) b)).event.applied = true) :
    flight = 0 ∧ d.threw = false ∧ (src = 0 ∨ EarlyOK d) ∧ before = now ∧
    (retry = true → d.specific = 0 ∧ (src = 0 ∨ Funded d)) := by
  obtain ⟨h,left|⟨right,final⟩,_⟩ := finish_iff.mp success
  · obtain ⟨pass,ok,commonOK,specific⟩ := claim_iff.mp left
    exact ⟨pass,ok,commonOK.imp_right And.left,h,fun _ => ⟨specific,commonOK⟩⟩
  obtain ⟨pass,ok,hard⟩ := (claim_tec notTec).mp right
  refine ⟨pass,ok,?_,h,by simp [final]⟩
  rcases hard with ⟨_,early,_⟩|⟨zeroOrFunded,_⟩
  · exact Or.inr early
  exact zeroOrFunded.imp_right And.left

theorem ordinary_application (ok : Consistent x y) (steady : same x y = true → old = fresh)
    (notTec : check y.rules q fresh ≤ 0)
    (ordinary : q.tx.kind ∉ [100,101,102])
    (applied : (finish state call
      (next before now retry (current x y q old fresh d) b)).event.applied = true) :
    q.tx.kind ∈ Catalog.transactions ∧ q.tx.src ≠ 0 ∧ fresh.specific = 0 ∧
      fresh.post = 0 ∧ EarlyOK d ∧ before = now := by
  rw [current,matches_current ok steady] at applied
  obtain ⟨pass,_,early,seq,_⟩ := invocation_facts notTec applied
  have nz := mt (no_zero pass).mp ordinary
  obtain ⟨_,specific,post,_⟩ := GateDispatch.ordinary pass nz
  exact ⟨(registered pass).1,nz,specific,post,early.resolve_left nz,seq⟩

end XRPL.ApplySteps
