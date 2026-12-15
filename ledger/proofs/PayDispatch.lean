import PayStage
import PayMetadata

/-! Run the full protocol tuple on the payment or its ordinary reset.
    No supplied check vote, fee claim, metadata flag or choice of stage. -/
namespace XRPL.PayDispatch
open PayInput (Case Ready context payer)
open PayStage (images trial journal)
open GuardRoute (Stage)
open InvariantFallback (Candidate Outcome)
open InvariantDispatch (Scope check)
open ProtocolExecution (Request inputs)
open SHAMap (Digest)

def data (c : Case) := PayChecks.setup (images c) c.height
def request (c : Case) (dry : Bool) : Request :=
  ⟨0,2,false,false,journal c,false,false,dry,payer c⟩

def profile (c : Case) (id : Digest) (index : Nat) : PayMetadata.Profile :=
  ⟨c.src,c.dst,c.a,c.b,c.p,id,c.height,index⟩

def observed (c : Case) (id : Digest) (index : Nat) (dry : Bool) :=
  PayMetadata.measure (context c) (data c)
    {request c dry with affected := (InvariantView.changes (context c) (trial c .original)).length}
    (profile c id index)

def test (c : Case) (s : Stage) :=
  ProtocolExact.pass (context c) (data c) (payer c) s (journal c s)
    (GuardRoute.localResult 0 s) c.p.fee

def blocked (c : Case) := InvariantPseudo.enforce c.rules && c.b.sequence == 0

def code (c : Case) : Int := if blocked c then 147 else 0
def stage (c : Case) : Stage := if blocked c then .soft else .original
def retained (c : Case) : Candidate :=
  ⟨code c,c.p.fee,some (if blocked c then .protocolOnly else .full),test c (stage c)⟩

def plan (c : Case) (dry : Bool) :=
  ProtocolView.model (context c) (data c) (inputs (request c dry))
def config (c : Case) (dry : Bool) := InvariantCommit.config (context c) (plan c dry)
def outcome (c : Case) (dry : Bool) :=
  ProtocolExecution.execute (context c) (data c) (request c dry)

variable {c : Case}

theorem measured (h : Ready c) (id : Digest) (i : Nat) (dry : Bool) :
    observed c id i dry = request c dry := by
  rw [observed,PayMetadata.measured,PayStage.count h]; rfl

theorem failed_iff (c : Case) :
    blocked c = true ↔ InvariantPseudo.enforce c.rules = true ∧ c.b.sequence = 0 := by
  simp [blocked]

theorem candidate_iff (h : Ready c) :
    InvariantDispatch.Correct .full (test c .original) ↔ blocked c = false := by
  change InvariantDispatch.Correct .full
    (ProtocolExact.pass (context c) (PayChecks.setup (images c) c.height) (payer c)
      .original (journal c .original) 0 (context c).authorized) ↔ _
  rw [PayChecks.good (PayStage.priced h .original)]
  change PayGuards.Sequences (context c) (trial c .original) (images c .original) ↔ _
  rw [PayStage.sequence h]
  simp [PayGuards.Enabled,context,blocked]

theorem original (h : Ready c) : check .full 0 (test c .original) = code c := by
  cases w : blocked c
  · exact (InvariantDispatch.unchanged ..).mpr (.inl ((candidate_iff h).mpr w)) |>.trans
      (by simp [code,w])
  have bad := mt (candidate_iff h).mp (by simp [w])
  rw [InvariantDispatch.failure_code bad,code,if_pos w]; rfl

theorem retry (h : Ready c) (s : Stage) (ne : s ≠ .original) :
    check .protocolOnly (GuardRoute.localResult 0 s) (test c s) =
      GuardRoute.localResult 0 s :=
  PayChecks.same (x := context c) (xs := images c) (height := c.height)
    (p := payer c) (j := journal c s) (s := s) (PayStage.priced h s)
    ((PayStage.sequence h s).mpr (fun eq => (ne eq).elim))

theorem entry (c : Case) (dry : Bool) :
    (plan c dry).entry = ⟨0,c.p.fee,true⟩ := rfl

theorem soft (h : Ready c) (dry : Bool) :
    (config c dry).invariantReset = ⟨0,c.p.fee,test c .soft⟩ := by
  change InvariantFallback.Reset.mk (ResetSafety.reset (payer c) c.p.fee).code
    (ResetSafety.reset (payer c) c.p.fee).fee
    (InvariantView.inspect (context c)
      (GuardRoute.applyAt (ProtocolView.overlay (context c) (data c) (payer c))
      .soft (trial c .soft) 147) 147 (ResetSafety.reset (payer c) c.p.fee).fee) = _
  rw [PayInput.reset h]; rfl

theorem first (h : Ready c) (dry : Bool) :
    InvariantFallback.checked (plan c dry).entry (config c dry) = retained c := by
  rw [InvariantFallback.checked,entry,soft h]
  have vote : (config c dry).tests = test c .original := rfl
  have second : check .protocolOnly 147 (test c .soft) = 147 := retry h .soft (by decide)
  rw [vote]
  simp only [InvariantFallback.firstPass,original h,retained,stage,code]
  cases b : blocked c <;> simp [InvariantFallback.resetToFeeClaim,second]

theorem run (h : Ready c) (dry : Bool) :
    outcome c dry = InvariantFallback.finish dry (retained c) := by
  change InvariantFallback.run (plan c dry).entry (config c dry) = _
  have rc : (retained c).code = 0 ∨ 100 ≤ (retained c).code := by
    simp only [retained,code]; split <;> omega
  have ok : ¬ ((retained c).code ≠ 0 ∧ (retained c).code < 100) := by omega
  have fee : ¬ (retained c).fee < 0 := Int.not_lt.mpr h.cost
  rw [InvariantFallback.run]
  simp only [first h,ok,fee,if_false]
  rfl

theorem applied (h : Ready c) : outcome c false = .applied (retained c) := run h false

theorem preview (h : Ready c) : outcome c true = .dryRun (retained c) ∧
    (outcome c true).burn false = 0 := by rw [run h]; exact ⟨rfl,rfl⟩

theorem round (h : Ready c) (dry : Bool) :
    GuardRoute.round (context c) (plan c dry) = stage c := by
  have vote : (InvariantCommit.config (context c) (plan c dry)).tests = test c .original := rfl
  rw [GuardRoute.round,entry,vote,show (plan c dry).firstLarge = false from rfl]
  simp only [Bool.false_eq_true,if_false,original h,code,stage]
  cases blocked c <;> decide

end XRPL.PayDispatch
