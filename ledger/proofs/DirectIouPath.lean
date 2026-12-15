import DirectIouParity
import RouteFactory
import Sandbox

/-! Project one trust line to both route construction and execution.
    The construction values are before balanceHookIOU. The liquidity
    estimate is computed after that hook. -/
namespace XRPL.DirectIouPath
open DirectIou
open IouAmount (Amount Normal Config neg add signum)
open IouAmountOrder (units)
open RouteFactory (Frame Env issued attempt)
open RouteDirect (Sides)
open StepPolicyCheck (Seen)

structure Row where
  auth : Sides
  ripple : Sides
  balance : Amount
  lowLimit : Amount
  highLimit : Amount
  qualities : Line
  deriving Repr, DecidableEq

def context (frame : Frame) (a b k : Nat) : Context :=
  ⟨a,b,k,!frame.before.isEmpty,frame.last,frame.query.mode != .payment⟩

def raw (a b : Nat) (r : Row) := if b < a then neg r.balance else r.balance

def limit (a b : Nat) (r : Row) := if b < a then r.lowLimit else r.highLimit

def line (a b : Nat) (r : Row) : RouteDirect.Line :=
  ⟨r.auth,r.ripple,r.balance.mantissa == 0,units (raw a b r),units (limit a b r)⟩

def read (c : Context) (row : Option Row) (hook : Amount → Amount)
    (fees : StepPolicyFees.View) (f : Facts) : Facts :=
  {f with
    line := row.map Row.qualities
    owed := hook ((row.map (raw c.src c.dst)).getD IouAmount.zero)
    limit := (row.map (limit c.src c.dst)).getD IouAmount.zero
    rate := StepPolicyFees.base fees (.issue c.currency c.src)}

def Origin (e : Env) (frame : Frame) (a b k : Nat) (row : Option Row) :=
  (issued e frame a b k).line = row.map (line a b)

def Linked (tables : List Sandbox.Table) (a b k : Nat) (r : Row) (hook : Amount → Amount) :=
  units (hook (raw a b r)) = Sandbox.iou tables a b k (units (raw a b r))

def Shape (r : Row) :=
  Normal r.balance ∧ Normal r.lowLimit ∧ Normal r.highLimit

variable {a b k : Nat} {r : Row} {row : Option Row} {f : Facts} {frame : Frame}
  {e : Env} {s : Seen} {hook : Amount → Amount} {fees : StepPolicyFees.View}
  {tables : List Sandbox.Table} {cfg : Config} {target m : Amount} {d : Bool}

theorem orientation (a b : Nat) (r : Row) :
    (line a b r).owed = (if a > b then -units r.balance else units r.balance) ∧
    (line a b r).limit = (if b < a then units r.lowLimit else units r.highLimit) := by
  by_cases h : b < a <;> simp [line,raw,limit,h,IouAmountLaw.units_neg]

theorem quote_context (frame : Frame) (a b k : Nat) :
    let q := RouteDirect.context frame.query frame.before frame.last a b k
    let c := context frame a b k
    c.src = q.src ∧ c.dst = q.dst ∧ c.currency = q.currency ∧ c.last = q.last ∧
      c.crossing = q.crossing ∧ c.previous = !q.before.isEmpty := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem normal (shape : Shape r) (ok : Normal (hook (raw a b r))) :
    DirectIouBound.Legal (read (context frame a b k) (some r) hook fees f) := by
  refine ⟨ok,?_⟩
  change Normal (limit a b r)
  rw [limit]
  split
  · exact shape.2.1
  · exact shape.2.2

theorem from_factory (eq : Origin e frame a b k row)
    (accepted : (attempt e frame s (.direct a b k)).1 = 0)
    (pay : frame.query.mode = .payment) :
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    ∃ v, row = some v ∧
      RoutePermissions.LineOK (RouteDirect.context frame.query frame.before frame.last a b k)
        (issued e frame a b k) (line a b v) ∧
      (0 < units (raw a b v) ∨ 0 < units (limit a b v) + units (raw a b v)) := by
  simp only [attempt] at accepted
  obtain ⟨ready,_,_,_,cond⟩ := RoutePermissions.ok.mp accepted
  obtain ⟨l,h,ok⟩ := cond (by simp [RouteDirect.context,pay])
  rw [eq] at h
  obtain ⟨v,found,rfl⟩ := Option.map_eq_some.mp h
  refine ⟨ready.1,ready.2.1,ready.2.2.1,v,found,ok,?_⟩
  have bound := ok.2.2
  simp only [line] at bound
  omega

theorem no_extra (eq : Linked tables a b k r hook) (notXrp : b ≠ 0) :
    units (hook (raw a b r)) ≤ (line a b r).owed := by
  rw [Linked,Sandbox.iou,if_neg notXrp] at eq
  rw [eq]
  exact (Sandbox.hook_bound _ _).1

theorem can_redeem (eq : Linked tables a b k r hook) (notXrp : b ≠ 0)
    (redeems : debt (read (context frame a b k) (some r) hook fees f) none false = true) :
    0 < (line a b r).owed := by
  have p : 0 < signum (hook (raw a b r)) := of_decide_eq_true redeems
  exact Int.lt_of_lt_of_le (DirectIouBound.positive.mp p) (no_extra eq notXrp)

theorem raw_debt :
    debt (read (context frame a b k) (some r) id fees f) none false = true ↔
      0 < (line a b r).owed := by
  change decide (0 < signum (raw a b r)) = true ↔ _
  rw [decide_eq_true_eq,DirectIouBound.positive];rfl

theorem raw_limit (pay : frame.query.mode = .payment) :
    maxFlow cfg (context frame a b k) (read (context frame a b k) (some r) id fees f)
        target = .ok (m,d) ↔
    (0 < (line a b r).owed ∧ m = raw a b r ∧ d = true) ∨
    ((line a b r).owed ≤ 0 ∧ add cfg (limit a b r) (raw a b r) = .ok m ∧ d = false) := by
  rw [DirectIouQuality.ordinary (.inl (by simp [context,pay]))]
  simp only [← Int.not_lt (a:=0),DirectIouBound.positive]
  rfl

theorem positive_fee (ok : StepPolicyFees.Bounded fees) (c : Context) :
    0 < (read c row hook fees f).rate :=
  (StepPolicyFees.width (StepPolicyFees.base_range ok (.issue c.currency c.src))).1

theorem paid_side (lt : a < b) :
    let c := context frame a b k
    let x := read c (some r) hook fees f
    (x.line.bind (fun l => field c l false)) = r.qualities.lowOut ∧
    (x.line.bind (fun l => field c l true)) = r.qualities.highIn := by
  exact ⟨(DirectIouQuality.field_low (c:=context frame a b k) lt _).2,
    (DirectIouQuality.field_low (c:=context frame a b k) lt _).1⟩

end XRPL.DirectIouPath
