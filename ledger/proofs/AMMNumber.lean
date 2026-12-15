import ClawAmount
import Activation

/-! Decimal Number operations for AMM checks. The arithmetic inputs carry
    operand values, scale and rounding mode. No comparison or root verdict
    is supplied. See InvariantAMM.md for the arithmetic correspondence. -/
namespace XRPL.AMMNumber
open ClawAmount (Decimal)
open Activation (Rules enabled)
open AmendmentTable

inductive Scale where
  | small | legacy | large320 | large330
  deriving DecidableEq, Repr

inductive Mode where
  | nearest | towardZero | downward | upward
  deriving DecidableEq, Repr

inductive Op where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def large (r : Rules) := enabled r featureSingleAssetVault.id ||
  enabled r featureLendingProtocol.id || enabled r featureMPTokensV2.id

def guarded (r : Rules) := large r || enabled r fixCleanup3_2_0.id || enabled r fixCleanup3_3_0.id

def scale (r : Rules) :=
  if !large r then Scale.small
  else if enabled r fixCleanup3_3_0.id then .large330
  else if enabled r fixCleanup3_2_0.id then .large320
  else .legacy

def digits (s : Scale) : Nat := if s = .small then 15 else 18

def zero : Decimal := ⟨false,0,-2147483648⟩

def number (s : Scale) (n : Nat) (log : Nat) (neg : Bool := false) : Decimal :=
  let expansion := digits s - log
  ⟨neg,BitVec.ofNat 64 (n * 10^expansion),-(expansion : Int)⟩

def one (s : Scale) : Decimal := number s 1 0

def tolerance (s : Scale) : Decimal := {(one s) with exponent := (one s).exponent - 11}

def less (x y : Decimal) : Bool :=
  if x.negative != y.negative then x.negative
  else if x.mantissa == 0 then y.mantissa != 0
  else if y.mantissa == 0 then false
  else if x.exponent > y.exponent then x.negative
  else if x.exponent < y.exponent then !x.negative
  else if x.negative then decide (x.mantissa > y.mantissa)
  else decide (x.mantissa < y.mantissa)

def shift (x : Decimal) (e : Int) : Decimal :=
  if x.exponent + e < -32768 then zero else {x with exponent := x.exponent + e}

/- A concrete decimal arithmetic instance. It rounds the exact rational
   result to a selected number of digits. The control proofs also apply to
   other implementations of the primitive operations. -/
def signed (x : Decimal) : Int := if x.negative then -x.mantissa.toNat else x.mantissa.toNat

def logTen (x : Nat) : Nat :=
  if x < 10 then 0 else logTen (x / 10) + 1
termination_by x
decreasing_by omega

def power (n : Int) : Nat := 10^n.toNat

def increment (mode : Mode) (negative : Bool) (q r d : Nat) : Bool :=
  match mode with
  | .nearest => decide (2*r > d ∨ (2*r = d ∧ q%2 = 1))
  | .towardZero => false
  | .downward => negative && r != 0
  | .upward => !negative && r != 0

def rounded (mode : Mode) (negative : Bool) (n d : Nat) : Nat :=
  let q := n/d
  if increment mode negative q (n%d) d then q+1 else q

def normalize (s : Scale) (mode : Mode) (v : Int) (d : Nat) (exp : Int) : Decimal :=
  if v = 0 ∨ d = 0 then zero
  else
    let n := v.natAbs
    let guess := (logTen n : Int) - (logTen d : Int)
    let top := if n * power (-guess) < d * power guess then guess-1 else guess
    let k := top - (digits s : Int)
    let a := rounded mode (decide (v < 0)) (n * power (-k)) (d * power k)
    let carry := 10^(digits s+1) ≤ a
    let e := if carry then exp + k + 1 else exp + k
    if e < -32768 then zero
    else ⟨decide (v < 0),BitVec.ofNat 64 (if carry then a/10 else a),e⟩

def convert (s : Scale) (mode : Mode) (x : Decimal) := normalize s mode (signed x) 1 x.exponent

def toLP (mode : Mode) (x : Decimal) : Decimal :=
  let y := convert .small mode x
  if y.exponent < -96 then {} else y

def applyOp (s : Scale) (mode : Mode) (op : Op) (x y : Decimal) : Decimal :=
  match op with
  | .mul => normalize s mode (signed x * signed y) 1 (x.exponent+y.exponent)
  | .div =>
    let num := if y.negative then -signed x else signed x
    normalize s mode num y.mantissa.toNat (x.exponent-y.exponent)
  | .add | .sub =>
    let e := if x.mantissa == 0 then y.exponent
      else if y.mantissa == 0 then x.exponent else min x.exponent y.exponent
    let a := signed x * (power (x.exponent-e) : Int)
    let b := signed y * (power (y.exponent-e) : Int)
    normalize s mode (if op = .sub then a-b else a+b) 1 e

structure Math where
  fuel : Nat := 64
  ambient : Mode := .nearest
  toleranceScale : Scale := .large330
  currentFix : Option Bool := none
  cast : Scale → Mode → Decimal → Decimal := convert
  op : Scale → Mode → Op → Decimal → Decimal → Decimal := applyOp
  lp : Scale → Mode → Decimal → Decimal := fun _ => toLP

def creationMode (m : Math) (r : Rules) : Mode :=
  if m.currentFix.getD (guarded r && enabled r fixAMMv1_3.id) then .downward else m.ambient

structure Context where
  math : Math
  scale : Scale
  mode : Mode

def normal (m : Math) (r : Rules) : Context := ⟨m, scale r, m.ambient⟩
def creation (m : Math) (r : Rules) : Context := ⟨m, scale r, creationMode m r⟩

def op (c : Context) := c.math.op c.scale c.mode
def cast (c : Context) := c.math.cast c.scale c.mode
def lp (c : Context) := c.math.lp c.scale c.mode
def literal (c : Context) := number c.scale

def product (c : Context) (a b : Decimal) := op c .mul (cast c a) (cast c b)

variable {x y : Decimal} {s : Scale} {m : Math} {r : Rules}

theorem irrefl (x : Decimal) : less x x = false := by
  cases h : x.negative <;> by_cases z : x.mantissa = 0#64 <;>
    simp [less,h,z,BitVec.lt_def]

theorem asymm (test : less x y = true) : less y x = false := by
  cases a : x.negative <;> cases b : y.negative <;>
    by_cases u : x.mantissa = 0#64 <;> by_cases v : y.mantissa = 0#64 <;>
    simp [less,a,b,u,v,BitVec.lt_def] at test ⊢ <;> omega

theorem tol_units (s : Scale) : ClawAmount.units (tolerance s) = 10^85 := by
  cases s <;> simp [ClawAmount.units,ClawAmount.mag,tolerance,one,number,digits]

theorem downward (auto : m.currentFix = none) (guard : guarded r = true)
    (fix : enabled r fixAMMv1_3.id = true) : (creation m r).mode = .downward := by
  simp [creation,creationMode,auto,guard,fix]

theorem legacy_mode (auto : m.currentFix = none) (missing : guarded r = false) :
    creation m r = normal m r := by
  simp [creation,normal,creationMode,auto,missing]

theorem small_iff : scale r = .small ↔ large r = false := by
  unfold scale
  split
  · simp_all
  split <;> simp_all
  split <;> simp_all

theorem round_down {num den : Nat} (nz : 0 < den) :
    rounded .downward false num den * den ≤ num ∧
      num < (rounded .downward false num den + 1) * den := by
  have eq := Nat.mod_add_div num den
  have small := Nat.mod_lt num nz
  simp only [rounded,increment,Bool.false_and,Bool.false_eq_true,if_false,Nat.add_mul,Nat.one_mul,
    Nat.mul_comm (num / den) den]
  omega

theorem nearest_tie {num den : Nat} (tie : 2*(num%den) = den) (sgn : Bool) :
    rounded .nearest sgn num den % 2 = 0 := by
  simp only [rounded,increment,decide_eq_true_eq,tie,Nat.lt_irrefl,false_or,true_and]
  split <;> omega

def Normalized (s : Scale) (x : Decimal) : Prop :=
  x = zero ∨ (10^(digits s) ≤ x.mantissa.toNat ∧ x.mantissa.toNat < 10^(digits s+1) ∧
    -96 ≤ x.exponent)

theorem normalized_nonzero (valid : Normalized s x) (nz : x.mantissa ≠ 0#64) :
    10^(digits s) ≤ x.mantissa.toNat ∧ x.mantissa.toNat < 10^(digits s+1) ∧
      -96 ≤ x.exponent := valid.resolve_left fun h => nz (h ▸ rfl)

theorem magnitude (vx : Normalized s x) (vy : Normalized s y)
    (nx : x.mantissa ≠ 0#64) (ny : y.mantissa ≠ 0#64)
    (h : x.exponent < y.exponent) : ClawAmount.mag x < ClawAmount.mag y := by
  have a := normalized_nonzero vx nx
  have b := normalized_nonzero vy ny
  have steps : (x.exponent+96).toNat+1 ≤ (y.exponent+96).toNat := by omega
  have growth := Nat.pow_le_pow_right (n := 10) (by decide) steps
  have bound := Nat.mul_le_mul_left (10^digits s) growth
  rw [Nat.pow_succ 10 (x.exponent+96).toNat,Nat.mul_comm (10^(x.exponent+96).toNat) 10,
    ← Nat.mul_assoc,← Nat.pow_succ] at bound
  have strict := Nat.mul_lt_mul_of_pos_right a.2.1
    (Nat.pow_pos (n := (x.exponent + 96).toNat) (by decide : 0 < 10))
  exact Nat.lt_of_lt_of_le strict (Nat.le_trans bound (Nat.mul_le_mul_right _ b.1))

theorem less_positive (vx : Normalized s x) (vy : Normalized s y)
    (sx : x.negative = false) (sy : y.negative = false) :
    less x y = true ↔ ClawAmount.units x < ClawAmount.units y := by
  simp only [ClawAmount.units,sx,sy,Bool.false_eq_true,if_false,Int.ofNat_lt]
  by_cases nx : x.mantissa = 0#64
  · simp [less,sx,sy,nx,ClawAmount.mag_zero.mpr nx,Nat.pos_iff_ne_zero,ClawAmount.mag_zero]
  by_cases ny : y.mantissa = 0#64
  · simp [less,sx,sy,ny,nx,ClawAmount.mag_zero.mpr ny]
  simp [less,sx,sy,ny,nx]
  by_cases small : x.exponent < y.exponent
  · have result := magnitude vx vy nx ny small; omega
  by_cases largeExp : y.exponent < x.exponent
  · have result := magnitude vy vx ny nx largeExp; omega
  have eq : x.exponent = y.exponent := by omega
  simp [ClawAmount.mag,eq,BitVec.lt_def]
  exact (Nat.mul_lt_mul_right (Nat.pow_pos (n := (y.exponent + 96).toNat)
    (by decide : 0 < 10))).symm

theorem tol_normalized (s : Scale) : Normalized s (tolerance s) := by
  right
  cases s <;> simp [digits,tolerance,one,number]

theorem tol_test (vx : Normalized s x) (sx : x.negative = false) :
    less x (tolerance s) = true ↔ ClawAmount.units x < 10^85 := by
  rw [less_positive vx (tol_normalized s) sx rfl,tol_units]

end XRPL.AMMNumber
