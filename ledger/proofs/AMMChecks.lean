import AMMPool

/-! Numeric AMM helpers. Results are stated both on executable roots
    and, under the explicit iteration premise, on unbounded traces. -/
namespace XRPL.AMMChecks
open AMMNumber
open AMMRoot (root2 Returns)
open AMMPool (Balances)
open ClawAmount (Decimal units signum)

def validBalances (b : Balances) (allowZero : Bool) :=
  let pos := decide (0 < signum b.first ∧ 0 < signum b.second ∧ 0 < signum b.share)
  if allowZero then pos || (b.first.mantissa == 0 && b.second.mantissa == 0 && b.share.mantissa == 0)
  else pos

def Positive (b : Balances) := 0 < units b.first ∧ 0 < units b.second ∧ 0 < units b.share
def Empty (b : Balances) := units b.first = 0 ∧ units b.second = 0 ∧ units b.share = 0

def ratio (c : Context) (mean share : Decimal) := op c .div (op c .sub share mean) share

def within (c : Context) (a b : Decimal) :=
  if a == b then true else
    let low := if less b a then b else a
    let high := if less b a then a else b
    less (ratio c low high) (tolerance c.math.toleranceScale)

def precision (c : Context) (mean share : Decimal) :=
  if signum share ≤ 0 then true
  else if !less mean (cast c share) then true
  else within c mean (cast c share)

def Precision (c : Context) (mean share : Decimal) : Prop :=
  0 < units share → less mean (cast c share) = true →
    less (ratio c mean (cast c share)) (tolerance c.math.toleranceScale) = true

def radicand (c : Context) (b : Balances) := product c b.first b.second

def created (c : Context) (b : Balances) :=
  if !validBalances b false then false
  else (root2 c (radicand c b)).any fun mean => lp c mean == b.share

def general (c : Context) (b : Balances) (allowZero : Bool) :=
  (root2 c (radicand c b)).any fun mean =>
    validBalances b allowZero && precision c mean b.share

def floorDivisor : Nat := 10000

def scaled (c : Context) (share : Decimal) :=
  op c .mul (cast c share) (number c.scale floorDivisor 4)

def square (c : Context) (share : Decimal) :=
  op c .mul (scaled c share) (scaled c share)

def floorCheck (c : Context) (b : Balances) :=
  if less (square c b.share) (radicand c b) then false else true

def Supported (c : Context) (b : Balances) := (root2 c (radicand c b)).isSome = true

variable {c : Context} {b : Balances} {a m l : Decimal} {z : Bool}

theorem units_zero : units a = 0 ↔ a.mantissa = 0 := by
  rw [← ClawAmount.mag_zero]
  cases s : a.negative <;> simp [units,s] <;> omega

theorem balances_iff : validBalances b z = true ↔ Positive b ∨ (z = true ∧ Empty b) := by
  cases z <;> simp [validBalances,Positive,Empty,units_zero,and_assoc,(ClawAmount.sign_exact _).2]

theorem within_iff (low : less m l = true) :
    within c m l = true ↔ less (ratio c m l) (tolerance c.math.toleranceScale) = true := by
  have ne : m ≠ l := by rintro rfl; simp [irrefl] at low
  simp [within,ne,asymm low]

theorem precision_iff : precision c m l = true ↔ Precision c m l := by
  by_cases pos : 0 < signum l
  · have yes := (ClawAmount.sign_exact _).2.mp pos
    cases h : less m (cast c l)
    · simp [precision,Precision,h,Int.not_le.mpr pos]
    simp [precision,Precision,h,yes,Int.not_le.mpr pos,within_iff h]
  have no := mt (ClawAmount.sign_exact l).2.mpr pos
  simp [precision,Precision,Int.not_lt.mp pos,no]

theorem floor_iff : floorCheck c b = true ↔ less (square c b.share) (radicand c b) = false :=
  by simp [floorCheck]

theorem created_iff : created c b = true ↔ Positive b ∧
    ∃ mean, root2 c (radicand c b) = some mean ∧ lp c mean = b.share := by
  cases h : root2 c (radicand c b) <;>
    simp [created,h,← Bool.not_eq_true,balances_iff]

theorem general_iff : general c b z = true ↔ (Positive b ∨ (z = true ∧ Empty b)) ∧
    ∃ mean, root2 c (radicand c b) = some mean ∧ Precision c mean b.share := by
  cases h : root2 c (radicand c b) <;> simp [general,h,balances_iff,precision_iff]

theorem created_return (enough : Supported c b) :
    created c b = true ↔ Positive b ∧
      ∃ mean, Returns c (radicand c b) mean ∧ lp c mean = b.share := by
  simp only [created_iff,AMMRoot.root_adequate enough]

theorem general_return (enough : Supported c b) :
    general c b z = true ↔ (Positive b ∨ (z = true ∧ Empty b)) ∧
      ∃ mean, Returns c (radicand c b) mean ∧ Precision c mean b.share := by
  simp only [general_iff,AMMRoot.root_adequate enough]

theorem gross_zero (amount : units l = 0) : precision c m l = true :=
  precision_iff.mpr fun pos => (Int.lt_irrefl _ (amount ▸ pos)).elim

theorem tolerated (positive : 0 < units l) (weak : less m (cast c l) = true)
    (fit : Normalized c.math.toleranceScale (ratio c m (cast c l)))
    (pos : (ratio c m (cast c l)).negative = false) :
    precision c m l = true ↔ units (ratio c m (cast c l)) < 10^85 := by
  rw [precision_iff,Precision,← tol_test fit pos]
  simp only [positive,weak,true_implies]

theorem threshold_strict (positive : 0 < units l) (weak : less m (cast c l) = true)
    (bound : ratio c m (cast c l) = tolerance c.math.toleranceScale) :
    precision c m l = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have hit := precision_iff.mp ok positive weak
  simp [bound,irrefl] at hit

theorem general_supported (ok : general c b z = true) : Supported c b := by
  obtain ⟨_,m,yes,_⟩ := general_iff.mp ok
  simp [Supported,yes]

theorem created_supported (ok : created c b = true) : Supported c b := by
  obtain ⟨_,m,yes,_⟩ := created_iff.mp ok
  simp [Supported,yes]

/-- If the computed fraction is an upper bound on the actual fraction,
    a passing weak test also bounds the exact integer deficit. -/
theorem relative_bound (positive : 0 < units l) (weak : less m (cast c l) = true)
    (fit : Normalized c.math.toleranceScale (ratio c m (cast c l)))
    (pos : (ratio c m (cast c l)).negative = false)
    (upper : (units l - units m) * 10^96 ≤ units (ratio c m (cast c l)) * units l)
    (ok : precision c m l = true) :
    (units l - units m) * 10^11 < units l := by
  have actual := (tolerated positive weak fit pos).mp ok
  have small := Int.lt_of_le_of_lt upper (Int.mul_lt_mul_of_pos_right actual positive)
  rw [show (10:Int)^96 = 10^11 * 10^85 by simp,← Int.mul_assoc,
    Int.mul_comm ((10:Int)^85)] at small
  exact Int.lt_of_mul_lt_mul_right small (Int.le_of_lt (Int.pow_pos (by decide)))

theorem square_order (q : Normalized c.scale (square c b.share))
    (p : Normalized c.scale (radicand c b))
    (qs : (square c b.share).negative = false) (ps : (radicand c b).negative = false) :
    floorCheck c b = true ↔ units (radicand c b) ≤ units (square c b.share) := by
  rw [floor_iff,Bool.eq_false_iff,Ne,less_positive q p qs ps,Int.not_lt]

/-- A sufficient directional error condition for the stronger statement on
    exact quantities. A rounded inequality alone need not imply this. -/
theorem exact_floor (q : Normalized c.scale (square c b.share))
    (p : Normalized c.scale (radicand c b))
    (qs : (square c b.share).negative = false) (ps : (radicand c b).negative = false)
    (poolBound : units b.first * units b.second ≤ units (radicand c b) * 10^96)
    (limitBound : units (square c b.share) * 10^96 ≤ (units b.share * floorDivisor)^2)
    (ok : floorCheck c b = true) :
    units b.first * units b.second ≤ (units b.share * floorDivisor)^2 := by
  have cmp := (square_order q p qs ps).mp ok
  have pos : 0 < (10:Int)^96 := Int.pow_pos (by decide)
  exact Int.le_trans poolBound (Int.le_trans
    (Int.mul_le_mul_of_nonneg_right cmp (Int.le_of_lt pos)) limitBound)

theorem valid_empty (ok : general c b true = true) (anyZero :
    units b.first = 0 ∨ units b.second = 0 ∨ units b.share = 0) : Empty b := by
  rcases (general_iff.mp ok).1 with h|⟨_,empty⟩
  · unfold Positive at h; omega
  exact empty

theorem allowed_zero (empty : Empty b) (done : Supported c b) :
    general c b true = true ∧ general c b false = false := by
  obtain ⟨y,yes⟩ := Option.isSome_iff_exists.mp done
  refine ⟨general_iff.mpr ⟨.inr ⟨rfl,empty⟩,y,yes,precision_iff.mp (gross_zero empty.2.2)⟩,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  have p := (general_iff.mp bad).1
  simp only [Positive,empty.1,Int.lt_irrefl] at p
  simp at p

end XRPL.AMMChecks
