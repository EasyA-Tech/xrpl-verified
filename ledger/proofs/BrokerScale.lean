import InvariantLoan

/-! Vault precision and the signed rounding test used by ValidLoanBroker.
    All values are expressed in one common integer unit per comparison.
    The primitive decimal operations are explicit typed observations. -/
namespace XRPL.BrokerScale
open LoanValues (Numbers Asset integral num)
open InvariantLoan (Vault)
open AmountWalk (Tree)
open FieldPolicy (read)
open FixedTable (sfLEVersion sfScale)

def sfAssetsAvailable := 9*65536 + 2
def sfAssetsTotal := 9*65536 + 4
def sfAssetsDeployed := 9*65536 + 19
def sfDebtTotal := 9*65536 + 6
def sfCoverAvailable := 9*65536 + 8

structure Amount where
  value : Int
  exponent : Int

structure Arithmetic where
  numbers : Numbers := {}
  -- Addition of Numbers in Downward mode.
  sumDown : Int → Int → Int := fun x y => x + y
  -- Exponent of an STAmount, with ambient and Downward modes distinguished.
  ambient : Asset → Int → Int := fun _ _ => 0
  down : Asset → Int → Int := fun _ _ => 0
  -- STAmount construction and IOU arithmetic under TowardsZero.
  cast : Asset → Int → Amount := fun _ x => ⟨x,0⟩
  reference : Int → Bool → Int := fun _ neg => if neg then -(10^15) else 10^15
  add : Int → Int → Int := fun x y => x + y
  sub : Int → Int → Int := fun x y => x - y

def debt (m : Arithmetic) (t : Tree) := num m.numbers t sfDebtTotal
def cover (m : Arithmetic) (t : Tree) := num m.numbers t sfCoverAvailable
def byte (t : Tree) (k : Nat) := BitVec.ofNat 8 ((read t k).getD 0)
def fixed (v : Vault) := byte v.tree sfLEVersion == 2
def base (v : Vault) : Int :=
  if integral v.asset then 0 else -((byte v.tree sfScale).toNat : Int)

def total (m : Arithmetic) (v : Vault) :=
  if fixed v then
    m.sumDown (num m.numbers v.tree sfAssetsAvailable) (num m.numbers v.tree sfAssetsDeployed)
  else num m.numbers v.tree sfAssetsTotal

def scale (m : Arithmetic) (v : Vault) :=
  let x := total m v
  if fixed v then
    if x = 0 then base v else max (base v) (m.down v.asset x)
  else m.ambient v.asset x

def shift (m : Arithmetic) (x s : Int) :=
  let ref := m.reference s (decide (x < 0))
  m.sub (m.add x ref) ref

def roundToScale (m : Arithmetic) (a : Amount) (s : Int) :=
  if a.value = 0 then a.value
  else if a.exponent ≥ s then a.value
  else shift m a.value s

def rounded (m : Arithmetic) (v : Vault) (x : Int) :=
  let a := m.cast v.asset x
  if integral v.asset then a.value else roundToScale m a (scale m v)

def Dust (m : Arithmetic) (v : Vault) (x : Int) :=
  let a := m.cast v.asset x
  a.value = 0 ∨ integral v.asset = false ∧ a.exponent < scale m v ∧
    shift m a.value (scale m v) = 0

variable {v : Vault} {m : Arithmetic} {x : Int}

theorem cached_scale (h : fixed v = false) (m : Arithmetic) :
    scale m v = m.ambient v.asset (num m.numbers v.tree sfAssetsTotal) := by
  simp [scale,total,h]

theorem live_total (h : fixed v = true) (m : Arithmetic) :
    total m v = m.sumDown (num m.numbers v.tree sfAssetsAvailable)
      (num m.numbers v.tree sfAssetsDeployed) := by simp [total,h]

theorem live_base (h : fixed v = true) (z : total m v = 0) :
    scale m v = base v := by simp [scale,h,z]

theorem live_max (h : fixed v = true) (n : total m v ≠ 0) :
    scale m v = max (base v) (m.down v.asset (total m v)) := by simp [scale,h,n]

theorem scale_floor (h : fixed v = true) (m : Arithmetic) : base v ≤ scale m v := by
  by_cases z : total m v = 0
  · rw [live_base h z]; omega
  · rw [live_max h z]; omega

theorem rounded_zero : rounded m v x = 0 ↔ Dust m v x := by
  simp only [rounded,roundToScale,Dust]
  by_cases zero : (m.cast v.asset x).value = 0
  · simp [zero]
  cases h : integral v.asset
  · by_cases lt : (m.cast v.asset x).exponent < scale m v
    · simp [zero,lt,show ¬ scale m v ≤ (m.cast v.asset x).exponent by omega]
    · simp [zero,lt,Int.le_of_not_gt lt]
  · simp

theorem integral_dust (h : integral v.asset = true) :
    Dust m v x ↔ (m.cast v.asset x).value = 0 := by simp [Dust,h]

theorem nonzero_dust (h : Dust m v x) (n : (m.cast v.asset x).value ≠ 0) :
    v.asset = .iou ∧ (m.cast v.asset x).exponent < scale m v ∧
      shift m (m.cast v.asset x).value (scale m v) = 0 := by
  obtain ⟨a,b,c⟩ := h.resolve_left n
  exact ⟨by cases e : v.asset <;> simp [e,integral] at a ⊢, b, c⟩

/-- Truncation to a grid in the common integer unit. -/
def chop (q : Nat) (x : Int) := x.tdiv q * q

theorem chop_abs (q : Nat) (x : Int) :
    (chop q x).natAbs = x.natAbs / q * q := by
  rw [chop,Int.natAbs_mul,Int.natAbs_tdiv]
  rfl

theorem chop_zero {q : Nat} (pos : 0 < q) : chop q x = 0 ↔ x.natAbs < q := by
  rw [← Int.natAbs_eq_zero,chop_abs,Nat.mul_eq_zero,Nat.div_eq_zero_iff_lt pos]
  simp [Nat.ne_of_gt pos]

theorem chop_bound {q : Nat} (pos : 0 < q) (x : Int) :
    (chop q x).natAbs ≤ x.natAbs ∧ x.natAbs < (chop q x).natAbs + q := by
  rw [chop_abs]
  have := Nat.mod_add_div x.natAbs q
  have := Nat.mod_lt x.natAbs pos
  rw [Nat.mul_comm]
  omega

/-- Sufficient conditions on the primitive arithmetic to use one grid
    throughout the comparison. Only the executed branches need satisfy them. -/
structure Grid (m : Arithmetic) (v : Vault) (x : Int) (q : Nat) : Prop where
  pos : 0 < q
  castBin : chop q (m.cast v.asset x).value = chop q x
  aligned : integral v.asset = true ∨ scale m v ≤ (m.cast v.asset x).exponent →
    chop q (m.cast v.asset x).value = (m.cast v.asset x).value
  addition : integral v.asset = false → (m.cast v.asset x).value ≠ 0 →
    (m.cast v.asset x).exponent < scale m v →
    let y := (m.cast v.asset x).value
    let ref := m.reference (scale m v) (decide (y < 0))
    m.add y ref = chop q y + ref
  subtraction : integral v.asset = false → (m.cast v.asset x).value ≠ 0 →
    (m.cast v.asset x).exponent < scale m v →
    let y := (m.cast v.asset x).value
    let ref := m.reference (scale m v) (decide (y < 0))
    m.sub (m.add y ref) ref = m.add y ref - ref

theorem rounded_grid {q : Nat} (h : Grid m v x q) : rounded m v x = chop q x := by
  rw [← h.castBin]
  simp only [rounded,roundToScale]
  cases i : integral v.asset
  · by_cases z : (m.cast v.asset x).value = 0
    · simp [z,chop]
    by_cases le : scale m v ≤ (m.cast v.asset x).exponent
    · simpa [z,le] using (h.aligned (.inr le)).symm
    · have lt := Int.lt_of_not_ge le
      simp only [Bool.false_eq_true,if_false,z,ge_iff_le,le,shift]
      have a := h.addition i z lt
      have s := h.subtraction i z lt
      dsimp only at a s
      rw [s,a,Int.add_sub_cancel]
  · exact (h.aligned (.inl i)).symm

theorem dust_iff_small {q : Nat} (h : Grid m v x q) : Dust m v x ↔ x.natAbs < q := by
  rw [← rounded_zero,rounded_grid h,chop_zero h.pos]

theorem chop_neg (q : Nat) (x : Int) : chop q (-x) = -chop q x := by
  rw [chop,Int.neg_tdiv,Int.neg_mul]; rfl

theorem chop_nat (q x : Nat) : chop q x = ((x / q * q : Nat) : Int) := by
  rw [chop,← Int.ofNat_tdiv,Int.natCast_mul]

theorem chop_finer {u : Nat} (pos : 0 < u) (n : Nat) (x : Int) :
    chop (u*n) (chop u x) = chop (u*n) x := by
  have nat (y : Nat) : chop (u*n) (chop u y) = chop (u*n) y := by
    rw [chop_nat,chop_nat,chop_nat,Nat.mul_comm (y / u) u,
      Nat.mul_div_mul_left _ _ pos,Nat.div_div_eq_div_mul]
  cases x with
  | ofNat y => exact nat y
  | negSucc y =>
    change chop (u*n) (chop u (-((y+1 : Nat) : Int))) = chop (u*n) (-((y+1 : Nat) : Int))
    rw [chop_neg,chop_neg,chop_neg,nat]

def signedRef (q : Nat) (y : Int) :=
  let ref := ((10^15*q : Nat) : Int)
  if y < 0 then -ref else ref

theorem reference_shift {q : Nat} (pos : 0 < q) (y : Int) :
    chop q (y + signedRef q y) = chop q y + signedRef q y := by
  have nat (z : Nat) (n : Nat) :
      chop q ((z : Int) + ((n*q : Nat) : Int)) = chop q z + ((n*q : Nat) : Int) := by
    rw [← Int.natCast_add,chop_nat,chop_nat,Nat.add_mul_div_right _ _ pos,Nat.add_mul,
      Int.natCast_add]
  dsimp only [signedRef]
  split
  · rename_i lt
    have e : y = -((y.natAbs : Nat) : Int) := by omega
    rw [e,← Int.neg_add,chop_neg,nat,chop_neg,Int.neg_add]
  · rename_i nn
    have e : y = ((y.natAbs : Nat) : Int) := by omega
    rw [e]
    exact nat ..

/-- Sufficient local precision assumptions on each primitive. Conversion
    may truncate at a strictly finer precision. The sum with the signed
    reference truncates on the target grid, and the subtraction is exact. -/
theorem grid_of_precision {u n : Nat} (pos : 0 < u) (size : 0 < n)
    (cast : (m.cast v.asset x).value = chop u x)
    (aligned : integral v.asset = true ∨ scale m v ≤ (m.cast v.asset x).exponent →
      ((u*n : Nat) : Int) ∣ (m.cast v.asset x).value)
    (precision : integral v.asset = false → (m.cast v.asset x).value ≠ 0 →
      (m.cast v.asset x).exponent < scale m v →
      let y := (m.cast v.asset x).value
      let ref := m.reference (scale m v) (decide (y < 0))
      ref = signedRef (u*n) y ∧ m.add y ref = chop (u*n) (y + ref) ∧
        m.sub (m.add y ref) ref = m.add y ref - ref) :
    Grid m v x (u*n) := by
  have qp := Nat.mul_pos pos size
  refine ⟨qp,by rw [cast,chop_finer pos],fun h => Int.tdiv_mul_cancel (aligned h),?_,?_⟩
  · intro a b c
    obtain ⟨ref,add,_⟩ := precision a b c
    dsimp only
    rw [add,ref,reference_shift qp]
  · exact fun a b c => (precision a b c).2.2

theorem unit_debt {q : Nat} (h : Grid m v x q) (aligned : (q : Int) ∣ x) :
    Dust m v x ↔ x = 0 := by
  rw [← rounded_zero,rounded_grid h,chop,Int.tdiv_mul_cancel aligned]

end XRPL.BrokerScale
