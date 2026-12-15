import CrossingResidual
import ClawAmount

/-! Compare normalized IOU values using the sign, exponent and mantissa
    order from STAmount. Integral values have exponent zero. -/
namespace XRPL.CrossingAmounts
open Crossing
open OfferCreate (Amount Asset)
open ClawAmount (Decimal Canonical less units mag)
variable {a b : Amount}

def decimal (a : Amount) : Decimal :=
  ⟨a.negative,BitVec.ofNat 64 a.mantissa,a.exponent⟩

def Iou (a : Amount) := a.mantissa < 2^64 ∧ Canonical (decimal a)

def Whole (a : Amount) :=
  a.exponent = 0 ∧ a.mantissa < 2^64 ∧ (a.mantissa = 0 → a.negative = false)

theorem decimal_exact (ok : Iou a) : signed a = units (decimal a) * 10000 := by
  have digits : (decimal a).mantissa.toNat = a.mantissa := by
    simp [decimal,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.1]
  rcases ok.2 with zero|nz
  · have z : a.mantissa = 0 := by rw [← digits,zero];rfl
    rw [zero]
    simp [signed,z,units,mag]
  have power : (a.exponent + 100).toNat = (a.exponent+96).toNat + 4 := by
    have lo : -96 ≤ a.exponent := nz.2.2.1
    omega
  have eq : a.mantissa * 10^(a.exponent+100).toNat = mag (decimal a) * 10000 := by
    rw [power,Nat.pow_add,← Nat.mul_assoc,mag,digits]
    rfl
  rw [signed,eq,units]
  cases sign : a.negative <;> simp [decimal,sign,Int.neg_mul]

theorem decimal_cap (ha : Iou a) (hb : Iou b) :
    cap a b = if less (decimal b) (decimal a) then b else a := by
  have text := ClawAmount.less_iff hb.2 ha.2
  simp only [cap,GT.gt,decimal_exact ha,decimal_exact hb,text]
  split <;> split <;> first | rfl | omega

theorem whole_zero (ok : Whole a) : (decimal a).mantissa = 0 ↔ a.mantissa = 0 := by
  simp [decimal,BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.2.1]

theorem whole_exact (ok : Whole a) :
    signed a = (if a.negative then -(a.mantissa : Int) else a.mantissa) * 10^100 := by
  cases sign : a.negative <;> simp [signed,ok.1,sign,Int.neg_mul]

theorem whole_order (ha : Whole a) (hb : Whole b) :
    less (decimal a) (decimal b) = true ↔ signed a < signed b := by
  have word (x : Amount) (ok : Whole x) : (decimal x).mantissa.toNat = x.mantissa := by
    simp [decimal,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.2.1]
  have aexp : (decimal a).exponent = 0 := ha.1
  have bexp : (decimal b).exponent = 0 := hb.1
  have aneg : (decimal a).negative = a.negative := rfl
  have bneg : (decimal b).negative = b.negative := rfl
  have az := ha.2.2
  have bz := hb.2.2
  simp only [less,aneg,bneg,whole_exact ha,whole_exact hb,beq_iff_eq,bne_iff_ne,
    whole_zero ha,whole_zero hb,aexp,bexp,BitVec.lt_def,GT.gt,word a ha,word b hb]
  cases x : a.negative <;> cases y : b.negative <;>
    simp [x,y,whole_zero hb,whole_zero ha] at * <;> (repeat' split) <;> simp_all <;> try omega
  rw [show (decimal b).mantissa = 0#64 ↔ b.mantissa = 0 from whole_zero hb]
  omega

theorem whole_cap (ha : Whole a) (hb : Whole b) :
    cap a b = if less (decimal b) (decimal a) then b else a := by
  simp only [cap,whole_order hb ha,GT.gt]

theorem whole_difference (ha : Whole a) (hb : Whole b) (pos : a.negative = false)
    (nonneg : b.negative = false) {c : Amount} (exact : signed c = signed a - signed b) :
    signed (clamp c) = ((a.mantissa - b.mantissa : Nat) : Int) * 10^100 := by
  rw [(CrossingResidual.clamp_asset _).2.2,exact,whole_exact ha,whole_exact hb,pos,nonneg]
  simp only [Bool.false_eq_true,if_false]
  omega

end XRPL.CrossingAmounts
