import CommonClaim

/-! Open-view minimum fee for single-signed payments. Model the scalar
    conversion, priority override and mulDivU on the signed XRPAmount domain. -/
namespace XRPL.LoadCharge
open CommonStages CommonClaim
open FeeSettings (Schedule U32)
open PaymentPacket (Packet)
open Pipeline (Policy)
open RootCodec (Row)

structure Load where
  localRate : U32
  remoteRate : U32
  clusterRate : U32
  unlimited : Bool

def rate (q : Load) : Nat := max q.localRate.val q.remoteRate.val
def remote (q : Load) : Nat := max q.remoteRate.val q.clusterRate.val

/-- The C++ comparison multiplies a uint32_t by 4 before comparing. -/
def factor (q : Load) : Nat :=
  if q.unlimited = true ∧ remote q < rate q ∧ rate q < (4 * remote q) % 2^32 then
    remote q else rate q

theorem rate_bound (q : Load) : rate q < 2^32 ∧ remote q < 2^32 := by
  have l := q.localRate.isLt
  have r := q.remoteRate.isLt
  have c := q.clusterRate.isLt
  unfold rate remote
  omega

theorem factor_bounds (q : Load) : q.remoteRate.val ≤ factor q ∧ factor q ≤ rate q ∧
    factor q < 2^32 := by
  unfold factor rate remote
  have l := q.localRate.isLt
  have r := q.remoteRate.isLt
  have c := q.clusterRate.isLt
  split <;> omega

theorem ordinary_rate (q : Load) (normal : q.unlimited = false) :
    factor q = rate q := by simp [factor,normal]

theorem reduced_iff (q : Load) :
    factor q < rate q ↔
      q.unlimited = true ∧ remote q < rate q ∧ rate q < (4 * remote q) % 2^32 := by
  unfold factor
  split
  · rename_i yes
    exact iff_of_true yes.2.1 yes
  · rename_i no
    exact iff_of_false (Nat.lt_irrefl _) no

theorem reduced_unwrapped (q : Load) (fits : remote q < 2^30) :
    factor q < rate q ↔
      q.unlimited = true ∧ remote q < rate q ∧ rate q < 4 * remote q := by
  rw [reduced_iff,Nat.mod_eq_of_lt (show 4 * remote q < 2^32 by omega)]

theorem fourfold (q : Load) (high : 4 * remote q ≤ rate q) : factor q = rate q := by
  have upper : (4 * remote q) % 2^32 ≤ rate q := Nat.le_trans (Nat.mod_le ..) high
  simp [factor,Nat.not_lt.mpr upper]

theorem product_fits (q : Load) {fee : Nat} (ok : fee < 2^63) :
    factor q * fee < 2^128 := by
  have bound := Nat.mul_lt_mul_of_lt_of_lt (factor_bounds q).2.2 ok
  exact Nat.lt_trans bound (by decide)

/-- The units overload swaps the two factors. The normal divisor is 256,
    so the scalar is compared to 256 before the XRP amount is compared. -/
def mulDivU (scalar fee : Nat) : Option Nat :=
  if scalar = 256 then some fee
  else if fee = 256 then if scalar < 2^63 then some scalar else none
  else
    let quotient := scalar * fee / 256
    if quotient < 2^63 then some quotient else none

def scale (q : Load) (fee : Int) : Option Int :=
  if fee = 0 then some 0
  else if fee < 0 then none
  else (mulDivU (factor q) fee.toNat).map Int.ofNat

def quotient (q : Load) (fee : Int) : Nat := factor q * fee.toNat / 256

theorem mulDivU_exact (scalar fee : Nat) (ok : fee < 2^63) :
    mulDivU scalar fee =
      if scalar * fee / 256 < 2^63 then some (scalar * fee / 256) else none := by
  by_cases same : scalar = 256
  · subst scalar
    simp [mulDivU,Nat.mul_div_cancel_left,ok]
  by_cases shortcut : fee = 256
  · subst fee
    simp [mulDivU,same,Nat.mul_div_cancel]
  simp [mulDivU,same,shortcut]

theorem scale_eq (q : Load) {fee : Int} (lower : 0 ≤ fee) (upper : fee < 2^63) :
    scale q fee =
      if quotient q fee < 2^63 then some (↑(quotient q fee)) else none := by
  have bound : fee.toNat < 2^63 := by omega
  by_cases zero : fee = 0
  · simp [scale,zero,quotient]
  rw [scale,if_neg zero,if_neg (Int.not_lt.mpr lower),mulDivU_exact _ _ bound]
  unfold quotient
  split <;> rfl

theorem scale_overflow (q : Load) {fee : Int} (lower : 0 ≤ fee) (upper : fee < 2^63) :
    scale q fee = none ↔ 2^71 ≤ factor q * fee.toNat := by
  rw [scale_eq q lower upper]
  unfold quotient
  split <;> simp <;> omega

theorem scale_exact (q : Load) {fee due : Int} (lower : 0 ≤ fee) (upper : fee < 2^63) :
    scale q fee = some due ↔ 0 ≤ due ∧ due < 2^63 ∧
      due.toNat * 256 ≤ factor q * fee.toNat ∧
        factor q * fee.toNat < (due.toNat+1) * 256 := by
  rw [scale_eq q lower upper]
  unfold quotient
  split <;> simp <;> omega

theorem minimum_iff (q : Load) {fee paid : Int} (lower : 0 ≤ fee) (upper : fee < 2^63)
    (legal : NativeWire.legal true paid) :
    (∃ due, scale q fee = some due ∧ due ≤ paid) ↔
      factor q * fee.toNat < (paid.toNat + 1) * 256 := by
  have low : 0 ≤ paid := legal.1
  have cap : paid ≤ 100000000000000000 := legal.2
  rw [scale_eq q lower upper]
  unfold quotient
  split <;> simp <;> omega


/-- The open-view call after structural packet validation. Scaling failure
    represents the exception returned as tefEXCEPTION by preclaim. -/
def preclaim (e : Policy) (fees : Schedule) (q : Load) (p : Packet) (source : Option Row)
    (seen : Bool) : Int :=
  common p.src (early e p source seen) (.calculated (calculateBaseFee fees 0 0))
    (fun base =>
      if p.fee > Accounting.cap ∨ p.fee < 0 then code .badFee
      else match scale q base with
        | none => code .exception
        | some due => feesFor p source (some due))

variable {e : Policy} {fees : Schedule} {q : Load} {p : Packet} {x : Row}
  {source : Option Row} {seen : Bool} {due : Int}

theorem same_opened (valid : PaymentPacket.Valid p) (found : scale q fees.base = some due) :
    preclaim e fees q p source seen = opened e fees p source seen (fun _ => due) := by
  have legal : ¬ (p.fee > Accounting.cap ∨ p.fee < 0) := by
    have a : 0 ≤ p.fee := valid.fee.1
    have b : p.fee ≤ Accounting.cap := valid.fee.2
    omega
  simp [preclaim,opened,decision,common,single_fee,legal,found]

theorem overflow_order (valid : PaymentPacket.Valid p) (failed : scale q fees.base = none) :
    preclaim e fees q p source seen =
      if early e p source seen = .success then -193 else code (early e p source seen) := by
  have legal : ¬ (p.fee > Accounting.cap ∨ p.fee < 0) := by
    have a : 0 ≤ p.fee := valid.fee.1
    have b : p.fee ≤ Accounting.cap := valid.fee.2
    omega
  simp [preclaim,common,single_fee,legal,failed,Nat.ne_of_gt valid.src.1,code]

theorem loaded_success (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    preclaim e fees q p (some x) seen = 0 ↔
      direct e fees p (some x) seen = 0 ∧ ∃ n, scale q fees.base = some n ∧ n ≤ p.fee := by
  cases found : scale q fees.base with
  | none =>
    rw [overflow_order valid found]
    simp [ite_eq_iff,code_zero]
  | some n =>
    rw [same_opened valid found,open_success valid ok]
    simp

theorem loaded_iff (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (lower : 0 ≤ fees.base) (upper : fees.base < 2^63) :
    preclaim e fees q p (some x) seen = 0 ↔
      direct e fees p (some x) seen = 0 ∧
      factor q * fees.base.toNat < (p.fee.toNat + 1) * 256 := by
  rw [loaded_success valid ok,minimum_iff q lower upper valid.fee]

theorem loaded_nonpositive (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    preclaim e fees q p (some x) seen ≤ 0 := by
  cases found : scale q fees.base with
  | none =>
    rw [overflow_order valid found]
    split
    · decide
    exact nonpositive _
  | some n =>
    rw [same_opened valid found]
    exact open_no_tec valid ok

theorem fee_monotone {a b : Load} {fee : Int} (ord : factor a ≤ factor b) :
    quotient a fee ≤ quotient b fee :=
  by
    have h := Nat.mul_le_mul_right fee.toNat ord
    unfold quotient
    omega

theorem privilege (q : Load) (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (lower : 0 ≤ fees.base) (upper : fees.base < 2^63)
    (pass : preclaim e fees {q with unlimited := false} p (some x) seen = 0) :
    preclaim e fees {q with unlimited := true} p (some x) seen = 0 := by
  rw [loaded_iff valid ok lower upper,ordinary_rate _ rfl] at pass
  rw [loaded_iff valid ok lower upper]
  exact ⟨pass.1,Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (factor_bounds {q with unlimited := true}).2.1) pass.2⟩

theorem normal (q : Load) (normal : rate q = 256) (floor : 256 ≤ q.remoteRate.val)
    {fee : Int} (lower : 0 ≤ fee) (upper : fee < 2^63) :
    scale q fee = some fee := by
  have limits := factor_bounds q
  have fixed : factor q = 256 := by omega
  rw [scale_exact q lower upper,fixed]
  omega

theorem sample_floor :
    scale ⟨300,256,256,false⟩ 12 = some 14 ∧
    scale ⟨300,256,256,true⟩ 12 = some 12 ∧
    scale ⟨1024,256,256,true⟩ 12 = some 48 ∧
    scale ⟨512,256,256,false⟩ (2^62) = none := by decide

#print axioms factor_bounds
#print axioms scale_overflow
#print axioms scale_exact
#print axioms loaded_iff
#print axioms privilege
#print axioms sample_floor

end XRPL.LoadCharge
