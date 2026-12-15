import LoanSchedule

/-! Decoded STNumber observations for a single pair of loan images.
    Numeric subtraction and the scaled tolerance are explicit inputs. -/
namespace XRPL.LoanValues
open FieldPolicy (read)
open LoanSchedule (remaining due scale)
open FixedTable (sfLoanServiceFee sfLatePaymentFee sfClosePaymentFee)
open AmountWalk (Tree)

def sfPrincipalOutstanding : Nat := 9*65536 + 13
def sfTotalValueOutstanding : Nat := 9*65536 + 15
def sfPeriodicPayment : Nat := 9*65536 + 16
def sfManagementFeeOutstanding : Nat := 9*65536 + 17

structure Numbers where
  decode : Nat → Int := Int.ofNat
  subtract : Int → Int → Int := fun a b => a - b
  quantum : Int → Nat := fun _ => 1

inductive Asset where
  | xrp | mpt | iou
  deriving DecidableEq

def integral : Asset → Bool | .iou => false | _ => true

structure Debt where
  total : Int
  principal : Int
  management : Int

def num (obs : Numbers) (t : Tree) (k : Nat) := ((read t k).map obs.decode).getD 0

def debt (obs : Numbers) (t : Tree) : Debt :=
  ⟨num obs t sfTotalValueOutstanding, num obs t sfPrincipalOutstanding,
   num obs t sfManagementFeeOutstanding⟩

def periodic (obs : Numbers) (t : Tree) := num obs t sfPeriodicPayment
def fees (obs : Numbers) (t : Tree) :=
  [num obs t sfLoanServiceFee,num obs t sfLatePaymentFee,num obs t sfClosePaymentFee]

def nonnegative (obs : Numbers) (t : Tree) :=
  let d := debt obs t
  fees obs t ++ [d.principal,d.total,d.management]

def clear (d : Debt) := d.total == 0 && d.principal == 0 && d.management == 0

def Clear (d : Debt) := d.total = 0 ∧ d.principal = 0 ∧ d.management = 0

def Covered (d : Debt) := 0 ≤ d.principal ∧ 0 ≤ d.total ∧ 0 ≤ d.management

def settled (obs : Numbers) (t : Tree) :=
  if remaining t == 0 && !clear (debt obs t) then false
  else if remaining t != 0 && clear (debt obs t) then false
  else true

def signs (obs : Numbers) (t : Tree) :=
  if (nonnegative obs t).any (fun v => decide (v < 0)) then false
  else if periodic obs t ≤ 0 then false
  else true

structure Sound (obs : Numbers) (t : Tree) : Prop where
  paid : remaining t = 0 ↔ Clear (debt obs t)
  service : 0 ≤ num obs t sfLoanServiceFee
  late : 0 ≤ num obs t sfLatePaymentFee
  close : 0 ≤ num obs t sfClosePaymentFee
  debtOK : Covered (debt obs t)
  periodicOK : 0 < periodic obs t

def interest (obs : Numbers) (d : Debt) :=
  obs.subtract (obs.subtract d.total d.principal) d.management

def allowance (obs : Numbers) (t : Tree) (asset : Asset) : Nat :=
  if integral asset then 0 else obs.quantum (scale t)

def interestOK (obs : Numbers) (t : Tree) (asset : Asset) :=
  if interest obs (debt obs t) < -(allowance obs t asset : Int) then false else true

def Margin (obs : Numbers) (t : Tree) (asset : Asset) :=
  -(allowance obs t asset : Int) ≤ interest obs (debt obs t)

def ExactAt (obs : Numbers) (t : Tree) :=
  let d := debt obs t
  interest obs d = d.total - d.principal - d.management

def balanceStep (a b : Debt) :=
  if b.principal > a.principal then false
  else if b.total > a.total then false
  else if b.principal == a.principal && b.total == a.total then false
  else true

def Reduced (a b : Debt) :=
  b.principal ≤ a.principal ∧ b.total ≤ a.total ∧
    (b.principal < a.principal ∨ b.total < a.total)

variable {obs : Numbers} {t : Tree} {a b : Debt} {asset : Asset}

theorem clear_iff : clear a = true ↔ Clear a := by simp [clear,Clear,and_assoc]

theorem settled_iff : settled obs t = true ↔ (remaining t = 0 ↔ Clear (debt obs t)) := by
  rw [← clear_iff]
  unfold settled
  by_cases h : remaining t = 0 <;> cases clear (debt obs t) <;> simp [h]

theorem signs_iff : signs obs t = true ↔
    0 ≤ num obs t sfLoanServiceFee ∧ 0 ≤ num obs t sfLatePaymentFee ∧
    0 ≤ num obs t sfClosePaymentFee ∧ Covered (debt obs t) ∧ 0 < periodic obs t := by
  simp [signs,nonnegative,fees,Covered,and_assoc]

theorem sound_iff :
    (settled obs t = true ∧ signs obs t = true) ↔ Sound obs t := by
  rw [settled_iff,signs_iff]
  exact ⟨fun ⟨p,s,l,c,d,f⟩ => ⟨p,s,l,c,d,f⟩,
    fun h => ⟨h.paid,h.service,h.late,h.close,h.debtOK,h.periodicOK⟩⟩

theorem positive_iff (h : Sound obs t) :
    remaining t ≠ 0 ↔ 0 < (debt obs t).principal + (debt obs t).total +
      (debt obs t).management := by
  obtain ⟨a,b,c⟩ := h.debtOK
  rw [Ne,h.paid,Clear]
  omega

theorem zero_total (h : Sound obs t) (stop : remaining t = 0) :
    (debt obs t).total = 0 ∧ (debt obs t).principal = 0 ∧
      (debt obs t).management = 0 ∧ 0 < periodic obs t := by
  obtain ⟨a,b,c⟩ := h.paid.mp stop
  exact ⟨a,b,c,h.periodicOK⟩

theorem interest_iff : interestOK obs t asset = true ↔ Margin obs t asset := by
  simp [interestOK,Margin]

theorem integral_iff : integral asset = true ↔ asset = .xrp ∨ asset = .mpt := by
  cases asset <;> simp [integral]

theorem strict (i : integral asset = true) :
    Margin obs t asset ↔ 0 ≤ interest obs (debt obs t) := by
  simp [Margin,allowance,i]

theorem nonintegral :
    Margin obs t .iou ↔ -(obs.quantum (scale t) : Int) ≤ interest obs (debt obs t) := by
  rfl

theorem exact_margin (exactSub : ExactAt obs t) :
    Margin obs t asset ↔
      (debt obs t).principal + (debt obs t).management ≤
        (debt obs t).total + (allowance obs t asset : Int) := by
  unfold ExactAt at exactSub
  unfold Margin
  omega

theorem integral_cover (exactSub : ExactAt obs t) (i : integral asset = true)
    (h : Margin obs t asset) :
    (debt obs t).principal + (debt obs t).management ≤ (debt obs t).total := by
  simpa [allowance,i] using (exact_margin exactSub).mp h

theorem error_bound (h : Margin obs t asset) (e : Nat)
    (rounded : interest obs (debt obs t) ≤
      (debt obs t).total - (debt obs t).principal - (debt obs t).management + (e : Int)) :
    (debt obs t).principal + (debt obs t).management ≤
      (debt obs t).total + (allowance obs t asset : Int) + (e : Int) := by
  unfold Margin at h
  omega

theorem balance_iff : balanceStep a b = true ↔ Reduced a b := by
  unfold balanceStep Reduced
  simp only [Bool.and_eq_true,beq_iff_eq]
  repeat' first | split | (simp; omega)

theorem progress (h : Reduced a b) : b.total + b.principal < a.total + a.principal := by
  unfold Reduced at h
  omega

theorem principal_same (h : Reduced a b) (same : b.principal = a.principal) :
    b.total < a.total := by
  have := progress h
  omega

end XRPL.LoanValues
