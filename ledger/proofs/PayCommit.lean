import PayRead

/-! Net accounting on the exact ordered PayOps callbacks. -/
namespace XRPL.PayCommit
open PayOps
open SHAMap (Key)
open StateTable (Base run domain visits)
open Accounting (visit balancesOK clean cap)

variable {b : Base} {src dst : Key} {s d amount fee : Int}

theorem pay_net (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    Accounting.visit 0 (visits b (payTable src dst s d amount fee)
      (domain (pay src dst s d amount fee) [])) = -fee := by
  rw [pay_visits hs hd ne,payEvents,ordered]
  split <;> simp [Accounting.visit,change,Accounting.debit,Accounting.credit,Accounting.held] <;> omega

theorem reset_net (hs : b src = some (.account s)) :
    Accounting.visit 0 (visits b (resetTable src s fee)
      (domain (reset src s fee) [])) = -(min fee s) := by
  rw [reset_visits hs]
  simp [Accounting.visit,change,Accounting.debit,Accounting.credit,Accounting.held]
  omega

def InRange (x : Int) := 0 ≤ x ∧ x ≤ cap

theorem pay_fields (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    let cs := visits b (payTable src dst s d amount fee) (domain (pay src dst s d amount fee) [])
    cs.all clean = true ∧
    (cs.all balancesOK = true ↔ InRange s ∧ InRange d ∧
      InRange (s-fee-amount) ∧ InRange (d+amount)) := by
  rw [pay_visits hs hd ne,payEvents,ordered]
  split <;> simp [change,clean,balancesOK,Accounting.accountOK,InRange,and_assoc,
    and_left_comm,and_comm]

theorem reset_fields (hs : b src = some (.account s)) :
    let cs := visits b (resetTable src s fee) (domain (reset src s fee) [])
    cs.all clean = true ∧ (cs.all balancesOK = true ↔ InRange s ∧ InRange (s-min fee s)) := by
  rw [reset_visits hs]
  simp [change,clean,balancesOK,Accounting.accountOK,InRange]

theorem pay_iff (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    Accounting.accepts (visits b (payTable src dst s d amount fee)
      (domain (pay src dst s d amount fee) [])) fee fee = true ↔
    0 ≤ fee ∧ fee < cap ∧ InRange s ∧ InRange d ∧
      InRange (s-fee-amount) ∧ InRange (d+amount) := by
  obtain ⟨del,fields⟩ := pay_fields (amount := amount) (fee := fee) hs hd ne
  simp [Accounting.accepts,pay_net hs hd ne,del,fields,and_assoc,and_left_comm,and_comm]

theorem reset_iff (hs : b src = some (.account s)) :
    Accounting.accepts (visits b (resetTable src s fee) (domain (reset src s fee) []))
      (min fee s) fee = true ↔ 0 ≤ fee ∧ min fee s < cap ∧ InRange s := by
  obtain ⟨del,fields⟩ := reset_fields (fee := fee) hs
  simp [Accounting.accepts,reset_net hs,del,fields,InRange]
  omega

theorem pay_safe (funds : amount + max reserve fee ≤ s) (amountOK : 0 < amount)
    (feeOK : 0 ≤ fee) (start : InRange s) (endOK : InRange d)
    (budget : s + d ≤ cap) :
    fee < cap ∧ InRange (s-fee-amount) ∧ InRange (d+amount) ∧
    Arithmetic.checkedSub s fee = some (s-fee) ∧
    Arithmetic.checkedSub (s-fee) amount = some (s-fee-amount) ∧
    Arithmetic.checkedAdd d amount = some (d+amount) ∧
    Arithmetic.checkedAdd amount (max reserve fee) = some (amount + max reserve fee) := by
  unfold InRange cap at *
  have a : Arithmetic.fits s := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  have c : Arithmetic.fits (s-fee) := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  have k : Arithmetic.fits d := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  have m : Arithmetic.fits amount := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  rw [Arithmetic.checkedSub_exact a,Arithmetic.checkedSub_exact c,
    Arithmetic.checkedAdd_exact k,Arithmetic.checkedAdd_exact m]
  clear a c k m
  simp only [Arithmetic.expected_some,and_true]
  unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi
  omega

theorem reset_safe (start : InRange s) (feeOK : 0 ≤ fee) :
    InRange (s-min fee s) ∧ 0 ≤ min fee s ∧ min fee s ≤ fee ∧
    Arithmetic.checkedSub s (min fee s) = some (s-min fee s) := by
  unfold InRange cap at *
  have a : Arithmetic.fits s := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  rw [Arithmetic.checkedSub_exact a,Arithmetic.expected_some]
  unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi
  omega

theorem ordinary (fee s : Int) : Accounting.resetFee .ordinary s fee = min fee s := by
  simp [Accounting.resetFee]
  split <;> omega

theorem repeat_reset (src : Key) (s fee : Int) :
    reset src s (min fee s) = reset src s fee ∧
    resetTable src s (min fee s) = resetTable src s fee ∧
    resetEvents src s (min fee s) = resetEvents src s fee := by
  have eq : min (min fee s) s = min fee s := by omega
  simp [reset,resetTable,resetEvents,eq]

end XRPL.PayCommit
