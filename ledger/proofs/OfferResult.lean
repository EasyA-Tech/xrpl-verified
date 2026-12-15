import OfferDecision

/-! The reason for declining a remainder determines which sandbox is
    selected. A selected sandbox is still subject to outer rollback. -/
namespace XRPL.OfferResult
open OfferDecision
open OfferCreate (flag Packet)
open Activation (Rules)

def Reached (r : Rules) (x : Packet) (f : Facts) (close : Nat) (cancel : Int) :=
  expired x close = false ∧ cancel = 0 ∧ (initial r x f).stopped = false

variable {r : Rules} {x : Packet} {f : Facts} {close : Nat} {cancel : Int}

theorem reached (h : Reached r x f close cancel) :
    apply r x f close cancel = outcome r x f := by simp [apply,h.1,h.2.1,h.2.2]

theorem failed (h : Reached r x f close cancel) (bad : f.flow.code ≠ 0) :
    apply r x f close cancel =
      stop (if f.flow.code = 105 ∧ f.openLedger then -395 else f.flow.code) := by
  rw [reached h,outcome]
  split <;> simp [bad]

theorem filled (h : Reached r x f close cancel) (code : f.flow.code = 0)
    (p : f.flow.pays.negative = false) (g : f.flow.gets.negative = false)
    (zero : f.flow.pays.mantissa = 0 ∨ f.flow.gets.mantissa = 0) :
    apply r x f close cancel = stop 0 := by
  rw [reached h]
  simp [outcome,code,p,g,zero]

theorem rest (h : Reached r x f close cancel) (ok : Positive f) :
    apply r x f close cancel = remainder r x f := (reached h).trans (positive ok)

theorem fok (h : Reached r x f close cancel) (ok : Positive f)
    (set : flag x 0x40000 = true) : apply r x f close cancel = kill := by
  rw [rest h ok,remainder,if_pos set]

theorem ioc (h : Reached r x f close cancel) (ok : Positive f)
    (off : flag x 0x40000 = false)
    (limitedCase : flag x 0x20000 = true ∨ blocked r x f = true) :
    apply r x f close cancel = if crossed r x f then stop 0 else kill := by
  rw [rest h ok]
  rcases limitedCase with a | a <;> simp [remainder,off,a,limited]

theorem insufficient (h : Reached r x f close cancel) (ok : Positive f)
    (off : flag x 0x40000 = false) (normal : flag x 0x20000 = false)
    (clear : blocked r x f = false) (existsNow : f.creator = true)
    (short : f.preFee < f.reserve) :
    apply r x f close cancel = stop (if crossed r x f then 0 else 123) := by
  rw [rest h ok]
  simp [remainder,off,normal,clear,existsNow,short]

theorem no_rest (h : flag x 0x40000 = true ∨ flag x 0x20000 = true ∨
    blocked r x f = true) : (apply r x f close cancel).place = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨_,_,_,_,a,b,c,_⟩ := place_iff.mp pass
  simp [a,b,c] at h

theorem success_primary (pass : (apply r x f close cancel).code = 0) :
    (apply r x f close cancel).primary = true := by
  have dirs : (directories x f).primary = true := by
    unfold directories
    (repeat' split) <;> rfl
  have limitedOK (b : Bool) : (limited b).code = 0 → (limited b).primary = true := by
    cases b <;> decide
  have rem : (remainder r x f).code = 0 → (remainder r x f).primary = true := by
    unfold remainder
    (repeat' split) <;> first | exact limitedOK _ | exact fun _ => dirs | decide
  revert pass
  unfold apply outcome
  (repeat' split) <;> first | exact rem | exact fun _ => rfl


end XRPL.OfferResult
