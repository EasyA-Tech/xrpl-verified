import FlowRound
import OfferRate

/-! Projected AMMHelpers.h relative distance on rate words, with the
exact-rational specialization distinguished from rounded Number arithmetic. -/
namespace XRPL.StrandSelectPrice
open OfferQuality (biased mantissa)
open FlowRound (Context Quote price target)
open StrandSelectLimit (single)

def scaled (q : Nat) := mantissa q * 10^(biased q)

def Valid (q : Nat) : Prop := 10^15 ≤ mantissa q ∧ mantissa q < 10^16 ∧ biased q < 256

/-- Number division and comparison result on the more expensive rate
followed by the less expensive rate. -/
def within (test : Nat → Nat → Bool) (actual limit : Nat) : Bool :=
  actual == limit || test (max actual limit) (min actual limit)

def strict (high low : Nat) : Bool :=
  decide (10^7 * (scaled high - scaled low) < scaled high)

variable {a b : Nat} {c : Context} {q : Quote}

theorem valid_encoded {x : OfferRate.Raw} (ok : OfferRate.Normal x) :
    Valid (OfferRate.encode x) := by
  have word := OfferQuality.unpack (OfferRate.digit_bound ok) (x.e+100).toNat
  rw [Valid,OfferRate.encode,word.1,word.2]
  unfold OfferRate.Normal at ok
  omega

theorem increasing (x : Valid a) (y : Valid b) (ab : a < b) : scaled a < scaled b := by
  have l := OfferQuality.split a
  have h := OfferQuality.split b
  unfold OfferQuality.pack at l h
  unfold Valid at x y
  unfold scaled
  by_cases eq : biased a = biased b
  · rw [eq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  have lt : biased a + 1 ≤ biased b := by omega
  calc
    _ < 10^16 * 10^(biased a) := Nat.mul_lt_mul_of_pos_right x.2.1 (Nat.pow_pos (by decide))
    _ = 10^15 * 10^(biased a + 1) := by
      rw [Nat.pow_succ 10 (biased a),← Nat.mul_assoc,Nat.mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul y.1 (Nat.pow_le_pow_right (by decide) lt)

theorem worse (lt : b < a) (test : Nat → Nat → Bool) :
    within test a b = test a b := by
  simp [within,Nat.max_eq_left (Nat.le_of_lt lt),Nat.min_eq_right (Nat.le_of_lt lt),
    Ne.symm (Nat.ne_of_lt lt)]

theorem target_eq (c : Context) :
    target c = single c.cfg.v2 true c.market.curve c.active c.remaining c.cfg.terms.limit := rfl

theorem projected (limit : c.cfg.terms.limit = some b) (lt : b < q.quality)
    {test : Nat → Nat → Bool} (obs : q.near = within test q.quality b) :
    price c q = true ↔ target c < c.remaining ∧ test q.quality b = true := by
  rw [FlowRound.price_iff limit,obs,worse lt]
  have := FlowRound.limited c
  cases test q.quality b <;> simp <;> omega

theorem exact (limit : c.cfg.terms.limit = some b)
    (obs : q.near = within strict q.quality b) :
    price c q = true ↔ q.quality ≤ b ∨
      (target c < c.remaining ∧ 10^7 * (scaled q.quality - scaled b) < scaled q.quality) := by
  by_cases h : b < q.quality
  · rw [projected limit h obs,strict,decide_eq_true_eq]
    omega
  rw [FlowRound.price_iff limit]
  omega

theorem reduced (limit : c.cfg.terms.limit = some b) (worseRate : b < q.quality)
    (accept : price c q = true) :
    ∃ i curve t, c.active = [i] ∧ c.market.curve i = some curve ∧
      curve.constant = false ∧ curve.projected b = some t ∧
      curve.within (StrandSelectLimit.convert c.cfg.v2 true t) c.remaining = false ∧
      StrandSelectLimit.convert c.cfg.v2 true t < c.remaining ∧ q.near = true := by
  obtain ⟨changed,close⟩ := ((FlowRound.price_iff limit).mp accept).resolve_left
    (Nat.not_le.mpr worseRate)
  rw [target_eq] at changed
  obtain ⟨i,k,one,bound,small⟩ := StrandSelectLimit.single_changed changed
  rw [limit,Option.some.injEq] at bound
  subst k
  obtain ⟨curve,t,h,e,p,d,l⟩ := StrandSelectLimit.reduced_iff.mp small
  exact ⟨i,curve,t,one,h,e,p,d,l,close⟩

theorem no_slack (multi : 1 < c.active.length) (limit : c.cfg.terms.limit = some b) :
    price c q = true ↔ q.quality ≤ b := by
  rw [FlowRound.price_iff limit]
  have equal : target c = c.remaining := by
    unfold target
    split
    next i k hi _ => simp [hi] at multi
    rfl
  simp [equal]

end XRPL.StrandSelectPrice
