import PaymentDisposition

namespace XRPL.PaymentClaim
open InvariantDispatch InvariantFallback PaymentDisposition
open ResetSafety (reset policy charge ready consume balance field)
variable {c : Context} {z : PaymentApply.Result} {b : Candidate} {k : Int}

def Simple (k : Int) := 100 ≤ k ∧ special k = false ∧ k ≠ 147

theorem codes : Simple 101 ∧ Simple 128 ∧ Simple 144 := by
  unfold Simple
  decide

theorem exclusion (ok : Simple z.code) (bound : c.changes ≤ 5200)
    (no : z.threw = false) (drop : c.failHard = true ∨ c.retry = true) :
    resolve c z = .exclude z.code := by
  rw [normal no]
  have h : (entry c z.code).canApply = false ∧ (entry c z.code).code = z.code := by
    have ne : z.code ≠ 0 := by have := ok.1;omega
    cases a : c.failHard <;> cases b : c.retry <;>
      simp [entry,enter,show ¬c.changes > 5200 from by omega,a,b,ok.1,ok.2.1,ne] <;>
      simp_all
  simp [run,h.1,h.2]

theorem eligible (ok : Simple k) (bound : c.changes ≤ 5200)
    (can : (entry c k).canApply = true) :
    c.failHard = false ∧ c.retry = false ∧ ready c.payer = true ∧
    consume c.payer.cleanup c.payer.proxy = 0 ∧ (entry c k).code = k ∧
    (entry c k).fee = charge c.payer c.fee := by
  have ne : k ≠ 0 := by have := ok.1;omega
  have flags : c.failHard = false ∧ c.retry = false := by
    cases a : c.failHard <;> cases b : c.retry <;>
      simp [entry,enter,show ¬c.changes > 5200 from by omega,a,b,ok.1,ok.2.1,ne] at can ⊢
  have step : entry c k = persist k (ResetSafety.observed c.payer c.fee c.config.tests) :=
    by simp [entry,enter,show ¬c.changes > 5200 from by omega,flags.1,flags.2,ok.1]
  rw [step] at can ⊢
  obtain ⟨yes,used⟩ := (ResetSafety.persist_iff _ _ _ _ ok.1).mp can
  simp [persist,ResetSafety.observed,ResetSafety.reset_eq,yes,used,flags.1,flags.2]

theorem claim (bad : ¬PaymentApply.Accepted z) (post : resolve c z = .applied b) :
    100 ≤ b.code ∧ ready c.payer = true ∧ consume c.payer.cleanup c.payer.proxy = 0 ∧
    b.fee = charge c.payer c.fee ∧ (reset c.payer c.fee).write =
      some (field c.payer (balance c.payer - b.fee)) := by
  have ne : b.code ≠ 0 := fun eq => bad (payment post eq).1
  have tec : 100 ≤ b.code := by
    obtain ⟨_,_,h,_⟩ := PaymentDisposition.certified post
    exact h.resolve_left ne
  rw [normal (not_thrown post)] at post
  exact ⟨tec,ResetSafety.route_claim z.code c.fee c.changes c.failHard c.retry
    c.payer c.config b post tec⟩

theorem replacement {r : Reset} (low : r.result < 100)
    (tec : 100 ≤ (resetToFeeClaim 147 r).code) : (resetToFeeClaim 147 r).code = 147 := by
  by_cases h : r.result = 0
  · simp only [resetToFeeClaim,h,ne_eq,not_true_eq_false,if_false] at tec ⊢
    split <;> omega
  rw [failed_reset _ _ h] at tec
  exact (Int.not_le.mpr low tec).elim

theorem classification (ok : Simple z.code) (bound : c.changes ≤ 5200)
    (post : resolve c z = .applied b) :
    c.failHard = false ∧ c.retry = false ∧
      (b.code = z.code ∨ b.code = 147 ∨ b.code = 145) := by
  have bad : ¬PaymentApply.Accepted z := by
    intro h
    have := ok.1
    exact (by omega : z.code ≠ 0) h.2
  have tec := (claim bad post).1
  rw [normal (not_thrown post)] at post
  have flags := eligible ok bound (applied_iff.mp post).1
  refine ⟨flags.1,flags.2.1,?_⟩
  rcases (applied_iff.mp post).2.2.2.2 with a|a
  · rw [a.2] at tec ⊢
    unfold checked firstPass at tec ⊢
    dsimp only at tec ⊢
    split
    next h =>
      rw [if_pos h] at tec
      exact .inr (.inl (replacement (ResetSafety.safe _ _ _ _).1 tec))
    next h =>
      left
      dsimp only
      rw [flags.2.2.2.2.1] at h ⊢
      unfold check at h ⊢
      split
      · rfl
      next u =>
        have ne : z.code ≠ -182 := by have := ok.1;omega
        rw [if_neg u,failCode,if_neg (not_or_intro ok.2.2 ne)] at h
        contradiction
  exact .inr (.inr (a.2.2.2 ▸ a.2.1))

theorem fee_only (bad : ¬PaymentApply.Accepted z) (post : resolve c z = .applied b)
    (pol : Accounting.policyOK (policy c.payer)) (lo : 0 ≤ balance c.payer)
    (hi : balance c.payer ≤ Accounting.cap) (nz : 0 ≤ c.fee) (limit : c.fee < Accounting.cap) :
    ∃ v, (reset c.payer c.fee).write = some v ∧ balance c.payer - v.getD 0 = b.fee ∧
      Accounting.accepts [Accounting.change (ResetSafety.record c.payer c.payer.amount)
        (ResetSafety.record c.payer v)] b.fee c.fee = true := by
  have tec := (claim bad post).1
  rw [normal (not_thrown post)] at post
  exact ResetSafety.claim_accounted z.code c.fee c.changes c.failHard c.retry c.payer
    c.config b post tec pol lo hi nz limit

end XRPL.PaymentClaim
