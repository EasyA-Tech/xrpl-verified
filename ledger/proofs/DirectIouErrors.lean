import DirectIouRun

/-! The only checked arithmetic failures reachable with positive transfer
    rates are overflows. The iff rules localize each possible error site. -/
namespace XRPL.DirectIouErrors
open DirectIou DirectIouRun
open IouAmount (Config Error Amount add sub mulRatio lt)
open IouAmountLaw (make_no_div division_iff)

variable {cfg : Config} {c : Context} {f : Facts} {old : Cache}
  {k n : Amount} {d : Bool} {e : Error} {q : Nat × Nat}

theorem quote_error : quoted cfg q d k n = .error e ↔
    mulRatio cfg n one q.2 true = .error e ∨ ∃ x, mulRatio cfg n one q.2 true = .ok x ∧
      (mulRatio cfg (if lt k x then k else x) q.1 one true = .error e ∨
       ∃ p, mulRatio cfg (if lt k x then k else x) q.1 one true = .ok p ∧
          lt k x = true ∧ mulRatio cfg k q.2 one false = .error e) := by
  rw [quoted,bind_error]
  apply or_congr_right
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  cases h : lt k x <;> simp [h,bind_error,Pure.pure,Except.pure]

theorem offer_error : offered cfg q d k n = .error e ↔
    mulRatio cfg n one q.1 false = .error e ∨ ∃ x, mulRatio cfg n one q.1 false = .ok x ∧
      ((lt k x = true ∧ (mulRatio cfg k q.1 one true = .error e ∨
       ∃ p, mulRatio cfg k q.1 one true = .ok p ∧ mulRatio cfg k q.2 one false = .error e)) ∨
       (lt k x = false ∧ mulRatio cfg x q.2 one false = .error e)) := by
  rw [offered,bind_error]
  apply or_congr_right
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  cases h : lt k x <;> simp [h,bind_error,Pure.pure,Except.pure]

theorem add_ok (x y : Amount) (cfg : Config) : add cfg x y ≠ .error .division := by
  rw [add]
  (repeat' split) <;> first | exact make_no_div cfg | intro no;contradiction

theorem max_ok : maxFlow cfg c f n ≠ .error .division := by
  rw [Ne,DirectIouQuality.blocked]
  exact fun h => add_ok _ _ cfg h.2.2

theorem adjust_ok {next : Cache} : adjust cfg old next ≠ .error .division := by
  rw [Ne,DirectIouCache.failure]
  exact fun h => add_ok _ _ cfg h.2

theorem quote_div : quoted cfg q d k n = .error .division ↔ q.2 = 0 := by
  simp [quote_error,division_iff,show one ≠ 0 by decide]

theorem offer_div : offered cfg q d k n = .error .division ↔ q.1 = 0 := by
  simp [offer_error,division_iff,show one ≠ 0 by decide]

theorem reverse_overflow (ok : 0 < f.rate) (h : reverse cfg c f n = .error e) :
    e = .overflow := by
  cases e with
  | overflow => rfl
  | division =>
    rcases reverse_exception.mp h with d|⟨m,t,_,_,v⟩
    · exact (max_ok d).elim
    exact (Nat.ne_of_gt (DirectIouQuality.positive ok).2 (quote_div.mp v)).elim

theorem forward_overflow (ok : 0 < f.rate) (h : forward cfg c f old n = .error e) :
    e = .overflow := by
  cases e with
  | overflow => rfl
  | division =>
    rcases forward_exception.mp h with d|⟨m,t,_,_,v|⟨_,_,v⟩⟩
    · exact (max_ok d).elim
    · exact (Nat.ne_of_gt (DirectIouQuality.positive ok).1 (offer_div.mp v)).elim
    exact (adjust_ok v).elim

theorem validation_overflow (ok : 0 < f.rate)
    (h : validate cfg c f (some old) n = .error e) : e = .overflow :=
  forward_overflow ok (check_exception.mp h)

end XRPL.DirectIouErrors
