import DirectIouCache
import DirectIouQuote

/-! Bidirectional specifications for reverse, forward and diagnostic calls.
    A success here includes a dry cache with no send. -/
namespace XRPL.DirectIouRun
open DirectIou DirectIouQuote
open IouAmount (Config Error Amount signum lt mulRatio)
open DirectIouCache (Replaced Clamped)

variable {cfg : Config} {c : Context} {f : Facts} {old : Cache}
  {k n : Amount} {z : Result} {d b : Bool} {e : Error}

theorem bind_ok {α β : Type} {x : Except Error α} {g : α → Except Error β} {v : β} :
    (x >>= g) = .ok v ↔ ∃ u, x = .ok u ∧ g u = .ok v := by
  cases x <;> simp [Bind.bind,Except.bind]

theorem bind_error {α β : Type} {x : Except Error α} {g : α → Except Error β} :
    (x >>= g) = .error e ↔ x = .error e ∨ ∃ u, x = .ok u ∧ g u = .error e := by
  cases x <;> simp [Bind.bind,Except.bind]

theorem from_ok {α β : Type} {g : α → Except Error β} (x : α) :
    (Except.ok x >>= g) = g x := rfl

theorem start (h : maxFlow cfg c f n = .ok (k,d)) :
    reverse cfg c f n = .ok z ↔
      (signum k ≤ 0 ∧ z = dry c d) ∨ (0 < signum k ∧
        ∃ a, Reverse cfg (qualities c f d false) d k n a ∧ z = send c a) := by
  by_cases dry' : signum k ≤ 0
  · simp [reverse,h,dry',Int.not_lt.mpr dry',Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact eq_comm
  simp only [reverse,h,from_ok,dry',if_false,Pure.pure,Except.pure,Int.not_le.mp dry',false_and,false_or,true_and]
  simp only [bind_ok,Except.ok.injEq,reverse_iff,Int.not_le.mp dry',false_and,false_or,true_and]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem visit : propagate cfg c f (k,d) old n = .ok z ↔
    (signum k ≤ 0 ∧ z = dry c d) ∨ (0 < signum k ∧
      ∃ a u, Forward cfg (qualities c f d true) d k n a ∧
        adjust cfg old a = .ok u ∧ z = send c u) := by
  by_cases dry' : signum k ≤ 0
  · simp [propagate,dry',Int.not_lt.mpr dry',Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact eq_comm
  simp only [propagate,from_ok,dry',if_false,Pure.pure,Except.pure]
  simp only [bind_ok,Except.ok.injEq,forward_iff,Int.not_le.mp dry',false_and,false_or,true_and]
  exact ⟨fun ⟨a,u,v,h,r⟩ => ⟨a,v,u,h,r.symm⟩,fun ⟨a,v,u,h,r⟩ => ⟨a,u,v,h,r.symm⟩⟩

theorem proceed (h : maxFlow cfg c f old.moved = .ok (k,d)) :
    forward cfg c f old n = propagate cfg c f (k,d) old n := by
  simp only [forward,h,Bind.bind,Except.bind]

theorem end_step (h : maxFlow cfg c f old.moved = .ok (k,d)) :
    forward cfg c f old n = .ok z ↔
    (signum k ≤ 0 ∧ z = dry c d) ∨ (0 < signum k ∧
      ∃ a u, Forward cfg (qualities c f d true) d k n a ∧
       ((Replaced cfg old a ∧ u = a) ∨ (Clamped cfg old a ∧ u = clamp old a)) ∧
       z = send c u) := by
  simp only [proceed h,visit,DirectIouCache.update]

theorem diagnostic (h : maxFlow cfg c f old.moved = .ok (k,d)) :
    validate cfg c f (some old) n = .ok (b,some z) ↔
    forward cfg c f old n = .ok z ∧ b = valid k old z.cache := by
  rw [proceed h]
  cases value : propagate cfg c f (k,d) old n <;>
    simp [validate,h,value,Bind.bind,Except.bind,Pure.pure,Except.pure]
  next a => exact ⟨fun ⟨h,eq⟩ => ⟨eq,eq ▸ h.symm⟩,fun ⟨eq,h⟩ => ⟨eq ▸ h.symm,eq⟩⟩

theorem agreement : valid k old z.cache = true ↔ lt k z.cache.moved = false ∧
    StepNear.checkNear old.pay z.cache.pay = true ∧ StepNear.checkNear old.get z.cache.get = true := by
  simp [valid,and_assoc]

theorem check_exception : validate cfg c f (some old) n = .error e ↔
    forward cfg c f old n = .error e := by
  simp only [validate,forward,bind_error,Pure.pure,Except.pure,
    reduceCtorEq,and_false,exists_false,or_false]

theorem reverse_exception : reverse cfg c f n = .error e ↔
    maxFlow cfg c f n = .error e ∨ ∃ k d, maxFlow cfg c f n = .ok (k,d) ∧
      0 < signum k ∧ quoted cfg (qualities c f d false) d k n = .error e := by
  rw [reverse,bind_error,Prod.exists]
  apply or_congr_right
  apply exists_congr
  intro m
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  by_cases cap : signum m ≤ 0
  · simp [cap,Int.not_lt.mpr cap,Pure.pure,Except.pure]
  simp only [cap,if_false,Pure.pure,Except.pure,from_ok]
  simp [Int.not_le.mp cap,bind_error]

theorem forward_exception : forward cfg c f old n = .error e ↔
    maxFlow cfg c f old.moved = .error e ∨ ∃ k d, maxFlow cfg c f old.moved = .ok (k,d) ∧
    0 < signum k ∧
      (offered cfg (qualities c f d true) d k n = .error e ∨
      ∃ a, offered cfg (qualities c f d true) d k n = .ok a ∧ adjust cfg old a = .error e) := by
  simp only [forward,bind_error,Prod.exists]
  apply or_congr_right
  apply exists_congr
  intro m
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  by_cases cap : signum m ≤ 0
  · simp [propagate,cap,Int.not_lt.mpr cap,Pure.pure,Except.pure]
  simp only [propagate,cap,if_false,Pure.pure,Except.pure,from_ok]
  simp only [Int.not_le.mp cap,true_and,bind_error,reduceCtorEq,and_false,exists_false,or_false]

end XRPL.DirectIouRun
