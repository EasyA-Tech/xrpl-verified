import StrandReverse

/-! Exact loop unwind and forward agreement on every non-limiting step. -/
namespace XRPL.StrandForward
open Strand StrandReverse

variable {cfg : Config} {s z : State} {f : Observe} {n i budget : Nat}
  {maximum : Option Nat}

theorem forward_ok : (forwardStep f s i budget).reason = none ↔
    let z := invoke f s i .forward budget
    z.reason = none ∧ z.amount.get ≠ 0 ∧ z.amount.pay = budget := by
  simp only [forwardStep,require_ok,beq_iff_eq]

theorem same (ok : (forwardStep f s i budget).reason = none) :
    forwardStep f s i budget = invoke f s i .forward budget := require_same ok

theorem descend_stop (bad : (reverseStep cfg f maximum s i budget).reason ≠ none) :
    descend cfg f maximum (i+1) s budget = reverseStep cfg f maximum s i budget := by
  simp [descend,bad]

theorem ascend_stop (bad : (forwardStep f s i budget).reason ≠ none) :
    ascend f (n+1) s i budget = forwardStep f s i budget := by simp [ascend,bad]

theorem down : (descend cfg f maximum (i+1) s budget).reason = none ↔
    let z := reverseStep cfg f maximum s i budget
    z.reason = none ∧ (descend cfg f maximum i z z.amount.pay).reason = none := by
  by_cases h : (reverseStep cfg f maximum s i budget).reason = none
  · simp [descend,h]
  · simp [descend_stop h,h]

theorem up : (ascend f (n+1) s i budget).reason = none ↔
    let z := forwardStep f s i budget
    z.reason = none ∧ (ascend f n z (i+1) z.amount.get).reason = none := by
  by_cases h : (forwardStep f s i budget).reason = none
  · simp [ascend,h]
  · simp [ascend_stop h,h]

theorem descending (ok : (reverseStep cfg f maximum s i budget).reason = none) :
    let z := reverseStep cfg f maximum s i budget
    descend cfg f maximum (i+1) s budget = descend cfg f maximum i z z.amount.pay := by
  simp [descend,ok]

theorem ascending (ok : (forwardStep f s i budget).reason = none) :
    let z := forwardStep f s i budget
    ascend f (n+1) s i budget = ascend f n z (i+1) z.amount.get := by
  simp [ascend,ok]

theorem resume_live (ok : (resume f n s).reason = none) : s.reason = none := by
  cases h : s.reason with
  | none => rfl
  | some e => simp [resume,h] at ok

theorem kept (ok : s.reason = none) (all : s.limit = none) :
    resume f n s = s := by simp [resume,ok,all]

theorem resumed (ok : s.reason = none) (lim : s.limit = some (i,budget)) :
    resume f n s = ascend f (n - (i+1)) s (i+1) budget := by simp [resume,ok,lim]

theorem advance (ok : (ascend f n s i budget).reason = none) :
    let t := ascend f n s i budget
    t.limit = s.limit ∧ t.trace.length = s.trace.length + n ∧
    ∀ j, j < n → ∃ req, t.trace[s.trace.length + j]? = some req ∧
      req.index = i + j ∧ req.dir = .forward ∧
      (f req).amount.pay = req.amount ∧ (f req).amount.get ≠ 0 := by
  induction n generalizing s i budget with
  | zero => simp [ascend]
  | succ n ih =>
    obtain ⟨live,next⟩ := up.mp ok
    rw [ascending live]
    obtain ⟨limit,len,calls⟩ := ih next
    have here := same live
    rw [here] at limit len calls ⊢
    let req := ask s i .forward budget
    let z := invoke f s i .forward budget
    have size : z.trace.length = s.trace.length + 1 := by simp [z,invoke]
    change _ = z.trace.length + n at len
    rw [size] at len
    refine ⟨limit,by rw [len];omega,?_⟩
    intro j small
    cases j with
    | succ j =>
      obtain ⟨u,h,loc,d,paid,get⟩ := calls j (by omega)
      have offset : s.trace.length + (j+1) = z.trace.length + j := by omega
      rw [offset]
      exact ⟨u,h,by omega,d,paid,get⟩
    | zero =>
      have before (n : Nat) (s : State) (i budget : Nat) :
          s.trace <+: (ascend f n s i budget).trace := by
        induction n generalizing s i budget with
        | zero => exact ⟨[],List.append_nil _⟩
        | succ n more =>
          have head : s.trace <+: (forwardStep f s i budget).trace := by
            simp only [forwardStep,require]
            (repeat' split) <;> exact ⟨[ask s i .forward budget],rfl⟩
          rw [ascend]
          split
          · exact head
          · exact head.trans (more _ _ _)
      have mem : z.trace[s.trace.length]? = some req := by
        simp [z,invoke,req,List.getElem?_append_right]
      obtain ⟨_,positive,equal⟩ := forward_ok.mp live
      have pref := before n z (i+1) z.amount.get
      obtain ⟨tail,eq⟩ := pref
      refine ⟨req,?_,rfl,rfl,equal,positive⟩
      change (ascend f n z (i+1) z.amount.get).trace[s.trace.length]? = some req
      rw [← eq,List.getElem?_append_left (by omega)]
      exact mem

theorem valid_stop (invalid : (invoke f s i .valid budget).valid = false) :
    verify f (n+1) s i budget = invoke f s i .valid budget := by simp [verify,invalid]

theorem valid_error (bad : (invoke f s i .valid budget).reason ≠ none) :
    verify f (n+1) s i budget = invoke f s i .valid budget := by simp [verify,bad]

end XRPL.StrandForward
