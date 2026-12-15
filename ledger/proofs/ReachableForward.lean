import ReachableReverse

/-! Capped inputs at every forward request, including an invocation
whose reply forces early exit. The proof uses the actual saved limit. -/
namespace XRPL.ReachableForward
open Strand StrandReverse StrandForward StrandBound StrandPath
open Reachable (Local Produced Capped Tail Trace)
open BookStep (Amounts)

variable {cfg : Config} {f : Observe} {s : State} {i j n size target budget : Nat}
    {maximum : Option Nat} {steps : List Cache}

theorem prior (tail : Tail f s.steps i size budget target) (inside : i < size) :
    Capped f (ask s i .forward budget) := by
  obtain ⟨a,h,produced,cap,_⟩ := Reachable.first tail inside
  exact ⟨a,Reachable.available h _,produced,cap⟩

theorem advance (c : Local cfg f) (inside : i < size) (len : s.steps.length = size)
    (tail : Tail f s.steps i size budget target)
    (ok : (forwardStep f s i budget).reason = none) :
    let z := forwardStep f s i budget
    Change s z i ∧ Tail f z.steps (i+1) size z.amount.get target ∧
    (i+1 = size → z.amount.get ≤ target) := by
  obtain ⟨a,h,origin,cap,rest⟩ := Reachable.first tail inside
  obtain ⟨live,_,_⟩ := forward_ok.mp ok
  have hit := changed c.stored (by decide : Dir.forward ≠ .valid)
    (by omega : i < s.steps.length) live
  have small := c.forward (ask s i .forward budget) rfl a
    (Reachable.available h _) origin cap live
  rw [same ok]
  refine ⟨hit,Reachable.replace (Reachable.lower rest small)
    (fun k lo _ => hit.2.1 k (by omega)),?_⟩
  intro eq
  apply Nat.le_trans small
  cases rest with
  | nil => assumption
  | link _ _ _ more => have := Reachable.range more; omega

theorem ascend_all (c : Local cfg f) (pos : 0 < i) (size : i+n = s.steps.length)
    (past : Trace f s) (bound : Range maximum target s)
    (tail : Tail f s.steps i s.steps.length budget target) :
    let z := ascend f n s i budget
    Trace f z ∧ (z.reason = none → Range maximum target z) := by
  induction n generalizing s i budget with
  | zero => exact ⟨past,fun _ => bound⟩
  | succ n ih =>
    have inside : i < s.steps.length := by omega
    have history : Trace f (forwardStep f s i budget) :=
      Reachable.trace_require (Reachable.trace_call past (fun _ => prior tail inside)) _ _ _
    by_cases ok : (forwardStep f s i budget).reason = none
    · rw [ascending ok]
      obtain ⟨hit,rest,cap⟩ := advance c inside rfl tail ok
      have eq := hit.1
      apply ih (by omega) (by omega) history
      · constructor
        · intro a h
          rw [StrandPath.read,hit.2.1 _ (by omega)] at h
          exact bound.1 a h
        obtain ⟨a,prior,old⟩ := bound.2
        rw [eq]
        by_cases final : s.steps.length-1 = i
        · rw [final]
          exact ⟨_,hit.2.2,cap (by omega)⟩
        exact ⟨a,by rw [StrandPath.read,hit.2.1 _ final];exact prior,old⟩
      rw [eq]
      exact rest
    rw [ascend_stop ok]
    exact ⟨history,fun absurd => False.elim (ok absurd)⟩

theorem suffix {z : State} {p : Nat}
    (seg : StrandInvariant.Segment z 0 size p target)
    (tail : Tail f z.steps 0 size z.amount.pay target)
    (lim : z.limit = some (i,budget)) :
    i < size ∧ Tail f z.steps (i+1) size budget target := by
  obtain ⟨_,_,h⟩ := seg
  rw [lim] at h
  obtain ⟨a,entry,eq,_⟩ := StrandPath.last h.2 (by omega)
  rw [Nat.add_sub_cancel] at entry
  exact ⟨h.1,eq ▸ Reachable.rest tail (Nat.zero_le _) h.1 entry⟩

theorem walk_all (c : Local cfg f) :
    let z := walk cfg steps maximum target f
    Trace f z ∧ (z.reason = none → Range maximum target z) := by
  unfold walk
  simp only
  split
  · simp [Trace,failed,init]
  next ne =>
    split
    · simp [Trace,failed,init]
    have pos : 0 < steps.length := by simpa [List.length_pos_iff] using ne
    let z := descend cfg f maximum steps.length (init cfg steps) target
    have history : Trace f z := ReachableReverse.trace c (by simp [Trace,init]) (Nat.le_refl _)
    change Trace f (resume f steps.length z) ∧
      ((resume f steps.length z).reason = none → Range maximum target (resume f steps.length z))
    by_cases live : z.reason = none
    · obtain ⟨tail,input,p,seg⟩ := ReachableReverse.initial c pos live
      have len : z.steps.length = steps.length := seg.1
      have bound : Range maximum target z :=
        ⟨input,by rw [len];exact Reachable.last tail pos⟩
      cases lim : z.limit with
      | none =>
        rw [kept live lim]
        exact ⟨history,fun _ => bound⟩
      | some pair =>
        obtain ⟨i,b⟩ := pair
        rw [resumed live lim]
        obtain ⟨lo,ready⟩ := suffix seg tail lim
        exact ascend_all c (by omega) (by omega) history bound (by rw [len];exact ready)
    rw [resume,if_pos (by cases h : z.reason <;> simp_all)]
    exact ⟨history,fun bad => False.elim (live bad)⟩

theorem bounds (c : Local cfg f) (ok : (run cfg steps maximum target f).success = true) :
    let z := run cfg steps maximum target f
    Fits maximum z.amount.pay ∧ z.amount.get ≠ 0 ∧ z.amount.get ≤ target := by
  obtain ⟨input,output⟩ := (walk_all c).2 (StrandResult.success.mp ok).1
  obtain ⟨size,path,pos⟩ := StrandResult.chain c.stored ok
  have ne := (StrandInvariant.walk_link c.stored (StrandResult.success.mp ok).1).2.1
  obtain ⟨a,h,eq⟩ := StrandPath.first path (by omega)
  obtain ⟨b,g,eq',_⟩ := StrandPath.last path (by omega)
  obtain ⟨v,k,hi⟩ := output
  obtain rfl := Option.some.inj (k.symm.trans g)
  exact ⟨eq ▸ input a h,pos,eq' ▸ hi⟩

theorem verification (past : Trace f s) : Trace f (verify f n s i budget) := by
  induction n generalizing s i budget with
  | zero => exact past
  | succ n ih =>
    have h : Trace f (invoke f s i .valid budget) :=
      Reachable.trace_call past (by simp)
    rw [verify]
    split
    · exact h
    exact ih h

theorem debug_trace (past : Trace f s) : Trace f (debug cfg f s budget) := by
  rw [debug]
  split
  · exact verification (s := {s with sandbox := cfg.base,funds := cfg.base})
      (i := 0) (n := s.steps.length) (budget := budget) past
  exact past

theorem trace (c : Local cfg f) {q : Request}
    (recorded : q ∈ (run cfg steps maximum target f).trace)
    (forward : q.dir = .forward) : Capped f q := by
  let w := walk cfg steps maximum target f
  have history : Trace f w := (walk_all c).1
  change q ∈ (finish cfg f w).trace at recorded
  rw [finish] at recorded
  split at recorded
  · exact history q recorded forward
  split at recorded
  · exact history q recorded forward
  next a eq => exact debug_trace (cfg := cfg) (budget := a.pay) history q recorded forward

theorem forward_bound (c : Local cfg f) {q : Request}
    (recorded : q ∈ (run cfg steps maximum target f).trace)
    (forward : q.dir = .forward) (ok : failure (f q) = none) :
    ∃ a, q.prior.amount = some a ∧ Produced f q.index a ∧
      q.amount ≤ a.pay ∧ (f q).amount.get ≤ a.get := by
  obtain ⟨a,h,p,le⟩ := trace c recorded forward
  exact ⟨a,h,p,le,c.forward q forward a h p le ok⟩

end XRPL.ReachableForward
