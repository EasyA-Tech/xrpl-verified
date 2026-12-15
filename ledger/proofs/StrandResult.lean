import StrandInvariant
import BookStepMarket

/-! Publication of the original payment sandbox and pre-validation amounts.
    All outcomes carry the per-step accounting and accumulated removals. -/
namespace XRPL.StrandResult
open Strand StrandInvariant StrandPath
open BookStep (Amounts)

variable {cfg : Config} {f : Observe} {s : State} {steps : List Cache}
  {a : Amounts} {i size budget target : Nat} {maximum : Option Nat}

def accounting (r : Result) :=
  r.used = (r.steps.map Cache.used).sum % (2^32) ∧
  (r.inactive = true ↔ ∃ step ∈ r.steps, step.inactive = true) ∧
  (r.overflow = true ↔ r.reason = some .overflow) ∧
  (r.success = true ↔ r.reason = none) ∧
  (r.sandbox.isSome = true ↔ r.success = true) ∧
  (r.success = false → r.amount = ⟨0,0⟩ ∧ r.sandbox = none) ∧
  r.permanent.Nodup ∧ r.permanent.Pairwise (· ≤ ·)

theorem report (s : State) (a : Amounts) : accounting (result s a) := by
  refine ⟨rfl,by simp [result],by simp [result],by simp [result],?_,?_,?_,?_⟩
  · cases e : s.reason <;> simp [result,e]
  · cases e : s.reason <;> simp [result,e]
  · simp only [result,BookStepMarket.unique]
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (StreamCleanup.no_repeat _)
  · simpa [result] using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp;omega) (by simp;omega) (BookStep.distinct s.permanent)

theorem accounted (cfg : Config) (steps : List Cache) (maximum : Option Nat)
    (target : Nat) (f : Observe) : accounting (run cfg steps maximum target f) := by
  unfold run finish
  (repeat' split) <;> exact report _ _

theorem modulo (steps : List Cache) :
    used steps = (BitVec.ofNat 32 ((steps.map Cache.used).sum)).toNat := by
  rw [BitVec.toNat_ofNat];rfl

theorem verify_keeps (f : Observe) (s : State) (size i budget : Nat) :
    let z := verify f size s i budget
    z.steps.length = s.steps.length ∧ z.limit = s.limit ∧ z.permanent = s.permanent := by
  induction size generalizing s i budget with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [verify]
    split
    · exact ⟨List.length_set,rfl,rfl⟩
    · obtain ⟨len,lim,keys⟩ := ih (invoke f s i .valid budget) (i+1)
        (invoke f s i .valid budget).amount.get
      exact ⟨len.trans List.length_set,lim,keys⟩

theorem debug_keeps (cfg : Config) (f : Observe) (s : State) (budget : Nat) :
    let z := debug cfg f s budget
    z.steps.length = s.steps.length ∧ z.limit = s.limit ∧ z.permanent = s.permanent ∧
      z.sandbox = s.sandbox ∧ z.funds = s.funds := by
  rw [debug]
  split
  · obtain ⟨len,lim,keys⟩ := verify_keeps f {s with sandbox:=cfg.base,funds:=cfg.base}
      s.steps.length 0 budget
    exact ⟨len,lim,keys,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem retained (cfg : Config) (f : Observe) (s : State) :
    let z := finish cfg f s
    z.steps.length = s.steps.length ∧ z.limit = s.limit ∧
    ∀ i, i ∈ z.permanent ↔ i ∈ s.permanent := by
  rw [finish]
  split
  · exact ⟨rfl,rfl,fun _ => BookStepMarket.membership (s:={permanent:=s.permanent})⟩
  split
  · exact ⟨rfl,rfl,fun _ => BookStepMarket.membership (s:={permanent:=s.permanent})⟩
  next a _ =>
    obtain ⟨len,lim,keys,_⟩ := debug_keeps cfg f s a.pay
    refine ⟨len,lim,?_⟩
    simp only [result,keys,BookStepMarket.unique,(List.mergeSort_perm _ _).mem_iff,
      StreamCleanup.dedup,implies_true]

theorem failed_early (err : s.reason ≠ none) :
    finish cfg f s = result s ⟨0,0⟩ := by simp [finish,err]

theorem empty (cfg : Config) (f : Observe) (maximum : Option Nat) (target : Nat) :
    run cfg [] maximum target f = result (failed (init cfg []) .empty) ⟨0,0⟩ := by
  simp [run,walk,finish,failed]

theorem direct (h : Strand.direct cfg steps = true) :
    run cfg steps maximum target f = result (failed (init cfg steps) .direct) ⟨0,0⟩ := by
  have len := (direct_iff.mp h).2.2
  have ne : steps ≠ [] := by intro eq;simp [eq] at len
  simp [run,walk,finish,failed,h,ne]

theorem success : (finish cfg f s).success = true ↔
    s.reason = none ∧ ∃ a, endpoints s.steps = some a ∧
      (debug cfg f s a.pay).reason = none := by
  cases h : s.reason with
  | some e => simp [finish,result,h]
  | none =>
    cases e : endpoints s.steps <;> simp [finish,result,h,e,failed]

theorem published (ok : (finish cfg f s).success = true) :
    endpoints s.steps = some (finish cfg f s).amount ∧
      (finish cfg f s).sandbox = some s.sandbox := by
  obtain ⟨live,a,eq,good⟩ := success.mp ok
  have sb := (debug_keeps cfg f s a.pay).2.2.2.1
  simp [finish,live,eq,result,good,sb]

theorem chain (co : Coherent f) (ok : (run cfg steps maximum target f).success = true) :
    let z := walk cfg steps maximum target f
    let a := (run cfg steps maximum target f).amount
    z.steps.length = steps.length ∧ Path z.steps 0 z.steps.length a.pay a.get ∧ a.get ≠ 0 := by
  obtain ⟨len,_,p,q,h,endp,positive⟩ := walk_link co (success.mp ok).1
  have eq := Option.some.inj ((published ok).1.symm.trans endp)
  unfold run
  rw [eq]
  exact ⟨len,h,positive⟩

end XRPL.StrandResult
