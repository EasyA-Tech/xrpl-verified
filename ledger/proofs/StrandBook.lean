import StrandBound
import StepProof

/-! Adapter from a normally returning integral book pass. The sandbox tokens
    remain explicit. Failing and non-book steps may use other observers. -/
namespace XRPL.StrandBook
open Strand
open BookStep (Amounts Next Offer)
open StepDrive (Job)
open Activation (Rules)

structure Source where
  rules : Rules
  ctx : BookStep.Context
  math : BookStep.Math
  consumed : BookStep.Call → Bool
  first : Next
  rest : List Next
  pool : Option Offer
  sandbox : Nat
  funds : Nat

def direction (q : Request) :=
  match q.dir with
  | .reverse => StepPass.Direction.reverse
  | _ => .forward (q.prior.amount.getD ⟨0,0⟩)

def job (q : Request) (x : Source) : Job :=
  ⟨x.rules,x.ctx,x.math,direction q,q.amount,x.consumed⟩

def pass (q : Request) (x : Source) :=
  StepRoute.walk (job q x) x.first x.rest x.pool

def amounts (q : Request) (x : Source) :=
  StepProof.amounts (job q x) x.first x.rest x.pool

def Normal (q : Request) (x : Source) :=
  (q.dir ≠ .reverse → q.prior.amount ≠ none) ∧
  (pass q x).overflow = false ∧ (amounts q x).error = none ∧ StepTotal.fits q.amount

def update (q : Request) (next : Amounts) (count : Nat) : Cache :=
  ⟨some next,count,q.prior.inactive || decide (1000 ≤ count)⟩

def reply (q : Request) (x : Source) : Reply :=
  let a := (amounts q x).total
  let z := pass q x
  ⟨a,update q a z.counter,x.sandbox,x.funds,z.permanent,none,false,
    (StepCache.check q.prior.amount (some a)).1⟩

def observe (src : Request → Source) : Observe := fun q => reply q (src q)

variable {q : Request} {x : Source} {a : Amounts} {n : Nat}

theorem stored (src : Request → Source) : StrandPath.Coherent (observe src) :=
  fun _ _ _ => rfl

theorem changed (q : Request) (x : Source) :
    let z := reply q x
    z.cache.used = (pass q x).counter ∧
    (z.cache.inactive = true ↔ q.prior.inactive = true ∨ 1000 ≤ (pass q x).counter) ∧
    z.cache.amount = some z.amount ∧ z.permanent = (pass q x).permanent := by
  simp [reply,update]

theorem accepted : (reply q x).valid = true ↔ q.prior.amount = some (reply q x).amount := by
  simp [reply,StepCache.check_iff]

theorem reverse (valid : Normal q x) (rev : q.dir = .reverse) :
    (reply q x).amount.get ≤ q.amount ∧ StepTotal.valid (reply q x).amount := by
  have proof := StepProof.booked (j:=job q x) valid.2.2.2 x.first x.rest x.pool
  have way : (job q x).way = .reverse := by simp [job,direction,rev]
  have bound := proof.2.2.1
  rw [way] at bound
  exact ⟨bound,proof.2.1⟩

theorem forward (valid : Normal q x) (fwd : q.dir ≠ .reverse) :
    (reply q x).amount.pay ≤ q.amount ∧ StepTotal.valid (reply q x).amount := by
  have proof := StepProof.booked (j:=job q x) valid.2.2.2 x.first x.rest x.pool
  have way : (job q x).way = .forward (q.prior.amount.getD ⟨0,0⟩) := by
    cases h : q.dir <;> simp_all [job,direction]
  have bound := proof.2.2.1
  rw [way] at bound
  exact ⟨bound,proof.2.1⟩

theorem replay (valid : Normal q x) (check : q.dir = .valid) (old : q.prior.amount = some a) :
    let j := job q x
    let items := (pass q x).calls.map (StepDrive.item j)
    StepCache.recheck j.math j.ctx.book.output.token
      (Activation.enabled j.rules AmendmentTable.featureMPTokensV2.id)
      q.prior.amount q.amount items = ((reply q x).valid,(reply q x).amount.get) := by
  have dir : (job q x).way = .forward a := by simp [job,direction,check,old]
  have eq : StepCache.recheck (job q x).math (job q x).ctx.book.output.token
      (Activation.enabled (job q x).rules AmendmentTable.featureMPTokensV2.id)
      q.prior.amount q.amount ((pass q x).calls.map (StepDrive.item (job q x))) =
      StepCache.check q.prior.amount (StepCache.result (amounts q x)) := by
    rw [old]
    simp only [StepCache.recheck,amounts,StepProof.amounts,StepDrive.process,StepDrive.config,
      dir,pass]
    rfl
  dsimp only
  rw [eq]
  have good := valid.2.2.1
  simp [reply,StepCache.result,good,old,StepCache.check]

theorem mixed (src : Request → Source) (other : Observe) (book : Nat → Bool)
    (ok : StrandPath.Coherent other) :
    StrandPath.Coherent (fun q => if book q.index then observe src q else other q) := by
  intro req ordinary
  by_cases yes : book req.index = true
  · simp only [yes,if_true];exact (stored src) req ordinary
  · simp only [yes,if_false];exact ok req ordinary

end XRPL.StrandBook
