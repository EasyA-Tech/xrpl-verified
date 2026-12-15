import StepRoute
import BookStepConsume
import BookStepStream

/-! The integral amount pass and the policy-filtered callback trace
    share a single selected quality. Each taken amount has a source. -/
namespace XRPL.StepProof
open StepDrive (Job config process)
open StepRoute (walk feed pool strip)
open BookStep (Call Next Offer)
open BookStepTrace (listed)
open StepTotal (fits valid tally)

def amounts (j : Job) (x : Next) (xs : List Next) (candidate : Option Offer) :=
  process j (walk j x xs candidate).calls

def Rated (j : Job) (quality : Option Nat) (o : Offer) (a : Call) :=
  a.key = o.key ∧ quality = some o.quality ∧
  a.inRate = (BookStep.charges j.ctx o).1 ∧ a.outRate = (BookStep.charges j.ctx o).2 ∧
  BookStep.allowed j.rules j.ctx o = true ∧ StepPolicy.checkQuality j.ctx.policy o.quality = true

variable {j : Job} {x : Next} {xs : List Next} {candidate : Option Offer}
  {a z : Call} {o : Offer}

theorem strip_iff (q : Option Nat) : Rated j q (strip o) a ↔ Rated j q o a := Iff.rfl

theorem observed (hit : a ∈ (walk j x xs candidate).calls) :
    ∃ o ∈ listed (x::xs) candidate, Rated j (walk j x xs candidate).current o a := by
  obtain ⟨o,inSet,ok⟩ := BookStepTrace.identified (r := j.rules) (c := j.ctx)
    (m := j.math) (xs := feed j x xs candidate) (pool := pool j x candidate) hit
  have mem := List.mem_map_of_mem (f := strip) inSet
  rw [StepRoute.listed] at mem
  obtain ⟨u,h,e⟩ := List.mem_map.mp mem
  refine ⟨u,h,(strip_iff _).mp ?_⟩
  rw [e]
  exact (strip_iff _).mpr ok

theorem booked (cap : fits j.target) (x : Next) (xs : List Next) (candidate : Option Offer) :
    let s := amounts j x xs candidate
    s.total = tally s.taken ∧ valid s.total ∧
    StepPass.measure j.way s.total ≤ j.target ∧
    (StepLedger.trace s).Sublist ((walk j x xs candidate).calls.map StepLedger.project) := by
  have proof := StepLedger.bounded (m := j.math) (c := config j) cap
    ((walk j x xs candidate).calls.map (StepDrive.item j))
  rw [List.map_map] at proof
  exact proof

theorem origin (cap : fits j.target) (hit : a ∈ (amounts j x xs candidate).taken) :
    ∃ o ∈ listed (x::xs) candidate, Rated j (walk j x xs candidate).current o a := by
  have seq := (booked cap x xs candidate).2.2.2
  have mem := seq.subset (List.mem_map_of_mem (f := StepLedger.project) (List.mem_reverse.mpr hit))
  obtain ⟨b,got,eq⟩ := List.mem_map.mp mem
  obtain ⟨u,inSet,key,quality,lo,hi,good,price⟩ := observed got
  obtain ⟨one,two⟩ := Prod.mk.inj eq
  obtain ⟨i,g⟩ := Prod.mk.inj two
  exact ⟨u,inSet,one.symm.trans key,quality,i.symm.trans lo,g.symm.trans hi,good,price⟩

theorem single_price (cap : fits j.target)
    (left : a ∈ (amounts j x xs candidate).taken)
    (right : z ∈ (amounts j x xs candidate).taken) :
    ∃ u ∈ listed (x::xs) candidate, ∃ v ∈ listed (x::xs) candidate,
      u.key = a.key ∧ v.key = z.key ∧ u.quality = v.quality := by
  obtain ⟨u,hu,k1,q1,_⟩ := origin cap left
  obtain ⟨v,hv,k2,q2,_⟩ := origin cap right
  exact ⟨u,hu,v,hv,k1.symm,k2.symm,Option.some.inj (q1.symm.trans q2)⟩

theorem final_call (stop : (amounts j x xs candidate).more = false) :
    ∃ prev a, (walk j x xs candidate).calls = prev ++ [a] ∧ (process j prev).more = true ∧
      (StepPass.step j.math (config j) (process j prev) (StepDrive.item j a)).more = false :=
  StepJoint.terminal (StepRoute.consistent j x xs candidate) stop

end XRPL.StepProof
