import StepProof
import BookStepFee

/-! Two equal-price offers, one XRP drop per token unit. The owner pays
    the observed ten percent output fee, rounded up for an integral token. -/
namespace XRPL.StepSample
open OfferCreate (Asset Amount)
open BookStep (Call Amounts)
open StepDrive (Job)
open StepPass (Direction)

def rules : Activation.Rules :=
  ⟨[],[AmendmentTable.featureMPTokensV2.id,AmendmentTable.fixCleanup3_5_0.id]⟩
def xrp : Asset := .issue 0 0
def token : Asset := .mpt 7 84
def market : Stream.Book := ⟨xrp,token,none,1000,true,true,.none,.none⟩
def line : StepPolicy.Book := ⟨xrp,token,token,false⟩
def context : BookStep.Context := ⟨{src := 7,dst := 8},line,none,false,true,10^9,1100000000,none⟩
def quality := 85 * 2^56 + 10^15
def tip (id owner size : Nat) : Stream.Tip :=
  let e : Stream.Entry := ⟨owner,none,none,⟨xrp,size,false,0⟩,⟨token,size,false,0⟩,false,0,0,true,
    ⟨token,100,false,0⟩,⟨token,100,false,0⟩,none,quality⟩
  ⟨99,id,quality,some e⟩
def facts : BookStepStream.Facts := ⟨Amount.mantissa,0,0,{},0,none⟩
def x := BookStepStream.call rules market 0 1000 [tip 1 12 30] facts
def y := BookStepStream.call rules market 1 1000 [tip 2 13 70] facts
def parity (_ : Amounts) (n : Nat) (_ : Bool) : Option Amounts := some ⟨n,n⟩
def math : BookStep.Math := ⟨BookStepFee.integral,parity,parity⟩
def job (way : Direction) : Job := ⟨rules,context,math,way,47,fun a => a.key == some 1⟩
def result (d : Direction) := StepProof.amounts (job d) x [y] none
def rev := result .reverse
def fwd := result (.forward rev.total)
def summary (s : StepPass.State) := s.taken.reverse.map (fun a => (a.key,a.step.pay,a.step.get,a.gives))

set_option maxRecDepth 8192
theorem first : x.counter = 1 ∧ (x.tip.map BookStep.Offer.owner) = some 12 := ⟨rfl,rfl⟩
theorem second : y.counter = 2 ∧ (y.tip.map BookStep.Offer.owner) = some 13 := ⟨rfl,rfl⟩
def raw (i n g : Nat) : Call := ⟨some i,⟨n,n⟩,⟨n,n⟩,g,10^9,1100000000,false⟩
theorem reverse_calls : (StepRoute.walk (job .reverse) x [y] none).calls =
    [raw 1 30 33,raw 2 70 77] := rfl
theorem forward_calls : (StepRoute.walk (job (.forward ⟨47,47⟩)) x [y] none).calls =
    [raw 1 30 33,raw 2 70 77] := rfl
theorem reverse : rev.total = ⟨47,47⟩ ∧ rev.error = none ∧ rev.more = false ∧
    summary rev = [(some 1,30,30,33),(some 2,17,17,19)] := by
  rw [rev,result,StepProof.amounts,reverse_calls]
  exact ⟨rfl,rfl,rfl,rfl⟩
def jobF := job (.forward ⟨47,47⟩)
def before : StepPass.State := ⟨[raw 1 30 33],⟨30,30⟩,[],true,none⟩
def last : Call := {raw 2 17 19 with limited := true}
theorem firstFill : StepPass.step math (StepDrive.config jobF) {}
    (StepDrive.item jobF (raw 1 30 33)) = before := rfl
theorem cut : BookStep.limitStepIn math true (raw 2 70 77) 17 = some last := by
  apply (BookStepLimits.in_iff (by decide : 17 < (raw 2 70 77).step.pay)).mpr
  exact ⟨17,rfl,rfl⟩
theorem lastFill : StepPass.step math (StepDrive.config jobF) before
    (StepDrive.item jobF (raw 2 70 77)) = ⟨[last,raw 1 30 33],⟨47,47⟩,[],false,none⟩ := by
  change (if true then StepPass.advance _ before _
    (StepPass.forward math true ⟨30,30⟩ ⟨47,47⟩ 17 (StepDrive.item jobF (raw 2 70 77))) else before) = _
  have bound : (StepDrive.item jobF (raw 2 70 77)).call.step.pay > 17 := by decide
  rw [StepPass.forward,if_neg (Nat.not_le_of_gt bound)]
  have eq : BookStep.limitStepIn math true (StepDrive.item jobF (raw 2 70 77)).call 17 = some last := cut
  rw [eq]
  rfl
theorem forward_result : StepDrive.process jobF [raw 1 30 33, raw 2 70 77] =
    ⟨[last,raw 1 30 33],⟨47,47⟩,[],false,none⟩ := by
  change StepPass.step math (StepDrive.config jobF)
    (StepPass.step math (StepDrive.config jobF) {} (StepDrive.item jobF (raw 1 30 33)))
    (StepDrive.item jobF (raw 2 70 77)) = _
  rw [firstFill,lastFill]
theorem forward : fwd.total = rev.total ∧ fwd.error = none ∧ fwd.more = false ∧
    summary fwd = summary rev := by
  rw [fwd,reverse.1,reverse.2.2.2,result,StepProof.amounts,forward_calls]
  have eq := forward_result
  unfold jobF at eq
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem accepted : StepCache.check (StepCache.result rev) (StepCache.result fwd) = (true,47) := by
  rw [StepCache.result,StepCache.result,forward.1,forward.2.1,reverse.1,reverse.2.1]
  rfl

end XRPL.StepSample
