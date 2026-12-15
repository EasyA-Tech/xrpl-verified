import FlowSums
import FlowBudget
import StrandExample

/-! Two paths to a fill and one late aggregate rejection.
    The first execution uses the book from the earlier amount proof. -/
namespace XRPL.FlowExample
open FlowEngine FlowRound
open FlowFinish (publish)
open FlowStrand (market answer)
set_option maxRecDepth 8192

def ops : FlowCleanup.Query := ⟨fun _ _ => none,fun v i => 10*v+i⟩
def cfg : Config := ⟨⟨47,none,false,.payment,true,none⟩,true,true⟩
def source : FlowStrand.Source :=
  ⟨fun _ _ _ => some StepSample.quality,fun _ _ _ => none,
   fun _ => ⟨StrandExample.cfg,[{}],StrandExample.book⟩,
   fun _ _ => StepSample.quality,fun _ _ => false⟩
def first : Request := ⟨1,0,7,false,none,47⟩
def quoted : Quote := ⟨true,⟨47,47⟩,4,[],2,false,StepSample.quality,false⟩

theorem exact_quote : answer source first = quoted := by
  have eq : FlowStrand.single source first = StrandExample.solo := rfl
  obtain ⟨a,b,c,d,_⟩ := StrandExample.one_book
  have p : StrandExample.solo.permanent = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mem
    have a := ((StrandResult.retained StrandExample.cfg StrandExample.book
      (Strand.walk StrandExample.cfg [{}] none 47 StrandExample.book)).2.2 i).mp mem
    change i ∈ (StrandBook.pass StrandExample.first StrandExample.source).permanent at a
    have b : i ∈ (BookStep.distinct ([] ++ StepSample.x.permanent ++ StepSample.y.permanent)).mergeSort := a
    have one : StepSample.x.permanent = [] := by
      change ([] : List Nat).mergeSort = []; exact List.mergeSort_nil
    have two : StepSample.y.permanent = [] := by
      change ([] : List Nat).mergeSort = []; exact List.mergeSort_nil
    simp [one,two,BookStep.distinct] at b
  rw [answer,eq,a,b,c,d,p]
  rfl

theorem book : publish 0 (run cfg (market source) ops 0 [7]) = ⟨0,⟨47,47⟩,4,[]⟩ := by
  let c := FlowEngine.prepare cfg (market source) (initial 0 [7])
  have h : c.active = [7] := rfl
  have quote : response c 7 = quoted := exact_quote
  have chosen : result c = ⟨[7],[7],some 7,false⟩ := by
    rw [result,h,scan,judge,quote]
    rfl
  have sel : selected c = some ⟨first,quoted⟩ := by
    refine Option.map_eq_some.mpr ⟨7,by rw [chosen],?_⟩
    simp only [quote]; rfl
  have ans : answers c = [quoted] := by
    simp only [answers,tried,chosen,List.filter_cons,show gate c 7 = true from rfl,
      if_true,List.filter_nil,List.map_cons,List.map_nil,quote]
  have no : overflow (initial 0 [7]) c = false := by rw [overflow,sel];rfl
  have st : stop c = false := by rw [stop,chosen,count,used,ans];rfl
  have z : update ops (initial 0 [7]) c =
      ⟨⟨4,[]⟩,[7],1,2,⟨47,47⟩,[⟨first,quoted⟩]⟩ := by
    rw [update,sel,removed,count,used,ans,chosen];rfl
  rw [run,execute,loop]
  unfold c at no st z
  simp only [show running cfg.terms (initial 0 [7]) = true from rfl,if_true,no,st,z,
    Bool.false_eq_true,if_false]
  rfl

def limit : Config := ⟨⟨2,none,false,.payment,true,none⟩,true,true⟩
def auction (retryFirst : Bool) : Observe := fun _ _ =>
  ⟨fun i => some i,fun _ => none,fun q =>
    if retryFirst && q.serial == 1 then
      ⟨false,⟨0,0⟩,99,[3],1500,false,0,false⟩
    else ⟨true,⟨1,1⟩,q.view+10,[4],1,false,1,false⟩⟩

def splitPayment := execute limit (auction false) ops 0 [1]
theorem paid : splitPayment.state.passes = 2 ∧ splitPayment.state.considered = 2 ∧
    splitPayment.state.totals = ⟨2,2⟩ ∧
    (splitPayment.state.saved.map (fun x => x.request.view)) = [104,0] ∧
    publish 0 (output limit.terms splitPayment) = ⟨0,⟨2,2⟩,1144,[]⟩ := by decide

def rerank := execute limit (auction true) ops 0 [1,2]
theorem retried : rerank.state.passes = 2 ∧ rerank.state.considered = 1501 ∧
    (rerank.state.saved.map (fun x => x.request.view)) = [3] ∧
    rerank.state.ledger.view = 134 ∧
    publish 0 (output limit.terms rerank) = ⟨101,⟨1,1⟩,0,[3,4]⟩ := by
  have active : StrandSelect.activate (fun i => some i) none [1,2] = [1,2] := by
    rw [StrandSelect.activate,if_pos (by decide)]
    apply List.mergeSort_of_sorted
    decide
  let a := initial 0 [1,2]
  let b : State := ⟨⟨3,[3]⟩,[1,2],1,1500,⟨0,0⟩,[]⟩
  let ctx := fun s : State => FlowEngine.prepare limit (auction true) s
  have prep (v : State) (eq : v.next = [1,2]) :
      ctx v = ⟨limit,auction true (v.passes+1) v.ledger.view,v.passes+1,v.ledger.view,
        room limit.terms v,remaining limit.terms v,v.considered,[1,2]⟩ := by
    simp only [ctx,FlowEngine.prepare,FlowRound.prepare,eq,auction,limit,active]
  have begin' : rerank = loop limit (auction true) ops 998 b := by
    unfold rerank execute
    rw [loop]
    have aa := prep a rfl
    unfold ctx a at aa
    simp only [show running limit.terms (initial 0 [1,2]) = true from rfl,if_true,aa]
    rfl
  rw [begin',loop]
  have entry := prep b rfl
  unfold ctx at entry
  simp only [show running limit.terms b = true from rfl,if_true,entry]
  decide

def expensive : Observe := fun _ _ =>
  ⟨fun _ => some 1,fun _ => none,
   fun q => ⟨true,⟨2^62,1⟩,q.view+1,[q.serial],1,false,1,false⟩⟩
def late := execute limit expensive ops 0 [1]

theorem sum_overflow : late.state.passes = 2 ∧ late.reason = .finished ∧
    late.state.totals = ⟨2^63,2⟩ ∧ FlowSums.checked late.state.saved = none ∧
    publish 0 (output limit.terms late) = ⟨128,⟨0,0⟩,0,[1,2]⟩ := by
  have p : FlowSums.Small late.state.saved := by
    rw [FlowSums.Small]
    change ∀ f ∈ [_,_], _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro f (rfl | rfl) <;> unfold StepTotal.valid StepTotal.fits <;> decide
  rw [FlowSums.fold p]
  decide

end XRPL.FlowExample
