import StrandBook
import StrandTrace
import StepSample

/-! A concrete two-offer book, and a three-step control trace with competing
    limits, an invalid diagnostic replay and a failing forward step. -/
namespace XRPL.StrandExample
open Strand
open BookStep (Amounts)
set_option maxRecDepth 8192

def source : StrandBook.Source :=
  ⟨StepSample.rules,StepSample.context,StepSample.math,(StepSample.job .reverse).consumed,
   StepSample.x,[StepSample.y],none,4,5⟩

def cfg : Config := {xrpIn := true}
def first := ask (init cfg [{}]) 0 .reverse 47
def book := StrandBook.observe (fun _ => source)
def solo := run cfg [{}] none 47 book

theorem normal : StrandBook.Normal first source :=
  ⟨fun ne => (ne rfl).elim,rfl,StepSample.reverse.2.1,by unfold StepTotal.fits;decide⟩

theorem produced : (book first).amount = ⟨47,47⟩ := StepSample.reverse.1

theorem one_book : solo.success = true ∧ solo.amount = ⟨47,47⟩ ∧ solo.sandbox = some 4 ∧
    solo.used = 2 ∧ solo.trace = [first] := by
  have eq : book first =
      ⟨⟨47,47⟩,⟨some ⟨47,47⟩,2,false⟩,4,5,(StrandBook.pass first source).permanent,none,false,false⟩ := by
    change StrandBook.reply first source = _
    have amt : (StrandBook.amounts first source).total = ⟨47,47⟩ := StepSample.reverse.1
    simp only [StrandBook.reply,amt]
    rfl
  have call : invoke book (init cfg [{}]) 0 .reverse 47 =
      ⟨[⟨some ⟨47,47⟩,2,false⟩],4,5,(StrandBook.pass first source).permanent,[first],none,none,⟨47,47⟩,false⟩ := by
    unfold first at eq
    simp only [invoke,eq]
    rfl
  simp only [solo,run,walk,descend,reverseStep,call]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def quantities : Nat → Amounts
  | 0 => ⟨60,90⟩
  | 1 | 2 => ⟨45,50⟩
  | 3 => ⟨50,45⟩
  | 4 => ⟨35,30⟩
  | 5 => ⟨30,31⟩
  | 6 => ⟨31,40⟩
  | _ => ⟨7,9⟩

def scripted (q : Request) : Reply :=
  let i := q.serial
  let a := quantities i
  ⟨a,⟨some a,i+1,i == 7⟩,10+i,20+i,[8-i],none,false,false⟩

def three (debug : Bool) (f : Observe) :=
  run {debug} [{},{},{}] (some 35) 90 f

def schedule (r : Result) :=
  r.trace.map (fun q => (q.index,q.dir,q.amount,q.sandbox,q.funds))

theorem resets : schedule (three false scripted) =
    [(2,.reverse,90,0,0),(1,.reverse,60,10,20),(1,.reverse,50,0,0),
    (0,.reverse,45,12,22),(0,.forward,35,0,23),(1,.forward,30,14,24),
    (2,.forward,31,15,25)] := by decide

theorem paid :
    let z := three false scripted
    z.amount = ⟨35,40⟩ ∧ z.sandbox = some 16 ∧ z.limit = some (0,30) ∧
    z.used = 18 ∧ z.inactive = false := by decide

theorem diagnostic :
    let z := three true scripted
    z.success = true ∧ z.amount = ⟨35,40⟩ ∧ z.sandbox = some 16 ∧
    z.used = 21 ∧ z.inactive = true ∧
    z.trace.length = 8 ∧ endpoints z.steps = some ⟨7,40⟩ := by decide

def interrupt (q : Request) :=
  if q.serial = 5 then {scripted q with flow := some 144} else scripted q

theorem interrupted :
    let z := three false interrupt
    z.success = false ∧ z.reason = some (.flow 144) ∧ z.sandbox = none ∧
    z.used = 12 ∧ z.trace.length = 6 := by decide

theorem all_keys (k : Nat) : k ∈ (three true scripted).permanent ↔ 2 ≤ k ∧ k ≤ 8 := by
  have kept := (StrandResult.retained {debug:=true} scripted
    (walk {debug:=true} [{},{},{}] (some 35) 90 scripted)).2.2 k
  have h : k ∈ (three true scripted).permanent ↔ k ∈ [8,7,6,5,4,3,2] := kept
  rw [h]
  simp;omega

end XRPL.StrandExample
