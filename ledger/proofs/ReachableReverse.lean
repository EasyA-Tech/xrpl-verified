import Reachable

/-! A reverse step extends the cached suffix even if it replaces an
earlier limiting index. A first-step input cap uses the just-stored pay. -/
namespace XRPL.ReachableReverse
open Strand StrandPath StrandReverse StrandForward StrandBound
open Reachable (Local Capped Trace Produced Tail)
open BookStep (Amounts)

variable {cfg : Config} {f : Observe} {s : State} {i size target budget : Nat}
    {maximum : Option Nat}

theorem trace_step (co : Coherent f) (earlier : Trace f s) (inside : i < s.steps.length) :
    Trace f (reverseStep cfg f maximum s i budget) := by
  let z := invoke f s i .reverse budget
  have history : Trace f z := Reachable.trace_call earlier (by simp)
  change Trace f (adjust cfg f maximum z i budget)
  unfold adjust
  split
  · exact history
  next clean =>
    have live : z.reason = none := by simpa using clean
    split
    · exact history
    split
    next more =>
      obtain ⟨rfl,n,rfl,lt⟩ := exceeds_iff.mp more
      change Trace f (inputLimit cfg f z n)
      have hit : Change s z 0 := changed co (by decide : Dir.reverse ≠ .valid) inside live
      have new : Produced f 0 z.amount :=
        Reachable.produces (f := f) (s := s) (i := 0) (b := budget)
          (by decide : Dir.reverse ≠ .valid) live
      apply Reachable.trace_require
      have setup : Trace f {z with sandbox := cfg.base} := history
      have cached : read {z with sandbox := cfg.base}.steps 0 = some z.amount := hit.2.2
      exact Reachable.trace_call (i := 0) (b := n) (d := .forward) setup
        (fun _ => ⟨z.amount,Reachable.available cached n,new,Nat.le_of_lt lt⟩)
    split
    · apply Reachable.trace_require
      have setup : Trace f {z with sandbox := cfg.base,funds := cfg.base} := history
      exact Reachable.trace_call (i := i) (b := z.amount.get) (d := .reverse) setup (by simp)
    exact history

theorem step (c : Local cfg f) (inside : i < s.steps.length)
    (live : (reverseStep cfg f maximum s i budget).reason = none) :
    let z := reverseStep cfg f maximum s i budget
    Change s z i ∧ Produced f i z.amount ∧ z.amount.get ≤ budget ∧
      (i = 0 → Fits maximum z.amount.pay) := by
  unfold reverseStep at live ⊢
  obtain ⟨ok,pos,choice⟩ := adjusted live
  have old := changed c.stored (by decide : Dir.reverse ≠ .valid) inside ok
  have produced := Reachable.produces (by decide : Dir.reverse ≠ .valid) ok
  have low := c.reverse (ask s i .reverse budget) rfl ok
  change (invoke f s i .reverse budget).amount.get ≤ budget at low
  rcases choice with ⟨same,no,_⟩|⟨rfl,cap,rfl,lt,again,same⟩|⟨no,diff,again,same⟩
  · rw [same]
    exact ⟨old,produced,low,fun e => within (e ▸ no)⟩
  · rw [same]
    let z := invoke f s 0 .reverse budget
    obtain ⟨good,_,eq⟩ := input_ok.mp again
    have hit : Change z (supply cfg f z cap) 0 :=
      changed (s:={z with sandbox := cfg.base}) (i:=0) (d:=.forward) (target:=cap)
        c.stored (by decide) (show 0 < z.steps.length by rw [old.1];exact inside) good
    have new : Produced f 0 (supply cfg f z cap).amount :=
      Reachable.produces (s:={z with sandbox := cfg.base}) (i:=0) (b:=cap)
        (by decide : Dir.forward ≠ .valid) good
    have cached := Reachable.available (s := {z with sandbox := cfg.base}) old.2.2 cap
    have small := c.forward _ rfl _ cached produced (Nat.le_of_lt lt) good
    rw [inputLimit] at again ⊢
    dsimp only at again ⊢
    rw [require_same again]
    refine ⟨outer old hit,new,Nat.le_trans small low,?_⟩
    intro _ k equal
    obtain rfl := Option.some.inj equal
    exact Nat.le_of_eq eq
  · rw [same]
    let z := invoke f s i .reverse budget
    obtain ⟨good,_,eq⟩ := retry_ok.mp again
    have hit : Change z (repeatAt cfg f z i) i :=
      changed (s:={z with sandbox := cfg.base,funds := cfg.base}) (i:=i)
        (d:=.reverse) (target:=z.amount.get) c.stored (by decide)
        (show i < z.steps.length by rw [old.1];exact inside) good
    have new : Produced f i (repeatAt cfg f z i).amount :=
      Reachable.produces (s:={z with sandbox := cfg.base,funds := cfg.base}) (i:=i)
        (b:=z.amount.get) (by decide : Dir.reverse ≠ .valid) good
    have fits : i = 0 → Fits maximum (repeatAt cfg f z i).amount.pay := by
      rintro rfl k e
      exact Nat.le_trans (c.retry s budget ok pos diff again) (within no k e)
    rw [retry] at again ⊢
    dsimp only at again ⊢
    rw [require_same again]
    exact ⟨outer old hit,new,Nat.le_trans (Nat.le_of_eq eq) low,fits⟩

theorem trace (c : Local cfg f) (start : Trace f s) (inside : i ≤ s.steps.length) :
    Trace f (descend cfg f maximum i s budget) := by
  induction i generalizing s budget with
  | zero => exact start
  | succ i ih =>
    have here := trace_step (cfg := cfg) (budget := budget) (maximum := maximum)
      c.stored start inside
    by_cases live : (reverseStep cfg f maximum s i budget).reason = none
    · have len := (step c inside live).1.1
      rw [descending live]
      exact ih here (by omega)
    rw [descend_stop live]
    exact here

theorem extend (c : Local cfg f) (inside : i < s.steps.length)
    (h : Tail f s.steps (i+1) size budget target)
    (ok : (reverseStep cfg f maximum s i budget).reason = none) :
    let z := reverseStep cfg f maximum s i budget
    Tail f z.steps i size z.amount.pay target := by
  obtain ⟨change,origin,cap,_⟩ := step c inside ok
  exact .link change.2.2 origin (Nat.le_refl _)
    (Reachable.replace (Reachable.lower h cap) (fun k lo _ => change.2.1 k (by omega)))

def Input (maximum : Option Nat) (s : State) :=
  ∀ a, read s.steps 0 = some a → Fits maximum a.pay

theorem descend_ok (c : Local cfg f) (inside : i < s.steps.length)
    (tail : Tail f s.steps (i+1) size budget target)
    (ok : (descend cfg f maximum (i+1) s budget).reason = none) :
    let z := descend cfg f maximum (i+1) s budget
    Tail f z.steps 0 size z.amount.pay target ∧ Input maximum z := by
  induction i generalizing s budget with
  | zero =>
    obtain ⟨live,_⟩ := down.mp ok
    rw [descending live,descend]
    obtain ⟨hit,_,_,fit⟩ := step c inside live
    refine ⟨extend c inside tail live,?_⟩
    intro a h
    rw [hit.2.2] at h
    exact (Option.some.inj h) ▸ fit rfl
  | succ i ih =>
    obtain ⟨live,next⟩ := down.mp ok
    rw [descending live]
    have len := (step c inside live).1.1
    exact ih (by omega) (extend c inside tail live) next

theorem initial {steps : List Cache} (c : Local cfg f) (positive : 0 < steps.length)
    (ok : (descend cfg f maximum steps.length (init cfg steps) target).reason = none) :
    let z := descend cfg f maximum steps.length (init cfg steps) target
    Tail f z.steps 0 steps.length z.amount.pay target ∧ Input maximum z ∧
    ∃ p, StrandInvariant.Segment z 0 steps.length p target := by
  have h := StrandInvariant.reverse_pass (s := init cfg steps) (budget := target)
    (target := target) (size := steps.length) c.stored ⟨rfl,Nat.le_refl _,.nil _ _⟩ ok
  have base : Tail f steps steps.length steps.length target target := .nil _ _ _ (Nat.le_refl _)
  have eq := Nat.sub_add_cancel positive
  have ready := descend_ok (i := steps.length-1) (s := init cfg steps) (size := steps.length)
    (budget := target) (target := target) (maximum := maximum)
    c (Nat.sub_lt positive (by decide)) (by rw [eq];exact base) (by rw [eq];exact ok)
  rw [eq] at ready
  exact ⟨ready.1,ready.2,h⟩

end XRPL.ReachableReverse
