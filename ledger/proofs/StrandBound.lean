import StrandResult

/-! Explicit step contracts needed for end-to-end amount bounds. A first-step
    output retry follows the cap test. Its input must not increase. -/
namespace XRPL.StrandBound
open Strand StrandReverse StrandForward StrandPath
open BookStep (Amounts)

structure Contracts (cfg : Config) (f : Observe) : Prop where
  stored : Coherent f
  reverse : ∀ q, q.dir = .reverse → failure (f q) = none → (f q).amount.get ≤ q.amount
  forward : ∀ q a, q.dir = .forward → q.prior.amount = some a → failure (f q) = none →
    (f q).amount.get ≤ a.get
  retry : ∀ s target,
    let z := invoke f s 0 .reverse target
    z.reason = none → z.amount.get ≠ 0 → z.amount.get ≠ target →
    (Strand.retry cfg f z 0).reason = none → (repeatAt cfg f z 0).amount.pay ≤ z.amount.pay

def Fits (maximum : Option Nat) (n : Nat) := ∀ k, maximum = some k → n ≤ k

def Range (maximum : Option Nat) (target : Nat) (s : State) :=
  (∀ a, read s.steps 0 = some a → Fits maximum a.pay) ∧
  (∃ a, read s.steps (s.steps.length-1) = some a ∧ a.get ≤ target)

variable {cfg : Config} {f : Observe} {s : State} {i n k target budget : Nat}
  {maximum : Option Nat} {steps : List Cache}

theorem within (h : ¬exceeds maximum s 0) : Fits maximum s.amount.pay := by
  rw [exceeds_iff] at h
  exact fun k eq => Nat.le_of_not_gt (fun bad => h ⟨rfl,k,eq,bad⟩)

theorem local_bounds (c : Contracts cfg f) (inside : i < s.steps.length)
    (live : (reverseStep cfg f maximum s i budget).reason = none) :
    let z := reverseStep cfg f maximum s i budget
    Change s z i ∧ z.amount.get ≤ budget ∧ (i = 0 → Fits maximum z.amount.pay) := by
  unfold reverseStep at live ⊢
  obtain ⟨ok,pos,choice⟩ := adjusted live
  have old := changed c.stored (by decide : Dir.reverse ≠ .valid) inside ok
  have low := c.reverse (ask s i .reverse budget) rfl ok
  change (invoke f s i .reverse budget).amount.get ≤ budget at low
  rcases choice with ⟨same,no,_⟩|⟨rfl,cap,rfl,_,again,same⟩|⟨no,diff,again,same⟩
  · rw [same]
    exact ⟨old,low,fun e => within (e ▸ no)⟩
  · rw [same]
    let z := invoke f s 0 .reverse budget
    obtain ⟨good,_,eq⟩ := input_ok.mp again
    have hit : Change z (supply cfg f z cap) 0 :=
      changed (s:={z with sandbox := cfg.base}) (i:=0) (d:=.forward) (target:=cap)
        c.stored (by decide) (show 0 < z.steps.length by rw [old.1];exact inside) good
    have cached : (ask {z with sandbox:=cfg.base} 0 .forward cap).prior.amount = some z.amount := by
      simp only [ask]
      have prev : read z.steps 0 = some z.amount := old.2.2
      simp only [StrandPath.read,Option.bind_eq_some] at prev
      obtain ⟨a,h,eq'⟩ := prev
      simp [h,eq']
    have small := c.forward _ _ rfl cached good
    rw [inputLimit] at again ⊢
    dsimp only at again ⊢
    rw [require_same again]
    refine ⟨outer old hit,Nat.le_trans small low,?_⟩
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
    have fits : i = 0 → Fits maximum (repeatAt cfg f z i).amount.pay := by
      rintro rfl k e
      exact Nat.le_trans (c.retry s budget ok pos diff again) (within no k e)
    rw [retry] at again ⊢
    dsimp only at again ⊢
    rw [require_same again]
    exact ⟨outer old hit,Nat.le_trans (Nat.le_of_eq eq) low,fits⟩

theorem reverse_last (c : Contracts cfg f) (inside : i < s.steps.length)
    (endBound : (i = s.steps.length - 1 ∧ budget ≤ target) ∨
      (i < s.steps.length - 1 ∧
        ∃ a, read s.steps (s.steps.length - 1) = some a ∧ a.get ≤ target))
    (ok : (reverseStep cfg f maximum s i budget).reason = none) :
    let z := reverseStep cfg f maximum s i budget
    ∃ a, read z.steps (z.steps.length-1) = some a ∧ a.get ≤ target := by
  obtain ⟨hit,low,_⟩ := local_bounds c inside ok
  dsimp only
  rw [hit.1]
  rcases endBound with ⟨last,lo⟩|⟨early,a,h,upper⟩
  · rw [← last]
    exact ⟨_,hit.2.2,Nat.le_trans low lo⟩
  · exact ⟨a,by rw [StrandPath.read,hit.2.1 _ (by omega)];exact h,upper⟩

theorem reverse_pass (c : Contracts cfg f) (inside : i < s.steps.length)
    (endBound : (i = s.steps.length - 1 ∧ budget ≤ target) ∨
      (i < s.steps.length - 1 ∧
        ∃ a, read s.steps (s.steps.length - 1) = some a ∧ a.get ≤ target))
    (ok : (descend cfg f maximum (i+1) s budget).reason = none) :
    Range maximum target (descend cfg f maximum (i+1) s budget) := by
  induction i generalizing s budget with
  | zero =>
    obtain ⟨live,_⟩ := down.mp ok
    rw [descending live,descend]
    obtain ⟨hit,_,goal⟩ := local_bounds c inside live
    refine ⟨?_,reverse_last c inside endBound live⟩
    intro a h
    rw [hit.2.2] at h
    exact (Option.some.inj h) ▸ goal rfl
  | succ i ih =>
    obtain ⟨live,next⟩ := down.mp ok
    rw [descending live]
    have eq := (local_bounds c inside live).1.1
    exact ih (by omega) (.inr ⟨by omega,reverse_last c inside endBound live⟩) next

theorem forward_pass (c : Contracts cfg f)
    (bound : Range maximum target s) (pos : 0 < i)
    (len : i+n = s.steps.length) (ok : (ascend f n s i budget).reason = none) :
    Range maximum target (ascend f n s i budget) := by
  induction n generalizing s i budget with
  | zero => exact bound
  | succ n ih =>
    obtain ⟨step,next⟩ := up.mp ok
    rw [ascending step]
    obtain ⟨live,_,_⟩ := forward_ok.mp step
    have hit := changed c.stored (by decide : Dir.forward ≠ .valid)
      (by omega : i < s.steps.length) live
    rw [same step] at next ⊢
    have eq := hit.1
    refine ih ⟨?_,?_⟩ (by omega) (by omega) next
    · intro a h
      rw [StrandPath.read,hit.2.1 _ (by omega)] at h
      exact bound.1 a h
    · obtain ⟨a,prior,old⟩ := bound.2
      rw [eq]
      by_cases last : s.steps.length - 1 = i
      · rw [last] at prior ⊢
        simp only [StrandPath.read,Option.bind_eq_some] at prior
        obtain ⟨u,h,ha⟩ := prior
        have cached : (ask s i .forward budget).prior.amount = some a := by simp [ask,h,ha]
        have small := c.forward _ _ rfl cached live
        exact ⟨_,hit.2.2,Nat.le_trans small old⟩
      exact ⟨a,by rw [StrandPath.read,hit.2.1 _ last];exact prior,old⟩

theorem walk_bound (c : Contracts cfg f) (ok : (walk cfg steps maximum target f).reason = none) :
    Range maximum target (walk cfg steps maximum target f) := by
  unfold walk at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · contradiction
  next ne =>
    rw [if_neg ne]
    split at ok
    · contradiction
    next no =>
      rw [if_neg no]
      have pos : 0 < steps.length := by simpa [List.length_pos_iff] using ne
      let z := descend cfg f maximum steps.length (init cfg steps) target
      have live : z.reason = none := resume_live ok
      have len : z.steps.length = steps.length := by
        obtain ⟨_,h⟩ := StrandInvariant.reverse_pass (s:=init cfg steps) (i:=steps.length)
          (budget:=target) (target:=target) (size:=steps.length) c.stored
          ⟨rfl,Nat.le_refl _,.nil _ _⟩ live
        exact h.1
      have before : Range maximum target z := by
        unfold z
        conv => arg 3;arg 4;rw [← Nat.sub_add_cancel pos]
        apply reverse_pass c
        · exact Nat.sub_lt pos (by decide)
        · exact .inl ⟨rfl,Nat.le_refl _⟩
        · rw [Nat.sub_add_cancel pos];exact live
      change (resume f steps.length z).reason = none at ok
      change Range maximum target (resume f steps.length z)
      cases lim : z.limit with
      | none => rw [kept live lim];exact before
      | some p =>
        obtain ⟨j,q⟩ := p
        rw [resumed live lim] at ok ⊢
        by_cases large : steps.length ≤ j+1
        · rw [Nat.sub_eq_zero_of_le large,ascend];exact before
        exact forward_pass c before (by omega) (by omega) ok

theorem bounds (c : Contracts cfg f) (ok : (run cfg steps maximum target f).success = true) :
    let z := run cfg steps maximum target f
    Fits maximum z.amount.pay ∧ z.amount.get ≠ 0 ∧ z.amount.get ≤ target := by
  obtain ⟨input,output⟩ := walk_bound c (StrandResult.success.mp ok).1
  obtain ⟨size,path,pos⟩ := StrandResult.chain c.stored ok
  have nonempty := (StrandInvariant.walk_link c.stored (StrandResult.success.mp ok).1).2.1
  obtain ⟨a,h,eq⟩ := StrandPath.first path (by omega)
  obtain ⟨b,g,eq',_⟩ := StrandPath.last path (by omega)
  obtain ⟨v,k,hi⟩ := output
  obtain rfl := Option.some.inj (k.symm.trans g)
  exact ⟨eq ▸ input a h,pos,eq' ▸ hi⟩

end XRPL.StrandBound
