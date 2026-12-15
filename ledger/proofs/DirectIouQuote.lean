import DirectIouQuality
import IouAmountLaw

/-! Necessary and sufficient ratio calls for both quoting directions.
    The limited branches use the actual capacity for both products. -/
namespace XRPL.DirectIouQuote
open DirectIou
open IouAmount (Amount Error Config mulRatio lt Normal)
open IouAmountOrder (units lt_iff)
open IouAmountLaw (ratio_nonneg ratio_normal parity division_iff)

def Reverse (cfg : Config) (q : Nat × Nat) (d : Bool)
    (k n : Amount) (a : Cache) :=
  a.redeems = d ∧ ∃ x, mulRatio cfg n one q.2 true = .ok x ∧
    mulRatio cfg a.moved q.1 one true = .ok a.pay ∧
      ((lt k x = false ∧ a.moved = x ∧ a.get = n) ∨
       (lt k x = true ∧ a.moved = k ∧ mulRatio cfg k q.2 one false = .ok a.get))

def Forward (cfg : Config) (q : Nat × Nat) (d : Bool)
    (k n : Amount) (a : Cache) :=
  a.redeems = d ∧ ∃ x, mulRatio cfg n one q.1 false = .ok x ∧
    mulRatio cfg a.moved q.2 one false = .ok a.get ∧
      ((lt k x = false ∧ a.moved = x ∧ a.pay = n) ∨
       (lt k x = true ∧ a.moved = k ∧ mulRatio cfg k q.1 one true = .ok a.pay))

def Whole (a : Amount) := Normal a ∧ 0 ≤ a.mantissa

def Good (a : Cache) := Whole a.pay ∧ Whole a.moved ∧ Whole a.get

variable {cfg : Config} {q : Nat × Nat} {d : Bool}
  {k n x y : Amount} {a : Cache} {m b : Nat}

theorem reverse_iff : quoted cfg q d k n = .ok a ↔ Reverse cfg q d k n a := by
  rcases a with ⟨p,s,g,debt⟩
  cases h : mulRatio cfg n one q.2 true with
  | error => simp [quoted,h,Reverse,Bind.bind,Except.bind]
  | ok desired =>
    simp [quoted,h,Reverse,Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases lim : lt k desired with
    | false =>
      cases fee : mulRatio cfg desired q.1 one true <;>
        simp [fee,lim]
      all_goals try solve | intros;subst_vars;simp_all
      all_goals constructor
      all_goals intro h; obtain ⟨_,_,_,_⟩ := h <;> subst_vars <;> simp_all
    | true =>
      cases fee : mulRatio cfg k q.1 one true <;> cases deliver : mulRatio cfg k q.2 one false <;>
        simp [fee,deliver,lim]
      all_goals try solve | intros;subst_vars;simp_all
      all_goals constructor
      all_goals intro h; obtain ⟨_,_,_,_⟩ := h <;> subst_vars <;> simp_all

theorem forward_iff : offered cfg q d k n = .ok a ↔ Forward cfg q d k n a := by
  rcases a with ⟨p,s,g,debt⟩
  cases h : mulRatio cfg n one q.1 false with
  | error => simp [offered,h,Forward,Bind.bind,Except.bind]
  | ok desired =>
    simp [offered,h,Forward,Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases lim : lt k desired with
    | false =>
      cases out : mulRatio cfg desired q.2 one false <;>
        simp [out,lim]
      all_goals try solve | intros;subst_vars;simp_all
      all_goals constructor
      all_goals intro h; obtain ⟨_,_,_,_⟩ := h <;> subst_vars <;> simp_all
    | true =>
      cases fee : mulRatio cfg k q.1 one true <;> cases deliver : mulRatio cfg k q.2 one false <;>
        simp [fee,deliver,lim]
      all_goals try solve | intros;subst_vars;simp_all
      all_goals constructor
      all_goals intro h; obtain ⟨_,_,_,_⟩ := h <;> subst_vars <;> simp_all

theorem nonneg (h : Whole x) : 0 ≤ units x := Int.not_lt.mp (fun e => Int.not_lt.mpr h.2
  ((IouAmountOrder.sign x).1.mp e))

theorem ratio (h : Whole x) (ok : mulRatio cfg x m b d = .ok y) : Whole y :=
  ⟨ratio_normal ok,ratio_nonneg h.2 ok⟩

theorem cap (h : Normal k) (ok : Normal x) (le : lt k x = false) : units x ≤ units k :=
  Int.not_lt.mp (fun bad => Bool.false_ne_true (le.symm.trans ((lt_iff h ok).mpr bad)))

theorem reverse_good (hk : Whole k) (hn : Whole n) (ok : Reverse cfg q d k n a) :
    Good a ∧ units a.moved ≤ units k := by
  obtain ⟨_,x,h,fee,choice⟩ := ok
  rcases choice with ⟨le,move,amt⟩|⟨_,move,out⟩
  · have moved := ratio hn h
    have used : Whole a.moved := move ▸ moved
    exact ⟨⟨ratio used fee,used,amt ▸ hn⟩,move ▸ cap hk.1 moved.1 le⟩
  have used : Whole a.moved := move ▸ hk
  exact ⟨⟨ratio used fee,used,ratio hk out⟩,by rw [move];exact Int.le_refl _⟩

theorem forward_good (hk : Whole k) (hn : Whole n) (ok : Forward cfg q d k n a) :
    Good a ∧ units a.moved ≤ units k := by
  obtain ⟨_,x,h,out,choice⟩ := ok
  rcases choice with ⟨le,move,amt⟩|⟨_,move,fee⟩
  · have moved := ratio hn h
    have used : Whole a.moved := move ▸ moved
    exact ⟨⟨amt ▸ hn,used,ratio used out⟩,move ▸ cap hk.1 moved.1 le⟩
  have used : Whole a.moved := move ▸ hk
  exact ⟨⟨ratio hk fee,used,ratio used out⟩,by rw [move];exact Int.le_refl _⟩

def lower (k n : Amount) := if lt k n then k else n

theorem at_parity (hk : Normal k) (hn : Normal n) (cfg : Config) (d : Bool) :
    let m := lower k n
    quoted cfg (one,one) d k n = .ok ⟨m,m,m,d⟩ ∧
    offered cfg (one,one) d k n = .ok ⟨m,m,m,d⟩ := by
  have kp := parity cfg hk (by decide : 0 < one)
  have np := parity cfg hn (by decide : 0 < one)
  cases limit : lt k n <;> simp [reverse_iff,forward_iff,lower,Reverse,Forward,kp,np,limit]

theorem minimum (hk : Normal k) (hn : Normal n) :
    units (lower k n) = min (units k) (units n) := by
  simp only [lower,lt_iff hk hn]
  split <;> omega

theorem inside (hk : Normal k) (hn : Normal n) : Normal (lower k n) ∧ lt k (lower k n) = false := by
  have legal : Normal (lower k n) := by rw [lower];split <;> assumption
  refine ⟨legal,?_⟩
  rw [← Bool.not_eq_true,lt_iff hk legal,minimum hk hn];omega

end XRPL.DirectIouQuote
