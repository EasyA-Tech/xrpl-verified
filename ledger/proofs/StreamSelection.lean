import StreamFilter

/-! Selection of the first eligible offer within the remaining step budget. -/
namespace XRPL.StreamSelection
open Stream
open OfferCreate (Amount)
open Activation (Rules)
variable {r : Rules} {b : Book} {limit n : Nat} {t : Tip} {a : Amount} {c : Int}
  {xs pre rest : List Tip}

def Skipped (r : Rules) (b : Book) (t : Tip) :=
  ∃ why permanent, judge r b t = .skip why permanent

def First (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip)
    (t : Tip) (d : Decision) :=
  ∃ pre rest, xs = pre ++ t::rest ∧ n+pre.length < limit ∧
    (∀ u ∈ pre, Skipped r b u) ∧ judge r b t = d

def Halt (d : Decision) : Prop :=
  match d with
  | .fail _ | .accept _ => True
  | .skip .. => False

def final (t : Tip) (d : Decision) : Int × Option Tip × Option Amount :=
  match d with
  | .fail c => (c,none,none)
  | .accept a => (1,some t,some a)
  | .skip .. => (0,none,none)

def outcome (z : Result) := (z.status,z.tip,z.funds)

theorem raw (yes : valid b = true) :
    (run r b n limit xs).raw = xs.head?.map Tip.quality := by simp [run,yes]

theorem invalid (no : valid b = false) : run r b n limit xs = done n := by
  simp [run,no]

theorem overflow (yes : valid b = true) (full : limit ≤ n) :
    run r b n limit (t::xs) = {done n with raw := some t.quality} := by
  simp [run,yes,walk,full,done,unique]

theorem first_outcome {d : Decision} (good : valid b = true)
    (eq : xs = pre ++ t::rest) (budget : n+pre.length < limit)
    (passed : ∀ u ∈ pre, Skipped r b u) (hit : judge r b t = d) (stops : Halt d) :
    outcome (run r b n limit xs) = final t d ∧
    (run r b n limit xs).counter = n+pre.length+1 := by
  subst xs
  simp only [run,good,if_true,outcome]
  induction pre generalizing n with
  | nil =>
    have room : ¬n ≥ limit := by simp at budget;omega
    cases d <;> simp [Halt] at stops <;> simp [walk,room,hit,final,done]
  | cons u tail ih =>
    obtain ⟨⟨why,perm,skip⟩,more⟩ := List.forall_mem_cons.mp passed
    have room : ¬n ≥ limit := by omega
    have ready := ih (n := n+1) (by simp at budget;omega) more
    simp only [List.cons_append,walk,if_neg room,skip,advance,List.length_cons]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ready

theorem terminal (yes : valid b = true) {d : Decision} (first : First r b n limit xs t d)
    (stop : Halt d) : outcome (run r b n limit xs) = final t d := by
  obtain ⟨_,_,e,room,all,hit⟩ := first
  exact (first_outcome yes e room all hit stop).1

theorem earlier {d : Decision} (skip : Skipped r b t)
    {u : Tip} (next : First r b (n+1) limit xs u d) : First r b n limit (t::xs) u d := by
  obtain ⟨pre,tail,rfl,room,ok,hit⟩ := next
  exact ⟨t::pre,tail,rfl,by simp;omega,List.forall_mem_cons.mpr ⟨skip,ok⟩,hit⟩

theorem alternative (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    outcome (walk r b limit n xs) = (0,none,none) ∨
    ∃ t d, First r b n limit xs t d ∧ Halt d ∧ outcome (walk r b limit n xs) = final t d := by
  induction xs generalizing n with
  | nil => exact .inl rfl
  | cons t xs ih =>
    by_cases no : n ≥ limit
    · left;rw [walk,if_pos no];rfl
    have room : n+([] : List Tip).length < limit := by simp;omega
    rw [walk,if_neg no]
    cases h : judge r b t with
    | skip why perm =>
      have prior : Skipped r b t := ⟨why,perm,h⟩
      rcases ih (n+1) with zero|⟨u,d,first,halts,done⟩
      · exact .inl zero
      · exact .inr ⟨u,d,earlier prior first,halts,done⟩
    | accept a => exact .inr ⟨t,.accept a,⟨[],xs,rfl,room,by simp,h⟩,trivial,rfl⟩
    | fail c => exact .inr ⟨t,.fail c,⟨[],xs,rfl,room,by simp,h⟩,trivial,rfl⟩

theorem classified (r : Rules) (b : Book) (n limit : Nat) (xs : List Tip) :
    outcome (run r b n limit xs) = (0,none,none) ∨
    (valid b = true ∧
      ∃ t d, First r b n limit xs t d ∧ Halt d ∧ outcome (run r b n limit xs) = final t d) := by
  cases yes : valid b with
  | false => left;rw [invalid yes];rfl
  | true =>
    simp only [true_and,eq_self]
    simp only [run,yes,if_true,outcome]
    exact alternative r b n limit xs

theorem selected : (run r b n limit xs).tip = some t ↔
    valid b = true ∧ ∃ pre rest a, xs = pre ++ t::rest ∧ n+pre.length < limit ∧
      (∀ u ∈ pre, Skipped r b u) ∧ judge r b t = .accept a := by
  constructor
  · intro tip
    rcases classified r b n limit xs with zero|⟨ok,u,d,first,halt,last⟩
    · simp [outcome,tip] at zero
    cases d with
    | skip => contradiction
    | fail => simp [outcome,tip,final] at last
    | accept a =>
      obtain ⟨pre,rest,eq,room,all,hit⟩ := first
      have eqt : t = u := Option.some.inj (tip.symm.trans (congrArg Prod.fst (Prod.mk.inj last).2))
      exact ⟨ok,pre,rest,a,eqt.symm ▸ eq,room,all,eqt.symm ▸ hit⟩
  · rintro ⟨ok,pre,rest,a,eq,room,all,hit⟩
    have endState := (first_outcome ok eq room all hit trivial).1
    exact congrArg Prod.fst (Prod.mk.inj endState).2

theorem accepted : (run r b n limit xs).status = 1 ↔
    valid b = true ∧ ∃ t a, First r b n limit xs t (.accept a) := by
  constructor
  · intro code
    rcases classified r b n limit xs with zero|⟨ok,u,d,first,halt,last⟩
    · simp [outcome,code] at zero
    cases d with
    | skip => contradiction
    | fail c =>
      obtain ⟨_,_,_,_,_,hit⟩ := first
      rcases StreamFilter.failed hit with rfl|rfl <;> simp [outcome,code,final] at last
    | accept a => exact ⟨ok,u,a,first⟩
  · rintro ⟨ok,t,a,first⟩
    exact (Prod.mk.inj (terminal ok first trivial)).1

theorem failed (nonzero : c ≠ 0) (notOne : c ≠ 1) :
    (run r b n limit xs).status = c ↔ valid b = true ∧ ∃ t, First r b n limit xs t (.fail c) := by
  constructor
  · intro code
    rcases classified r b n limit xs with zero|⟨ok,u,d,first,halt,last⟩
    · exact (nonzero (code.symm.trans (Prod.mk.inj zero).1)).elim
    cases d with
    | skip => contradiction
    | fail c' =>
      have eq : c = c' := code.symm.trans (Prod.mk.inj last).1
      exact ⟨ok,u,eq.symm ▸ first⟩
    | accept a => exact (notOne (code.symm.trans (Prod.mk.inj last).1)).elim
  · rintro ⟨ok,t,first⟩
    exact (Prod.mk.inj (terminal ok first trivial)).1

end XRPL.StreamSelection
