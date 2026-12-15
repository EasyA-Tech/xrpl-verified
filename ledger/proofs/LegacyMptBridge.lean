import LegacyMptNumberLaw

namespace XRPL.LegacyMptBridge
open LegacyMpt LegacyMptSend LegacyMptNumber LegacyMptResult
open MptEndpoint (one ceiling)
open LegacyMptPolicy (project lower)
open LegacyMptBalance (Sound)

def observe (g : Gates) (x : Request) (s : Sheet) (f : Facts) (m : Nat → Option Nat) : Facts :=
  {f with send := fun n => ((charge g x s f m n).map Edit.code).getD 0}

structure Context where
  view : MptEndpointGuard.View
  seq : Nat
  state : Sheet
  deposit : Int
  mode : IouAmount.Mode
  inherited : Option Activation.Rules

def read (r : Activation.Rules) (t : Context) (x : Request) : Facts :=
  let c := config r t.mode t.inherited
  provide c x (project r t.view t.seq x {deposit := t.deposit})

def collect (r : Activation.Rules) (t : Context) (x : Request) : Nat → Option Nat :=
  fun n => multiply (config r t.mode t.inherited) n (read r t x).rate

def actual (r : Activation.Rules) (t : Context) (x : Request) : Outcome :=
  execute (ofRules r) x t.state (read r t x) (collect r t x)

def facts (r : Activation.Rules) (t : Context) (x : Request) : Facts :=
  observe (ofRules r) x t.state (read r t x) (collect r t x)

variable {g : Gates} {x : Request} {f : Facts} {s : Sheet} {m : Nat → Option Nat}
    {r : Activation.Rules} {t : Context} {other : Nat}

theorem observe_eq (g : Gates) (x : Request) (s : Sheet) (f : Facts) (m : Nat → Option Nat) :
    (run g x (observe g x s f m)).attempted = (run g x f).attempted := by
  have e : gate x (observe g x s f m) = gate x f := rfl
  have a : quote g x (observe g x s f m) = quote g x f := rfl
  simp only [run,e,a]
  split
  · rfl
  cases q : quote g x f with
  | deliver n =>
    dsimp only [finish]
    repeat' split
    all_goals rfl
  | _ => rfl

theorem observed (defined : ∀ n, (run g x f).attempted = some n →
    (charge g x s f m n).isSome = true) :
    (execute g x s f m).result = run g x (observe g x s f m) := by
  have eq : gate x (observe g x s f m) = gate x f := rfl
  have a : quote g x (observe g x s f m) = quote g x f := rfl
  cases p : (run g x f).attempted with
  | none =>
    rw [execute,p]
    simp only [run,eq,a]
    split
    · rfl
    cases h : quote g x f with
    | deliver n =>
      rw [attempted_iff.mpr ⟨by omega,h⟩] at p
      contradiction
    | _ => rfl
  | some n =>
    obtain ⟨e,k⟩ := Option.isSome_iff_exists.mp (defined n p)
    rw [attempted_eq (show (run g x (observe g x s f m)).attempted = some n by rw [observe_eq,p])]
    simp [execute,p,k,observe]

theorem defined_fixed (fix : g.cleanup = true) (p : one ≤ rate x f)
    (w : 0 < x.want) (b : x.budget ≤ ceiling) (s : Sheet) (m : Nat → Option Nat) :
    ∀ n, (run g x f).attempted = some n → (charge g x s f m n).isSome = true := by
  intro n h
  rw [LegacyMptBalance.exact_pay fix p w b h]
  unfold send
  repeat' split
  all_goals rfl

theorem at_least (r : Activation.Rules) (t : Context) (x : Request) :
    one ≤ rate x (read r t x) := lower r t.view t.seq x {deposit := t.deposit}

theorem fixed (fix : (ofRules r).cleanup = true) (w : 0 < x.want)
    (b : x.budget ≤ ceiling) (t : Context) :
    (actual r t x).result = run (ofRules r) x (facts r t x) :=
  observed (defined_fixed fix (at_least r t x) w b _ _)

theorem account (fix : (ofRules r).cleanup = true) (w : 0 < x.want)
    (b : x.budget ≤ ceiling) (good : Sound t.state other) :
    Sound (actual r t x).state other :=
  LegacyMptBalance.fixed_conserved good fix (at_least r t x) w b _

theorem spent (fix : (ofRules r).cleanup = true) (w : 0 < x.want)
    (b : x.budget ≤ ceiling) (good : Sound t.state other)
    (both : holders x = true) (distinct : x.source ≠ x.destination)
    (ok : (run (ofRules r) x (facts r t x)).code = 0) :
    ∃ n, (run (ofRules r) x (facts r t x)).attempted = some n ∧ 0 < n ∧ n ≤ x.want ∧
      let z := (actual r t x).state
      let pay := MptEndpoint.ceil n (facts r t x).rate
      n ≤ pay ∧ pay ≤ x.budget ∧ z.outstanding + (pay - n) = t.state.outstanding ∧
      z.source.getD 0 + pay = t.state.source.getD 0 ∧
      z.destination.getD 0 = t.state.destination.getD 0 + n := by
  have done := ((retired fix x _).2.mp ok)
  rw [←fixed fix w b t] at done
  obtain ⟨n,j,h⟩ := LegacyMptBalance.fixed_fee good fix (at_least r t x) w b both distinct
    (legacy := collect r t x) done
  exact ⟨n,(observe_eq _ _ _ _ _).trans j,h⟩

end XRPL.LegacyMptBridge
