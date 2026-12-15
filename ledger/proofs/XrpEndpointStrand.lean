import XrpEndpointSend
import StrandBound

/-! Lift the XRP endpoint to the common strand request interface.
Identifiers for mutable views remain supplied by the caller. -/
namespace XRPL.XrpEndpointStrand
open Strand (Request Reply Observe Cache Config)
open XrpEndpointSend (State balance)
open XrpEndpoint (Step validate)
open BookStep (Amounts)

structure Source where
  endpoint : Step
  load : Nat → State
  store : Nat → State → Nat

def old (q : Request) := q.prior.amount.map Amounts.pay

def output (s : Source) (q : Request) :=
  XrpEndpointSend.run (s.load q.sandbox) s.endpoint q.amount (old q)

def valid (s : Source) (q : Request) :=
  validate s.endpoint (balance (s.load q.sandbox) s.endpoint) q.amount (old q)

def reply (s : Source) (q : Request) : Reply :=
  if q.dir = .valid then
    let z := valid s q
    ⟨⟨q.amount,z.2⟩,⟨q.prior.amount,0,false⟩,q.sandbox,q.funds,[],none,false,z.1⟩
  else
    let z := output s q
    let cache : Cache := ⟨z.cache.map (fun x => ⟨x,x⟩),0,false⟩
    ⟨⟨z.amount,z.amount⟩,cache,s.store q.sandbox z.update.state,q.funds,[],none,false,true⟩

def observe (src : Nat → Source) : Observe := fun q => reply (src q.index) q

def mixed (src : Nat → Option Source) (other : Observe) : Observe := fun q =>
  match src q.index with
  | some s => reply s q
  | none => other q

variable {q : Request} {s : Source} {src : Nat → Source}
  {m : Nat → Option Source} {other : Observe} {a : Amounts}

theorem caching (ordinary : q.dir ≠ .valid) :
    (reply s q).cache.amount = some (reply s q).amount := by
  have retained := (XrpEndpointSend.no_fee (s.load q.sandbox) s.endpoint q.amount (old q)).2.1
  change (output s q).cache = some (output s q).amount at retained
  simp [reply,ordinary,retained]

theorem coherent (src : Nat → Source) : StrandPath.Coherent (observe src) :=
  fun _ ordinary _ => caching ordinary

theorem combined (h : StrandPath.Coherent other) :
    StrandPath.Coherent (mixed m other) := by
  intro req ordinary
  cases eq : m req.index with
  | some x => simp only [mixed,eq]; exact fun _ => caching ordinary
  | none => simp only [mixed,eq]; exact h req ordinary

theorem bookkeeping (s : Source) (q : Request) :
    (reply s q).funds = q.funds ∧ (reply s q).permanent = [] ∧
    (reply s q).cache.used = 0 ∧ (reply s q).cache.inactive = false ∧
    Strand.failure (reply s q) = none := by
  unfold reply
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unit_rate (ordinary : q.dir ≠ .valid) :
    (reply s q).amount.pay = (reply s q).amount.get ∧
    (reply s q).amount.get ≤ q.amount := by
  simp only [reply,if_neg ordinary,output]
  exact ⟨trivial,(XrpEndpointSend.no_fee ..).2.2⟩

theorem reverse (dir : q.dir = .reverse) : (reply s q).amount.get ≤ q.amount :=
  (unit_rate (by simp [dir])).2

theorem forward (dir : q.dir = .forward) (within : q.amount ≤ a.get) :
    (reply s q).amount.get ≤ a.get :=
  Nat.le_trans (unit_rate (by simp [dir])).2 within

theorem repeated (cfg : Config) (w : Strand.State) (i : Nat) :
    (StrandReverse.repeatAt cfg (observe src) w i).amount.pay ≤ w.amount.get := by
  let req := Strand.ask {w with sandbox := cfg.base,funds := cfg.base} i .reverse w.amount.get
  have h := unit_rate (q := req) (s := src i) (by change Strand.Dir.reverse ≠ .valid; decide)
  exact Nat.le_trans (Nat.le_of_eq h.1) h.2

theorem retry_cap (cfg : Config) (w : Strand.State) (target : Nat) :
    let z := Strand.invoke (observe src) w 0 .reverse target
    (StrandReverse.repeatAt cfg (observe src) z 0).amount.pay ≤ z.amount.pay := by
  let req := Strand.ask w 0 .reverse target
  let z := Strand.invoke (observe src) w 0 .reverse target
  have eq : z.amount.pay = z.amount.get :=
    (unit_rate (q := req) (s := src 0) (by change Strand.Dir.reverse ≠ .valid; decide)).1
  exact Nat.le_trans (repeated cfg z 0) (Nat.le_of_eq eq.symm)

theorem validated (dir : q.dir = .valid) :
    (reply s q).sandbox = q.sandbox ∧ (reply s q).cache.amount = q.prior.amount ∧
    ((reply s q).valid = true ↔ q.prior.amount.isSome = true ∧
      (s.endpoint.last = true ∨ q.amount ≤ balance (s.load q.sandbox) s.endpoint)) := by
  simp [reply,dir,valid,XrpEndpoint.valid_iff,old]

theorem chain {cfg : Config} {steps : List Cache} {maximum : Option Nat} {target : Nat}
    (h : StrandPath.Coherent other)
    (ok : (Strand.run cfg steps maximum target (mixed m other)).success = true) :
    let z := Strand.walk cfg steps maximum target (mixed m other)
    let a := (Strand.run cfg steps maximum target (mixed m other)).amount
    z.steps.length = steps.length ∧
      StrandPath.Path z.steps 0 z.steps.length a.pay a.get ∧ a.get ≠ 0 :=
  StrandResult.chain (combined h) ok

end XRPL.XrpEndpointStrand
