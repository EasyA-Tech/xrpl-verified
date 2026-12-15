import RouteBuild
import StepPolicyCheck
import XrpEndpoint

/-! DirectStepI construction on observed trust-line and AMM checks.
    Ordered failures include the partially advanced seen sets. -/
namespace XRPL.RouteDirect
open RouteBuild (Step)
open FlowInterface (Query)
open StepPolicyCheck (Seen)
open OfferCreate (Asset)

structure Sides where
  low : Bool
  high : Bool
  deriving Repr, DecidableEq

structure Line where
  auth : Sides
  ripple : Sides
  zero : Bool
  owed : Int
  limit : Int
  deriving Repr, DecidableEq

structure Facts where
  existsSrc : Bool
  requireAuth : Bool
  line : Option Line
  incoming : Option Sides
  freeze : XrpEndpoint.Freeze
  transfer : Int
  fix35 : Bool
  fromAmm : Bool
  authorize : Nat → Asset → Int

structure Context where
  src : Nat
  dst : Nat
  currency : Nat
  before : List Step
  last : Bool
  crossing : Bool
  deriving Repr, DecidableEq

def side (a b : Nat) (p : Sides) := if a > b then p.high else p.low

def source : Step → Option Nat
  | .direct a .. | .mpt a .. => some a
  | _ => none

def book : Step → Option Asset
  | .book _ b => some b
  | _ => none

def previous (c : Context) := c.before.getLast?.bind source
def priorBook (c : Context) := c.before.getLast?.bind book

def start (c : Context) : Asset := .issue c.currency c.src
def finish (c : Context) : Asset := .issue c.currency c.dst

def ripple (c : Context) (f : Facts) : Int :=
  match previous c with
  | none => 0
  | some prev =>
    match f.incoming,f.line with
    | some a,some b =>
      if side c.src prev a && side c.src c.dst b.ripple then -90 else 0
    | _,_ => -94

def payment (c : Context) (f : Facts) : Int :=
  match f.line with
  | none => -94
  | some l =>
    if f.requireAuth && !side c.src c.dst l.auth && l.zero then -95
    else if (priorBook c).isSome && side c.src c.dst l.ripple then -90
    else if l.owed ≤ 0 ∧ l.limit ≤ -l.owed then 128 else 0

def freeze (c : Context) (f : Facts) : Int :=
  if c.last && c.before.isEmpty then 0
  else
    let frozen := XrpEndpoint.checkFreeze c.src c.dst f.freeze
    if frozen ≠ 0 then frozen else f.transfer

def auth (c : Context) (f : Facts) : Int :=
  if !f.fix35 then 0 else if f.fromAmm then f.authorize c.dst (start c)
  else f.authorize c.src (finish c)

def early (c : Context) (f : Facts) (s : Seen) : Int :=
  if c.src = 0 ∨ c.dst = 0 ∨ c.src = c.dst then -291
  else if !f.existsSrc then -96
  else if freeze c f ≠ 0 then freeze c f
  else if ripple c f ≠ 0 then ripple c f
  else if start c ∈ s.books ∧ (c.before = [] ∨ (priorBook c).any (· != start c)) then -290
  else 0

def late (c : Context) (f : Facts) :=
  if auth c f ≠ 0 then auth c f
  else if c.crossing then 0 else payment c f

def mark (c : Context) (s : Seen) : Seen :=
  {s with direct0 := start c :: s.direct0,direct1 := finish c :: s.direct1}

def check (c : Context) (f : Facts) (s : Seen) : Int × Seen :=
  if early c f s ≠ 0 then (early c f s,s)
  else if start c ∈ s.direct0 then (-290,s)
  else if finish c ∈ s.direct1 then (-290,{s with direct0 := start c :: s.direct0})
  else (late c f,mark c s)

def context (q : Query) (xs : List Step) (last : Bool) (a b currency : Nat) : Context :=
  ⟨a,b,currency,xs,last,q.mode != .payment⟩

variable {c : Context} {f : Facts} {s : Seen}

theorem accepts : (check c f s).1 = 0 ↔ early c f s = 0 ∧
    start c ∉ s.direct0 ∧ finish c ∉ s.direct1 ∧ auth c f = 0 ∧
    (c.crossing = false → payment c f = 0) := by
  unfold check late
  (repeat' split) <;> simp_all

theorem changed (h : (check c f s).1 = 0) :
    (check c f s).2 = mark c s := by
  obtain ⟨e,a,b,_⟩ := accepts.mp h
  simp [check,e,a,b]

end XRPL.RouteDirect
