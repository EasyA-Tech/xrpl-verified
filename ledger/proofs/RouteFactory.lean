import RouteStamp
import RoutePermissions
import MptEndpointPath
import XrpEndpointPath
import StepPolicyHistory

/-! A common set of seen books and direct assets across all four
    step factories. Ledger reads are functions of the construction context. -/
namespace XRPL.RouteFactory
open RouteBuild (Step Make)
open FlowInterface (Query)
open OfferCreate (Asset)
open StepPolicyCheck (Seen)
open Activation (Rules enabled)

structure Frame where
  query : Query
  defaultPath : Bool
  before : List Step
  last : Bool
  deriving Repr, DecidableEq

structure Env where
  rules : Rules
  xrp : Frame → Nat → XrpEndpointPath.Facts
  mpt : Frame → Nat → Nat → Nat → Nat → MptEndpoint.Facts
  direct : Frame → Nat → Nat → Nat → RouteDirect.Facts
  book : Frame → Asset → Asset → StepPolicyCheck.Facts

def policy (c : Frame) : StepPolicy.Policy :=
  {src := c.query.source, dst := c.query.destination, crossing := c.query.mode != .payment,
   defaultPath := c.defaultPath, limit := c.query.threshold.getD 0,
   prevSrc := c.before.getLast?.bind RouteDirect.source,
   prevBook := (c.before.getLast?.bind RouteDirect.book).isSome}

def item (e : Env) (c : Frame) (a b : Asset) : StepPolicyHistory.Item :=
  let f := e.book c a b
  ⟨policy c,⟨a,b,c.query.deliver,!c.before.isEmpty⟩,
   {f with first := c.before.isEmpty, mptV2 := enabled e.rules AmendmentTable.featureMPTokensV2.id}⟩

def issued (e : Env) (c : Frame) (a b k : Nat) : RouteDirect.Facts :=
  {e.direct c a b k with fix35 := enabled e.rules AmendmentTable.fixCleanup3_5_0.id}

def attempt (e : Env) (c : Frame) (s : Seen) : Step → Int × Seen
  | .book a b => StepPolicyHistory.attempt s (item e c a b)
  | .xrp a _ => XrpEndpointPath.check c.query c.before.isEmpty c.last a (e.xrp c a) s
  | .mpt a b n i =>
    MptEndpointPath.check c.query c.before c.last a b n i (e.mpt c a b n i) s
  | .direct a b k => RouteDirect.check
    (RouteDirect.context c.query c.before c.last a b k) (issued e c a b k) s

structure Log where
  before : List Step := []
  seen : Seen := {}
  codes : List Int := []
  deriving Repr, DecidableEq

def push (e : Env) (q : Query) (d last : Bool) (z : Log) (s : Step) :=
  let x := attempt e ⟨q,d,z.before,last⟩ z.seen s
  Log.mk (z.before ++ [s]) x.2 (z.codes ++ [x.1])

def prior (e : Env) (q : Query) (d : Bool) (xs : List Step) :=
  xs.foldl (push e q d false) {}

def factory (e : Env) : Make := fun q d xs last s =>
  (attempt e ⟨q,d,xs,last⟩ (prior e q d xs).seen s).1

def report (e : Env) (q : Query) (d last : Bool) (xs : List Step) (s : Step) :=
  push e q d last (prior e q d xs) s

variable {e : Env} {q : Query} {d last : Bool} {xs : List Step} {s : Step}

theorem concat (e : Env) (q : Query) (d : Bool) (xs : List Step) (s : Step) :
    prior e q d (xs ++ [s]) = report e q d false xs s := by simp [prior,report]

theorem prefix_eq (e : Env) (q : Query) (d : Bool) (xs : List Step) :
    (prior e q d xs).before = xs := by
  have all (z : Log) : (xs.foldl (push e q d false) z).before = z.before ++ xs := by
    induction xs generalizing z with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,ih];simp [push]
  exact all {}

theorem output (e : Env) (q : Query) (d last : Bool) (xs : List Step) (s : Step) :
    report e q d last xs s = ⟨xs ++ [s],
      (attempt e ⟨q,d,xs,last⟩ (prior e q d xs).seen s).2,
      (prior e q d xs).codes ++ [factory e q d xs last s]⟩ := by
  simp [report,push,prefix_eq,factory]

theorem codes (ok : RouteStamp.Open q (factory e) d xs) :
    (prior e q d xs).codes = List.replicate xs.length 0 := by
  induction ok with
  | nil => rfl
  | @snoc ys s _ _ good ih =>
    change factory e q d ys false s = 0 at good
    rw [concat,output,good,ih,List.length_append,List.length_singleton,List.replicate_succ']

theorem replay (mem : xs ∈ (RouteBuild.run q (factory e)).strands) :
    ∃ d, (prior e q d xs).codes = List.replicate xs.length 0 ∨
      ∃ ys s, xs = ys ++ [s] ∧ (report e q d true ys s).codes = List.replicate xs.length 0 := by
  obtain ⟨p,_,ok⟩ := RouteStamp.member mem
  refine ⟨p.isEmpty,?_⟩
  cases ok with
  | ongoing h => exact .inl (codes h)
  | @final ys s old yes =>
    refine .inr ⟨ys,s,rfl,?_⟩
    rw [output,yes,codes old,List.length_append,List.length_singleton,List.replicate_succ']

end XRPL.RouteFactory
