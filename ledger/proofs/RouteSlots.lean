import RouteSeen
import FlowInterfaceIntegral
import ReachableMix

/-! Use the constructed strands as the source of indexed engine calls.
    Each receipt has an actual route, with one cache slot per step. -/
namespace XRPL.RouteSlots
open FlowInterface (Query Job Packet query)
open FlowInterfaceIntegral (World flow current)
open RouteFactory (Env factory)
open RouteBuild (Step)
open FlowRound (Request)

structure Services where
  quality : Job → Nat → Nat → List Step → Option Nat
  curve : Job → Nat → Nat → List Step → Option StrandSelectLimit.Curve
  observer : Job → Request → List Step → Strand.Observe
  price : Job → Request → BookStep.Amounts → Nat
  near : Job → Request → Nat → Bool
  cleanup : Job → FlowCleanup.Query
  fallback : Job → FlowInterface.Engine
  debug : Bool

def routes (e : Env) (q : Query) := (RouteBuild.run q (factory e)).strands

def slot (e : Env) (j : Job) (i : Nat) : List Step :=
  ((routes e (query j.base j.packet))[i]?).getD []

def source (e : Env) (w : Services) (j : Job) : FlowStrand.Source :=
  ⟨fun n v i => w.quality j n v (slot e j i),
   fun n v i => w.curve j n v (slot e j i),
   fun q =>
     let xs := slot e j q.index
     ⟨⟨j.input.native,j.output.native,w.debug,q.view⟩,
       List.replicate xs.length {},w.observer j q xs⟩,
   w.price j,w.near j⟩

def world (e : Env) (w : Services) : World :=
  ⟨RouteBuild.build (factory e),fun j => FlowStrand.market (source e w j),w.cleanup,w.fallback⟩

def execute (e : Env) (w : Services) (base : Nat) (x : Packet) :=
  flow e.rules (world e w) base x

def request (e : Env) (w : Services) (base : Nat) (x : Packet) := current (world e w) base x

def state (e : Env) (w : Services) (base : Nat) (x : Packet) :=
  (FlowInterfaceIntegral.exit e.rules (world e w) (request e w base x)).state

variable {e : Env} {w : Services} {base : Nat} {x : Packet} {i k : Nat} {f : FlowEngine.Fill}

theorem selected (ok : i ∈ (request e w base x).slots) :
    (routes e (query base x))[i]? = some (slot e (request e w base x) i) ∧
    slot e (request e w base x) i ∈ routes e (query base x) := by
  have lt : i < (routes e (query base x)).length := List.mem_range.mp ok
  change (routes e (query base x))[i]? = some (((routes e (query base x))[i]?).getD []) ∧
    ((routes e (query base x))[i]?).getD [] ∈ routes e (query base x)
  rw [List.getElem?_eq_getElem lt]
  exact ⟨rfl,List.getElem_mem _⟩

theorem distinct (a : i ∈ (request e w base x).slots) (b : k ∈ (request e w base x).slots)
    (eq : slot e (request e w base x) i = slot e (request e w base x) k) : i = k := by
  have l : i < (routes e (query base x)).length := List.mem_range.mp a
  have r : k < (routes e (query base x)).length := List.mem_range.mp b
  have ne : (routes e (query base x)).Nodup := RouteOrder.nodup .. 
  have h := (selected a).1.trans ((congrArg some eq).trans (selected b).1.symm)
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,Option.some.injEq] at h
  have diff := List.pairwise_iff_getElem.mp ne
  rcases Nat.lt_trichotomy i k with less|same|more
  · exact (diff i k l r less h).elim
  · exact same
  exact (diff k i r l more h.symm).elim

theorem entered (h : f ∈ (state e w base x).saved) :
    f.request.index ∈ (request e w base x).slots ∧ f.quote.success = true ∧
    f.quote = FlowStrand.answer (source e w (request e w base x)) f.request := by
  let j := request e w base x
  have a := FlowAccounting.accounts (FlowInterfaceIntegral.config e.rules x)
    (FlowStrand.market (source e w j)) (w.cleanup j) base j.slots
  obtain ⟨mem,yes,_,eq,_⟩ := a.fills f h
  exact ⟨mem,yes,eq⟩

theorem receipt (h : f ∈ (state e w base x).saved) :
    let j := request e w base x
    let route := slot e j f.request.index
    let q := query base x
    route ≠ [] ∧ (RouteSeen.out route).Nodup ∧
      (∃ z, RouteChain.follow (RouteChain.beginAt q) route = some z ∧ RouteChain.done q z) ∧
      ∃ p ∈ RouteResult.paths q, RouteStamp.Finished q (factory e) p.isEmpty route := by
  have hit := (selected (entered h).1).2
  obtain ⟨ne,path,_⟩ := RouteResult.chain hit
  exact ⟨ne,RouteSeen.unique hit,path,RouteStamp.member hit⟩

end XRPL.RouteSlots
