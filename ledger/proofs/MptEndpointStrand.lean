import MptEndpointBound
import ReachableMix

/-! MPT amounts and cache projection at the strand boundary. -/
namespace XRPL.MptEndpointStrand
open MptEndpoint MptEndpointRun MptEndpointBound
open Strand (Request Reply Observe Config)
open BookStep (Amounts)

structure Source where
  endpoint : Context
  load : Request → Facts
  store : Request → Result → Nat
  caught : Request → Option (Nat × Option Amounts) := fun _ => none

def amounts (a : Cache) : Amounts := ⟨a.pay,a.get⟩

def restore (c : Context) (a : Amounts) : Cache :=
  ⟨a.pay,a.get,a.get,c.src != c.issuer⟩

def commit (s : Source) (q : Request) (z : Result) (valid : Bool) : Reply :=
  ⟨amounts z.cache,⟨some (amounts z.cache),0,false⟩,s.store q z,q.funds,[],none,false,valid⟩

def diagnostic (s : Source) (q : Request) : Reply :=
  match q.prior.amount with
  | none => ⟨⟨0,0⟩,{},q.sandbox,q.funds,[],none,false,false⟩
  | some a =>
    match s.caught q with
    | some (view,previous) => ⟨⟨0,0⟩,⟨previous,0,false⟩,view,q.funds,[],none,false,false⟩
    | none =>
      let z := validate s.endpoint (s.load q) (some (restore s.endpoint a)) q.amount
      commit s q z.2 z.1

def reply (s : Source) (q : Request) : Reply :=
  match q.dir with
  | .reverse => commit s q (reverse s.endpoint (s.load q) q.amount) true
  | .forward =>
    let old := restore s.endpoint (q.prior.amount.getD ⟨0,0⟩)
    commit s q (forward s.endpoint (s.load q) old q.amount) true
  | .valid => diagnostic s q

def observe (src : Nat → Source) : Observe := fun q => reply (src q.index) q

def Rates (src : Nat → Source) := ∀ q : Request, one ≤ ((src q.index).load q).rate

variable {c : Context} {f : Facts} {s : Source} {q : Request} {a : Amounts}
    {src : Nat → Source} {cfg : Config}

theorem restore_eq {z : Cache} (link : MptEndpointCache.Linked z)
    (d : z.redeems = (c.src != c.issuer)) : restore c (amounts z) = z := by
  unfold MptEndpointCache.Linked at link
  cases z; simp_all [restore,amounts]

theorem reverse_cache (ok : one ≤ f.rate) (c : Context) (n : Nat) :
    let z := (reverse c f n).cache
    restore c (amounts z) = z := by
  obtain ⟨_,link,_,_,d,_⟩ := reverse_bound ok c n
  exact restore_eq link (d.trans (maximum c f))

theorem forward_cache (ok : one ≤ f.rate) {n : Nat} (fit : n ≤ ceiling) (c : Context) (a : Amounts) :
    let z := (forward c f (restore c a) n).cache
    restore c (amounts z) = z := by
  obtain ⟨_,_,_,d,link,_⟩ := forward_bound ok fit c (restore c a)
  exact restore_eq (link rfl) (d.trans (maximum c f))

theorem caching (ordinary : q.dir ≠ .valid) :
    (reply s q).cache.amount = some (reply s q).amount := by
  cases h : q.dir <;> simp [reply,h,commit] <;> contradiction

theorem coherent (src : Nat → Source) : StrandPath.Coherent (observe src) :=
  fun _ ordinary _ => caching ordinary

theorem bookkeeping (s : Source) (q : Request) :
    (reply s q).funds = q.funds ∧ (reply s q).permanent = [] ∧
      (reply s q).cache.used = 0 ∧ (reply s q).cache.inactive = false ∧
      Strand.failure (reply s q) = none := by
  unfold reply diagnostic
  (repeat' split) <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem caught {view : Nat} {saved : Option Amounts} (dir : q.dir = .valid)
    (prior : q.prior.amount = some a) (failed : s.caught q = some (view,saved)) :
    (reply s q).valid = false ∧ (reply s q).amount.get = 0 ∧
    (reply s q).sandbox = view ∧ (reply s q).cache.amount = saved := by
  simp [reply,diagnostic,dir,prior,failed]

theorem diagnostic_iff (dir : q.dir = .valid) :
    (reply s q).valid = true ↔
      ∃ x, q.prior.amount = some x ∧ s.caught q = none ∧
      let z := (forward s.endpoint (s.load q) (restore s.endpoint x) q.amount).cache
      (z.moved : Int) ≤ (maxFlow s.endpoint (s.load q)).1 ∧ x.pay = z.pay ∧ x.get = z.get := by
  cases old : q.prior.amount <;> cases exc : s.caught q <;>
    simp [reply,dir,diagnostic,old,exc,commit,valid_iff,restore]

theorem requested (dir : q.dir = .reverse) (ok : one ≤ (s.load q).rate) :
    (reply s q).amount.get ≤ q.amount := by
  simp only [reply,dir]
  exact (reverse_bound ok s.endpoint q.amount).2.2.1

theorem capped (dir : q.dir = .forward) (prior : q.prior.amount = some a)
    (within : q.amount ≤ a.pay) (ok : one ≤ (s.load q).rate) :
    (reply s q).amount.get ≤ a.get := by
  simp only [reply,dir,prior,Option.getD_some]
  exact clamp (old:=restore s.endpoint a) within ok s.endpoint

theorem retry_cap (cfg : Config) (ok : Rates src) (initial : (src 0).endpoint.previous = false)
    (w : Strand.State) (target : Nat) :
    let z := Strand.invoke (observe src) w 0 .reverse target
    (StrandReverse.repeatAt cfg (observe src) z 0).amount.pay ≤ z.amount.pay := by
  let req := Strand.ask w 0 .reverse target
  let z := Strand.invoke (observe src) w 0 .reverse target
  let next := Strand.ask {z with sandbox := cfg.base,funds := cfg.base} 0 .reverse z.amount.get
  exact first_retry (f:=(src 0).load req) (ok next) initial target

theorem contracts (cfg : Config) (ok : Rates src) (initial : (src 0).endpoint.previous = false) :
    Reachable.Local cfg (observe src) :=
  ⟨coherent src,fun q dir _ => requested dir (ok q),
    fun q dir _ prior _ within _ => capped dir prior within (ok q),
    fun w t _ _ _ _ => retry_cap cfg ok initial w t⟩

theorem chain {steps : List Strand.Cache} {maximum : Option Nat} {target : Nat}
    (ok : (Strand.run cfg steps maximum target (observe src)).success = true) :
    let z := Strand.walk cfg steps maximum target (observe src)
    let a := (Strand.run cfg steps maximum target (observe src)).amount
    z.steps.length = steps.length ∧
      StrandPath.Path z.steps 0 z.steps.length a.pay a.get ∧ a.get ≠ 0 :=
  StrandResult.chain (coherent src) ok

theorem budget {steps : List Strand.Cache} {maximum : Option Nat} {target : Nat}
    (rates : Rates src) (initial : (src 0).endpoint.previous = false)
    (ok : (Strand.run cfg steps maximum target (observe src)).success = true) :
    let z := Strand.run cfg steps maximum target (observe src)
    StrandBound.Fits maximum z.amount.pay ∧ z.amount.get ≠ 0 ∧ z.amount.get ≤ target :=
  ReachableForward.bounds (contracts cfg rates initial) ok

theorem reached {steps : List Strand.Cache} {maximum : Option Nat} {target : Nat}
    (rates : Rates src) (initial : (src 0).endpoint.previous = false)
    (member : q ∈ (Strand.run cfg steps maximum target (observe src)).trace)
    (dir : q.dir = .forward) :
    ∃ a, q.prior.amount = some a ∧ q.amount ≤ a.pay ∧ (observe src q).amount.get ≤ a.get := by
  obtain ⟨x,h,_,le⟩ := ReachableForward.trace (contracts cfg rates initial) member dir
  exact ⟨x,h,le,capped dir h le (rates q)⟩

theorem mixed (rates : Rates src) (initial : (src 0).endpoint.previous = false)
    (mpt : Nat → Bool) {other : Observe} (ok : Reachable.Local cfg other) :
    Reachable.Local cfg (ReachableMix.mix mpt (observe src) other) :=
  ReachableMix.local_mix _ (contracts cfg rates initial) ok

end XRPL.MptEndpointStrand
