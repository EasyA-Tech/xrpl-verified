import DirectIouParity
import ReachableMix

/-! Transport canonical IOUs to the strand interface in 10^(-96) units.
    The decoder supplies representable requests and full cache details.
    Missing observations are outside this transport's domain. -/
namespace XRPL.DirectIouStrand
open DirectIou DirectIouRun DirectIouQuote DirectIouBound
open IouAmount (Amount Config Normal signum Error lt)
open IouAmountOrder (units)
open DirectIouParity (Parity plain)
open Strand (Request Reply Observe)

structure Input where
  amount : Amount
  old : Cache
  deriving Repr, DecidableEq

structure Source where
  cfg : Config
  endpoint : Context
  facts : Request → Facts
  decode : Request → Option Input
  store : Request → Result → Nat

def ticks (x : Amount) := (units x).toNat

def amounts (a : Cache) : BookStep.Amounts := ⟨ticks a.pay,ticks a.get⟩

def present (s : Source) (q : Request) (v : Result) (b : Bool) : Reply :=
  let a := amounts v.cache
  ⟨a,⟨some a,0,false⟩,s.store q v,q.funds,[],none,false,b⟩

def empty (q : Request) (overflow : Bool) : Reply :=
  ⟨⟨0,0⟩,q.prior,q.sandbox,q.funds,[],none,overflow,false⟩

def ordinary (s : Source) (q : Request) (x : Input) : Except Error Result :=
  if q.dir = .reverse then reverse s.cfg s.endpoint (s.facts q) x.amount
  else forward s.cfg s.endpoint (s.facts q) x.old x.amount

def reply (s : Source) (q : Request) : Reply :=
  match s.decode q with
  | none => empty q true
  | some x =>
    if q.dir = .valid then
      match validate s.cfg s.endpoint (s.facts q) (q.prior.amount.map (fun _ => x.old)) x.amount with
      | .error _ => empty q true
      | .ok (_,none) => empty q false
      | .ok (b,some v) => present s q v b
    else
      match ordinary s q x with
      | .error _ => empty q true
      | .ok v => present s q v true

def observe (slots : Nat → Source) : Observe := fun q => reply (slots q.index) q

def Faithful (s : Source) (q : Request) (x : Input) :=
  Legal (s.facts q) ∧ Parity s.endpoint (s.facts q) ∧ Whole x.amount ∧
  ticks x.amount = q.amount ∧
    (q.dir = .forward → Good x.old ∧ q.prior.amount = some (amounts x.old))

def Ready (slots : Nat → Source) := ∀ q : Request, ∀ x,
  (slots q.index).decode q = some x → Faithful (slots q.index) q x

variable {s : Source} {q : Request} {x : Input} {slots : Nat → Source} {cfg : Config}
    {c : Context} {f : Facts} {old : Cache} {n : Amount} {v : Result}

theorem decoded (standard : q.dir ≠ .valid) (ok : Strand.failure (reply s q) = none) :
    ∃ x v, s.decode q = some x ∧ ordinary s q x = .ok v ∧ reply s q = present s q v true := by
  cases obs : s.decode q with
  | none => simp [reply,obs,empty,Strand.failure] at ok
  | some z =>
    cases h : ordinary s q z with
    | error => simp [reply,obs,standard,h,empty,Strand.failure] at ok
    | ok a => exact ⟨z,a,rfl,h,by simp [reply,obs,standard,h]⟩

theorem coherent (slots : Nat → Source) : StrandPath.Coherent (observe slots) := by
  intro t d live
  obtain ⟨_,_,_,_,eq⟩ := decoded (s:=slots t.index) d live
  rw [observe,eq]
  rfl

theorem reverse_le (legal : Legal f) (parity : Parity c f)
    (ok : reverse cfg c f n = .ok v) (hn : Whole n) :
    (amounts v.cache).pay = (amounts v.cache).get ∧ (amounts v.cache).get ≤ ticks n := by
  cases cap : maxFlow cfg c f n with
  | error => simp [reverse,cap,Bind.bind,Except.bind] at ok
  | ok z =>
    obtain ⟨k,d⟩ := z
    have hk := max_normal legal hn.1 cap
    by_cases p : 0 < signum k
    · rw [DirectIouParity.reverse_exact (parity d false) cap hk hn.1 p] at ok
      cases ok
      refine ⟨rfl,?_⟩
      change (units (lower k n)).toNat ≤ (units n).toNat
      rw [minimum hk hn.1];omega
    rcases (start cap).mp ok with ⟨_,rfl⟩|⟨h,_⟩
    · exact ⟨rfl,Nat.zero_le _⟩
    exact (p h).elim

theorem forward_le (legal : Legal f) (parity : Parity c f)
    (ok : forward cfg c f old n = .ok v) (hn : Whole n) (prev : Good old)
    (lo : ticks n ≤ ticks old.pay) :
    (amounts v.cache).get ≤ (amounts old).get := by
  cases cap : maxFlow cfg c f old.moved with
  | error => simp [forward,cap,Bind.bind,Except.bind] at ok
  | ok z =>
    obtain ⟨k,d⟩ := z
    have hk := max_normal legal prev.2.1.1 cap
    obtain ⟨_,bounded⟩ := forward_bound legal prev hn cap ok
    have paid : units v.cache.pay ≤ units old.pay := by
      have pay := nonneg prev.1
      rw [proceed cap,visit] at ok
      rcases ok with ⟨_,rfl⟩|⟨_,a,t,offered',adjusted,rfl⟩
      · exact pay
      rw [← forward_iff,parity,(at_parity hk hn.1 cfg d).2] at offered'
      cases offered'
      have h := (DirectIouCache.written adjusted).1
      change units t.pay ≤ _
      rw [h]
      change units (lower k n) ≤ _
      rw [minimum hk hn.1]
      unfold ticks at lo
      omega
    exact Int.toNat_le_toNat (bounded paid).2

theorem cost (ready : Ready slots) (dir : q.dir = .reverse)
    (live : Strand.failure (observe slots q) = none) :
    (observe slots q).amount.pay = (observe slots q).amount.get ∧
    (observe slots q).amount.get ≤ q.amount := by
  obtain ⟨x,u,h,calc',eq⟩ := decoded (s:=slots q.index) (by simp [dir]) live
  obtain ⟨legal,p,good,t,_⟩ := ready q x h
  rw [ordinary,if_pos dir] at calc'
  rw [observe,eq,← t]
  exact reverse_le legal p calc' good

theorem contracts (sc : Strand.Config) (ready : Ready slots) :
    Reachable.Local sc (observe slots) where
  stored := coherent slots
  reverse q dir live := (cost ready dir live).2
  forward q dir a prior _ within live := by
    obtain ⟨x,u,h,calc',eq⟩ := decoded (s:=slots q.index) (by simp [dir]) live
    obtain ⟨legal,p,good,t,old⟩ := ready q x h
    obtain ⟨prev,mem⟩ := old dir
    rw [prior] at mem
    cases mem
    rw [ordinary,if_neg (by simp [dir])] at calc'
    rw [observe,eq]
    exact forward_le legal p calc' good prev (by rw [t];exact within)
  retry w n := by
    intro z live _ _ success
    let first := Strand.ask w 0 .reverse n
    let next := Strand.ask {z with sandbox := sc.base,funds := sc.base} 0 .reverse z.amount.get
    have old := cost (q:=first) ready rfl live
    have fresh := cost (q:=next) ready rfl (StrandReverse.retry_ok.mp success).1
    exact Nat.le_trans (Nat.le_of_eq fresh.1) (Nat.le_trans fresh.2 (Nat.le_of_eq old.1.symm))

theorem bounds {sc : Strand.Config} {steps : List Strand.Cache} {maximum : Option Nat}
    {target : Nat} (ready : Ready slots)
    (success : (Strand.run sc steps maximum target (observe slots)).success = true) :
    let z := Strand.run sc steps maximum target (observe slots)
    StrandBound.Fits maximum z.amount.pay ∧ z.amount.get ≠ 0 ∧ z.amount.get ≤ target :=
  ReachableForward.bounds (contracts sc ready) success

end XRPL.DirectIouStrand
