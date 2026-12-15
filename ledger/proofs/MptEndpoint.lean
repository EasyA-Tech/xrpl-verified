import StepPolicyCheck
import Exchange

/-! MPT endpoint consistency, liquidity, quality and amount execution.
    A true debt bit means that the source redeems. -/
namespace XRPL.MptEndpoint
open StepPolicyCheck (Seen add)
open OfferCreate (Asset)

def one : Nat := 1000000000
def ceiling : Nat := 2^63-1

structure Context where
  src : Nat
  dst : Nat
  sequence : Nat
  issuer : Nat
  strandSrc : Nat
  strandDst : Nat
  deliver : Asset
  first : Bool
  last : Bool
  previous : Bool
  prevBook : Option Asset
  crossing : Bool
  deriving DecidableEq, Repr

structure Facts where
  existsSrc : Bool := true
  globalLock : Bool := false
  individual : Bool := false
  vault : Bool := false
  authSrc : Int := 0
  authDst : Int := 0
  frozen : Bool := false
  transfer : Int := 0
  trade : Int := 0
  funds : Int := 0
  maximum : Option Nat := none
  prevQuality : Nat := one
  prevRev : Bool := false
  prevFwd : Bool := false
  rate : Nat := one
  create : Int := 0
  send : Int := 0
  wide : Bool := false
  deriving DecidableEq, Repr

structure Cache where
  pay : Nat
  moved : Nat
  get : Nat
  redeems : Bool
  deriving DecidableEq, Repr

structure Result where
  cache : Cache
  created : Bool
  sent : Option Nat
  code : Int
  deriving DecidableEq, Repr

def asset (c : Context) : Asset := .mpt c.sequence c.issuer

def direct (c : Context) :=
  asset c == c.deliver && (c.first || (c.previous && c.prevBook.isNone))

def holders (c : Context) :=
  direct c && c.strandSrc != c.issuer && c.strandDst != c.issuer

def holder (c : Context) := if c.first then c.src else c.dst

def allowed (c : Context) (f : Facts) : Int :=
  if direct c then
    if holders c then
      if f.frozen then 192 else f.transfer
    else 0
  else f.trade

def payment (c : Context) (f : Facts) : Int :=
  if c.src ≠ c.issuer ∧ f.authSrc ≠ 0 then f.authSrc else
  if c.dst ≠ c.issuer ∧ f.authDst ≠ 0 then f.authDst else
  if allowed c f ≠ 0 then allowed c f else
  if !c.previous && decide (f.funds ≤ 0) then 128 else 0

def early (c : Context) (f : Facts) (s : Seen) : Int :=
  if c.src = 0 ∨ c.dst = 0 ∨ c.src = c.dst then -291 else
  if !f.existsSrc then -96 else
  if !(c.last && c.first) && ((c.first && f.globalLock) || f.individual || f.vault)
    then -84 else
  if asset c ∈ s.books ∧ (c.previous = false ∨ ∃ b, c.prevBook = some b ∧ b ≠ asset c)
    then -290 else 0

def first (c : Context) (s : Seen) :=
  if c.first then {s with direct0 := add (asset c) s.direct0} else s

def mark (c : Context) (s : Seen) :=
  if c.last then {(first c s) with direct1 := add (asset c) s.direct1} else first c s

def late (c : Context) (f : Facts) : Int :=
  if !c.first && !c.last then -291 else
  if (c.src = c.issuer ↔ c.dst = c.issuer) then -291 else
  if c.crossing then 0 else payment c f

def check (c : Context) (f : Facts) (s : Seen) : Int × Seen :=
  if early c f s ≠ 0 then (early c f s,s) else
  if c.first ∧ asset c ∈ s.direct0 then (-290,s) else
  if c.last ∧ asset c ∈ s.direct1 then (-290,first c s) else
  (late c f,mark c s)

def maxFlow (c : Context) (f : Facts) : Int × Bool :=
  if c.src ≠ c.issuer then (f.funds,true) else
  match f.maximum with
  | none => (0,false)
  | some n => (if c.previous then n else f.funds,false)

def debt (c : Context) (old : Option Cache) (forward : Bool) :=
  if forward then (old.map Cache.redeems).getD (c.src != c.issuer)
  else c.src != c.issuer

def quality (c : Context) (f : Facts) (redeems prevRedeems : Bool) :=
  if redeems then
    if c.previous then max f.prevQuality one else one
  else if prevRedeems then f.rate else one

def rate (c : Context) (f : Facts) (forward : Bool) :=
  quality c f (maxFlow c f).2 (c.previous && (if forward then f.prevFwd else f.prevRev))

def adjust (old next : Cache) (wide : Bool) : Cache :=
  if old.pay < next.pay ∧ next.pay - old.pay > 1 ∧ (old.pay = 0 ∨ wide = true)
    then next
  else {next with moved := min next.moved old.moved,get := min next.get old.get}

def clear (d : Bool) : Cache := ⟨0,0,0,d⟩

def dry (d : Bool) : Result := ⟨clear d,false,none,0⟩

def sendWithCreate (c : Context) (f : Facts) (a : Cache) : Result :=
  let create := c.crossing && c.last
  if create ∧ f.create ≠ 0 then ⟨clear a.redeems,true,none,f.create⟩ else
  ⟨if f.send = 0 then a else clear a.redeems,create,some a.moved,f.send⟩

def floor (inAmt q : Nat) := (Exchange.deliverable inAmt q).toNat
def ceil (out q : Nat) := (Exchange.charge out q).toNat

def limit (c : Context) (f : Facts) (amount : Nat) :=
  min amount (min (maxFlow c f).1.toNat (floor ceiling (rate c f false)))

def reverse (c : Context) (f : Facts) (amount : Nat) :=
  let (n,d) := maxFlow c f
  if n ≤ 0 then dry d else
  let out := limit c f amount
  sendWithCreate c f ⟨ceil out (rate c f false),out,out,d⟩

def quote (capacity amount q : Nat) (d : Bool) : Option Cache :=
  let src := floor amount q
  if ceiling < src then none else
  if src ≤ capacity then some ⟨amount,src,src,d⟩ else
  let cost := ceil capacity q
  if ceiling < cost then none else some ⟨cost,capacity,capacity,d⟩

def execute (c : Context) (f : Facts) (old : Cache) (d : Bool) (z : Option Cache) :=
  match z with
  | none => dry d
  | some a => sendWithCreate c f (adjust old a f.wide)

def forward (c : Context) (f : Facts) (old : Cache) (amount : Nat) :=
  let (n,d) := maxFlow c f
  if n ≤ 0 then dry d else
  execute c f old d (quote n.toNat amount (rate c f true) d)

def validate (c : Context) (f : Facts) (old : Option Cache) (amount : Nat) : Bool × Result :=
  match old with
  | none => (false,dry (c.src != c.issuer))
  | some a =>
    let z := forward c f a amount
    (decide ((z.cache.moved : Int) ≤ (maxFlow c f).1) &&
      a.pay == z.cache.pay && a.get == z.cache.get,z)

theorem maximum (c : Context) (f : Facts) :
    (maxFlow c f).2 = (c.src != c.issuer) := by
  unfold maxFlow
  (repeat' split) <;> simp_all

end XRPL.MptEndpoint
