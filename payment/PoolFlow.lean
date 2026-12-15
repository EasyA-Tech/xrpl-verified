import PoolOffer

/-! AMMLiquidity and per-payment iteration state. Encoded Quality
    orders prices in reverse. A lower encoded cost is preferred. -/
namespace XRPL.PoolFlow
open PoolOffer (Offer Pair)
open PoolSwap (Kind swapIn swapOut scaleBy scaleFib)
open IouAmount (Config)

structure Context where
  account : Nat
  multi : Bool
  used : Bool
  iters : Nat
  deriving DecidableEq, Repr

structure Pool where
  ki : Kind
  ko : Kind
  owner : Nat
  fee : Nat
  initial : Pair
  deriving DecidableEq, Repr

structure Facts where
  config : Config
  fixed : Bool
  quality : Pair → Nat
  near : Nat → Nat → Bool
  change : Pair → Nat → Nat → Option (Option Pair)

def mark (c : Context) := {c with used := true}
def clear (c : Context) := {c with used := false}
def update (c : Context) :=
  {c with used := false,iters := if c.used then (c.iters+1) % 65536 else c.iters}
def reached (c : Context) := decide (30 ≤ c.iters)

def fib : List Nat :=
  [1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,
    1597,2584,4181,6765,10946,17711,28657,46368,75025,121393,
    196418,317811,514229,832040,1346269]

def first (p : Pool) (cfg : Config) : Option Pair := do
  let x ← scaleBy cfg p.ki p.initial.pay 25 (-5) .up
  let y ← swapIn cfg.scale p.ki p.ko p.initial.pay p.initial.get x p.fee
  return ⟨x,y⟩

def sequence (p : Pool) (c : Context) (cfg : Config) (b : Pair) : Option Pair := do
  let a ← first p cfg
  if c.iters = 0 then return a
  let n ← fib[c.iters-1]?
  let y ← scaleFib cfg p.ko a.get n
  if !IouAmount.lt y b.get then none else
  let x ← swapOut cfg.scale p.ki p.ko b.pay b.get y p.fee
  return ⟨x,y⟩

def create (p : Pool) (c : Context) (b a : Pair) (q : Nat) : Offer :=
  ⟨p.ki,p.ko,p.owner,a,b,q,p.fee,c.multi⟩

def largest (p : Pool) (c : Context) (f : Facts) (b : Pair) : Option Offer := do
  let y ← scaleBy f.config p.ko b.get 99 (-2) .down
  if y.mantissa ≤ 0 ∨ IouAmount.lt y b.get = false then none else
  let x ← swapOut f.config.scale p.ki p.ko b.pay b.get y p.fee
  return create p c b ⟨x,y⟩ (f.quality b)

def select (p : Pool) (c : Context) (f : Facts) (b : Pair) (clob : Option Nat) :
    Option Offer := do
  if c.multi then
    let a ← sequence p c f.config b
    if clob.any (fun q => decide (q < f.quality a)) then none
    else return create p c b a (f.quality a)
  else
    match clob with
    | none => largest p c f b
    | some q =>
      let changed ← f.change b q p.fee
      match changed with
      | some a => return create p c b a (f.quality a)
      | none =>
        if !f.fixed then none else
        let o ← largest p c f b
        if f.quality o.amounts < q then return o else none

def better (f : Facts) (b : Pair) (clob : Option Nat) :=
  clob.all (fun q => decide (f.quality b < q) && !f.near (f.quality b) q)

def positive (a : Pair) := decide (0 < a.pay.mantissa ∧ 0 < a.get.mantissa)

def get (p : Pool) (c : Context) (f : Facts) (balances : Pair) (clob : Option Nat) :
    Option (Option Offer) :=
  if reached c then some none
  else if balances.pay.mantissa < 0 ∨ balances.get.mantissa < 0 then none
  else if balances.pay.mantissa = 0 ∨ balances.get.mantissa = 0 then some none
  else if !better f balances clob then some none
  else some ((select p c f balances clob).filter (fun o => positive o.amounts))

theorem blocked {c : Context} (p : Pool) (f : Facts) (b : Pair) (q : Option Nat)
    (h : 30 ≤ c.iters) : get p c f b q = some none := by simp [get,reached,h]

end XRPL.PoolFlow
