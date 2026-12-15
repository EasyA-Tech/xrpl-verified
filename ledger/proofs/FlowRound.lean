import FlowFinish
import StrandSelect
import StrandSelectLimit

/-! One pass of multi-strand flow over indexed non-null strands.
    A quote is the projection of one strand result plus the observed
    encoded quality and relative-distance check. -/
namespace XRPL.FlowRound
open BookStep (Amounts)
open FlowFinish (Terms)

structure Request where
  serial : Nat
  view : Nat
  index : Nat
  multi : Bool
  maximum : Option Nat
  target : Nat
  deriving Repr, DecidableEq

structure Quote where
  success : Bool
  amount : Amounts
  view : Nat
  permanent : List Nat
  used : Nat
  inactive : Bool
  quality : Nat
  near : Bool
  deriving Repr, DecidableEq

structure Market where
  quality : Nat → Option Nat
  curve : Nat → Option StrandSelectLimit.Curve
  quote : Request → Quote

structure Config where
  terms : Terms
  fix35 : Bool
  v2 : Bool
  deriving Repr, DecidableEq

structure Context where
  cfg : Config
  market : Market
  serial : Nat
  view : Nat
  maximum : Option Nat
  remaining : Nat
  considered : Nat
  active : List Nat

def prepare (cfg : Config) (m : Market) (serial view : Nat) (maximum : Option Nat)
    (remaining considered : Nat) (next : List Nat) : Context :=
  ⟨cfg,m,serial,view,maximum,remaining,considered,
    StrandSelect.activate m.quality cfg.terms.limit next⟩

def target (c : Context) : Nat :=
  match c.active,c.cfg.terms.limit with
  | [i],some limit => StrandSelectLimit.limitOut c.cfg.v2 true (c.market.curve i) c.remaining limit
  | _,_ => c.remaining

def request (c : Context) (i : Nat) : Request :=
  ⟨c.serial,c.view,i,decide (1 < c.active.length),c.maximum,target c⟩

def gate (c : Context) (i : Nat) : Bool :=
  c.cfg.terms.mode == .payment || StrandSelect.allows c.cfg.terms.limit (c.market.quality i)

def response (c : Context) (i : Nat) := c.market.quote (request c i)

def price (c : Context) (q : Quote) : Bool :=
  StrandSelect.allows c.cfg.terms.limit (some q.quality) || (target c != c.remaining && q.near)

def retry (c : Context) (q : Quote) : Bool :=
  decide (1 < c.active.length) && decide (c.considered < 1500) &&
    !q.inactive && !q.permanent.isEmpty && c.cfg.fix35

inductive Decision
  | skip | rerank | accept
  deriving Repr, DecidableEq

def judge (c : Context) (i : Nat) : Decision :=
  if gate c i then
    let q := response c i
    if !q.success || q.amount.get == 0 then
      if retry c q then .rerank else .skip
    else if price c q then .accept else .skip
  else .skip

structure Result where
  visited : List Nat
  next : List Nat
  best : Option Nat
  retried : Bool
  deriving Repr, DecidableEq

def scan (c : Context) : List Nat → Result
  | [] => ⟨[],[],none,false⟩
  | i::xs =>
    match judge c i with
    | .skip =>
      let s := scan c xs
      {s with visited := i::s.visited}
    | .rerank => ⟨[i],i::xs,none,true⟩
    | .accept => ⟨[i],if (response c i).inactive then xs else i::xs,some i,false⟩

def result (c : Context) := scan c c.active
def tried (c : Context) := (result c).visited.filter (gate c)
def answers (c : Context) := (tried c).map (response c)
def winner (c : Context) := (result c).best.map (response c)
def removed (c : Context) := (answers c).flatMap Quote.permanent
def used (c : Context) := ((answers c).map Quote.used).sum
def count (c : Context) := (c.considered + used c) % (2^32)
def stop (c : Context) :=
  !(result c).retried && ((result c).best.isNone || decide (1500 ≤ count c))

theorem limited (c : Context) : target c ≤ c.remaining := by
  unfold target
  split
  · exact StrandSelectLimit.le_remaining .. 
  exact Nat.le_refl _

theorem price_iff {c : Context} {q : Quote} {n : Nat} (yes : c.cfg.terms.limit = some n) :
    price c q = true ↔ q.quality ≤ n ∨ target c ≠ c.remaining ∧ q.near = true := by
  simp [price,StrandSelect.allows,yes]

end XRPL.FlowRound
