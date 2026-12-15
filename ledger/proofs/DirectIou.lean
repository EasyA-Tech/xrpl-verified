import IouAmount

/-! DirectStep.cpp control and arithmetic on canonical IOU amounts. A true
    debt bit denotes redemption. Sent amounts are the arguments to the
    no-fee helper, whose returned code is discarded at these call sites. -/
namespace XRPL.DirectIou
open IouAmount (Amount Config Error lt signum add sub mulRatio zero)

def one : Nat := 1000000000
def tiny : Amount := ⟨10^15,-24⟩

structure Context where
  src : Nat
  dst : Nat
  currency : Nat
  previous : Bool
  last : Bool
  crossing : Bool
  deriving Repr, DecidableEq

structure Line where
  lowIn : Option Nat := none
  highIn : Option Nat := none
  lowOut : Option Nat := none
  highOut : Option Nat := none
  deriving Repr, DecidableEq

structure Facts where
  line : Option Line := none
  owed : Amount := zero
  limit : Amount := zero
  prevQuality : Nat := one
  prevRev : Bool := false
  prevFwd : Bool := false
  rate : Nat := one
  deriving Repr, DecidableEq

structure Cache where
  pay : Amount
  moved : Amount
  get : Amount
  redeems : Bool
  deriving Repr, DecidableEq

structure Result where
  cache : Cache
  sent : Option Amount
  issuer : Nat
  deriving Repr, DecidableEq

def debt (f : Facts) (old : Option Cache) (forward : Bool) :=
  let dir := decide (0 < signum f.owed)
  if forward then (old.map Cache.redeems).getD dir else dir

def maxFlow (cfg : Config) (c : Context) (f : Facts) (desired : Amount) :
    Except Error (Amount × Bool) :=
  if c.crossing && c.last then .ok (desired,false) else
  if 0 < signum f.owed then .ok (f.owed,true) else
  match add cfg f.limit f.owed with
  | .error e => .error e
  | .ok x => .ok (x,false)

def field (c : Context) (l : Line) (incoming : Bool) : Option Nat :=
  if incoming then (if c.dst < c.src then l.lowIn else l.highIn)
  else (if c.src < c.dst then l.lowOut else l.highOut)

def quality (c : Context) (f : Facts) (incoming : Bool) :=
  if c.crossing || c.src == c.dst then one else
  let x := (f.line.bind (fun l => field c l incoming)).getD 0
  if x = 0 then one else x

def pair (c : Context) (f : Facts) (redeems prevRedeems : Bool) :=
  if redeems then
    (if c.previous then max f.prevQuality (quality c f false) else one,one)
  else
    let dst := quality c f true
    (if prevRedeems then f.rate else one,if c.last then min dst one else dst)

def qualities (c : Context) (f : Facts) (redeems forward : Bool) :=
  pair c f redeems (c.previous && (if forward then f.prevFwd else f.prevRev))

def upper (c : Context) (f : Facts) (old : Option Cache) (prevRedeems : Bool) :=
  let dir := debt f old true
  (pair c f dir prevRedeems,dir)

def wide (x y : Int) : Bool :=
  decide ((x < 0 ↔ y < 0) ∧ 9097271247288403 * StepNearBinary.cast y.natAbs ≤
    2^53 * StepNearBinary.cast x.natAbs)

def clamp (old next : Cache) : Cache :=
  {next with
    moved := if lt next.moved old.moved then next.moved else old.moved
    get := if lt next.get old.get then next.get else old.get}

def replace (old next : Cache) (diff : Amount) :=
  lt tiny diff && (next.pay.exponent != old.pay.exponent || old.pay.mantissa == 0 ||
    wide next.pay.mantissa old.pay.mantissa)

def adjust (cfg : Config) (old next : Cache) : Except Error Cache :=
  if lt old.pay next.pay then
    match sub cfg next.pay old.pay with
    | .error e => .error e
    | .ok diff => .ok (if replace old next diff then next else clamp old next)
  else .ok (clamp old next)

def dry (c : Context) (d : Bool) : Result :=
  ⟨⟨zero,zero,zero,d⟩,none,if d then c.dst else c.src⟩

def send (c : Context) (a : Cache) : Result :=
  ⟨a,some a.moved,if a.redeems then c.dst else c.src⟩

def quoted (cfg : Config) (q : Nat × Nat) (d : Bool) (capacity target : Amount) :
    Except Error Cache := do
  let desired ← mulRatio cfg target one q.2 true
  let limited := lt capacity desired
  let movement := if limited then capacity else desired
  let pay ← mulRatio cfg movement q.1 one true
  if limited then
    let actual ← mulRatio cfg movement q.2 one false
    return ⟨pay,movement,actual,d⟩
  return ⟨pay,movement,target,d⟩

def offered (cfg : Config) (q : Nat × Nat) (d : Bool) (capacity budget : Amount) :
    Except Error Cache := do
  let desired ← mulRatio cfg budget one q.1 false
  let limited := lt capacity desired
  let movement := if limited then capacity else desired
  let pay ← if limited then mulRatio cfg capacity q.1 one true else pure budget
  let actual ← mulRatio cfg movement q.2 one false
  return ⟨pay,movement,actual,d⟩

def reverse (cfg : Config) (c : Context) (f : Facts) (amount : Amount) :
    Except Error Result := do
  let z ← maxFlow cfg c f amount
  if signum z.1 ≤ 0 then return dry c z.2
  let a ← quoted cfg (qualities c f z.2 false) z.2 z.1 amount
  return send c a

def propagate (cfg : Config) (c : Context) (f : Facts) (z : Amount × Bool)
    (old : Cache) (budget : Amount) : Except Error Result := do
  if signum z.1 ≤ 0 then return dry c z.2
  let a ← offered cfg (qualities c f z.2 true) z.2 z.1 budget
  let value ← adjust cfg old a
  return send c value

def forward (cfg : Config) (c : Context) (f : Facts) (old : Cache) (amount : Amount) :
    Except Error Result := do
  let z ← maxFlow cfg c f old.moved
  propagate cfg c f z old amount

def valid (capacity : Amount) (old next : Cache) :=
  !lt capacity next.moved && StepNear.checkNear old.pay next.pay && StepNear.checkNear old.get next.get

def validate (cfg : Config) (c : Context) (f : Facts) (old : Option Cache) (amount : Amount) :
    Except Error (Bool × Option Result) := do
  let some prev := old | return (false,none)
  let z ← maxFlow cfg c f prev.moved
  let out ← propagate cfg c f z prev amount
  return (valid z.1 prev out.cache,some out)

theorem missing (cfg : Config) (c : Context) (f : Facts) (n : Amount) :
    validate cfg c f none n = .ok (false,none) := rfl

end XRPL.DirectIou
