import StepNear

/-! Decimal IOU amounts. Inputs are post-decoding mantissas, integer exponents and
the active Number scale and rounding mode. Arithmetic below uses mathematical
integers. IOU normalization and range errors are explicit. -/
namespace XRPL.IouAmount

abbrev Amount := StepNear.Amount
abbrev Normal := StepNear.Normal
def zero : Amount := StepNear.zero
def minPositive : Amount := ⟨10^15,-96⟩

inductive Scale where
  | small | legacy | large320 | large330
  deriving DecidableEq, Repr

inductive Mode where
  | nearest | towardZero | down | up
  deriving DecidableEq, Repr

structure Config where
  scale : Scale
  mode : Mode
  deriving DecidableEq, Repr

inductive Error where
  | division | overflow
  deriving DecidableEq, Repr

def signum (x : Amount) : Int :=
  if x.mantissa < 0 then -1 else if x.mantissa = 0 then 0 else 1

def neg (x : Amount) : Amount :=
  if x.mantissa = 0 then zero else ⟨-x.mantissa,x.exponent⟩

def lt (x y : Amount) : Bool :=
  let xn := decide (x.mantissa < 0)
  let yn := decide (y.mantissa < 0)
  if xn != yn then xn
  else if x.mantissa = 0 then y.mantissa != 0
  else if y.mantissa = 0 then false
  else if x.exponent > y.exponent then xn
  else if x.exponent < y.exponent then !xn
  else decide (x.mantissa < y.mantissa)

def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else n

def scan : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n => if n < 10 then 0 else scan t (n / 10) + 1

def floorLog (n : Nat) : Nat := scan n n

def ceilLog (n : Nat) : Nat :=
  let i := floorLog n
  if n ≤ 10^i then i else i+1

/-- Sixteen decimal guard digits and sticky bit, without the hexadecimal encoding. -/
structure Guard where
  digits : Nat
  sticky : Bool
  deriving DecidableEq, Repr

def guard (r d : Nat) (sticky : Bool := false) : Guard :=
  ⟨r * 10^16 / d, sticky || (r * 10^16 % d != 0)⟩

def nonempty (g : Guard) : Bool := g.sticky || g.digits != 0

def push (g : Guard) (digit : Nat) : Guard :=
  ⟨digit * 10^15 + g.digits / 10, g.sticky || (g.digits % 10 != 0)⟩

def pop (g : Guard) : Guard := ⟨(g.digits % 10^15)*10, g.sticky⟩

def increment (mode : Mode) (negative : Bool) (q : Nat) (g : Guard) : Bool :=
  match mode with
  | .nearest => decide (g.digits > 5*10^15 ∨
      (g.digits = 5*10^15 ∧ (g.sticky = true ∨ q % 2 = 1)))
  | .towardZero => false
  | .down => negative && nonempty g
  | .up => !negative && nonempty g

structure Slot where
  q : Nat
  e : Int
  g : Guard
  deriving DecidableEq, Repr

def drop (s : Slot) : Slot := ⟨s.q / 10, s.e + 1, push s.g (s.q % 10)⟩

def fit (k n : Nat) (e : Int) (sticky : Bool) : Slot :=
  let i := floorLog n
  let grow := k - i
  let shrink := i - k
  let t := 10^shrink
  let u := n * 10^grow
  ⟨u / t, e - (grow : Int) + shrink, guard (u % t) t sticky⟩

def carry (q : Nat) (e : Int) : Nat × Int :=
  if q = 10^16 then (10^15,e+1) else (q,e)

def pack (negative : Bool) (v : Nat × Int) : Except Error Amount :=
  if v.2 > 80 then .error .overflow
  else if v.2 < -96 then .ok zero
  else .ok ⟨signed negative v.1,v.2⟩

/-- The 16-digit normalizeToRange destination has no signed-64 cusp.
A signed input within the Number limits can be sent directly to this
stage. The exact embedding for large scales is proved separately. -/
def make (c : Config) (m e : Int) : Except Error Amount :=
  if m = 0 then .ok zero
  else
    let a := fit 15 m.natAbs e false
    let b := decide (m < 0)
    pack b (carry (a.q + (increment c.mode b a.q a.g).toNat) a.e)

def cap : Nat := 2^63 - 1

def depth (c : Config) : Nat := if c.scale = .small then 15 else 18

def corrected (c : Config) : Bool := c.scale == .large330

def liftAmount (c : Config) (a : Amount) : Amount :=
  let i := depth c - 15
  ⟨a.mantissa * (10:Int)^i, a.exponent - i⟩

def recover (floor q : Nat) (e : Int) : Nat × Int :=
  if q < floor then (q*10,e-1) else (q,e)

/-- Guard pushOverflow / doRoundUp with at most one recursive digit drop. -/
def roundWide (c : Config) (negative : Bool) (s : Slot) : Nat × Int :=
  let lo := 10^depth c
  let hi := lo*10 - 1
  let rise := increment c.mode negative s.q s.g
  if corrected c && cap ≤ s.q && s.q < cap + 3 then
    let mid := if s.q % 10 < 9 && increment c.mode negative 1 s.g &&
        (c.mode != .nearest || s.g.digits != 5*10^15 || s.g.sticky || s.q == cap+1)
      then s.q+1 else s.q
    let g := push s.g ((mid-cap)*10 / 3)
    (if increment c.mode negative s.q g then cap+3 else cap, s.e)
  else if !rise then recover lo s.q s.e
  else if s.q < hi && s.q < cap then recover lo (s.q+1) s.e
  else if c.scale = .legacy || c.scale = .small then
    recover lo ((s.q+1)/10) (s.e+1)
  else
    let a := drop s
    recover lo (a.q + (increment c.mode negative a.q a.g).toNat) a.e

def number (c : Config) (negative : Bool) (n : Nat) (e : Int)
    (sticky : Bool) : Nat × Int :=
  if n = 0 then (0, -2147483648)
  else
    let a := fit (depth c) n e sticky
    let bound := if corrected c then cap+3 else cap
    roundWide c negative (if a.q > bound then drop a else a)

def trim : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n => if n % 10 = 0 then trim t (n/10) + 1 else 0

structure Aligned where
  big : Nat
  small : Nat
  e : Int
  g : Guard
  signGuard : Bool
  deriving DecidableEq, Repr

/-- The larger exponent is first. At equal exponents, the legacy guard starts positive. -/
def align (c : Config) (x y : Amount) : Aligned :=
  let n := x.mantissa.natAbs
  let m := y.mantissa.natAbs
  let t := (x.exponent - y.exponent).toNat
  let expand := if corrected c then min 3 (t - trim t m) else 0
  let d := 10^(t - expand)
  let negative := if t > 0 then decide (y.mantissa < 0) else
    corrected c && (if n < m then decide (x.mantissa < 0)
      else decide (m < n ∧ y.mantissa < 0))
  ⟨n*10^expand, m / d, x.exponent - expand, guard (m % d) d, negative⟩

/-- After opposite-sign alignment, recover available digits while growing.
Fuel exceeds all decimal widths of normalized inputs. -/
def grow (c : Config) : Nat → Slot → Slot
  | 0, s => s
  | t+1, s =>
    let lo := 10^depth c
    let more := if corrected c then decide (s.q < lo*1000) && nonempty s.g
      else decide (s.q < lo ∧ s.q*10 ≤ cap)
    if more then grow c t ⟨s.q*10 - s.g.digits/10^15, s.e-1, pop s.g⟩ else s

def addNumbers (c : Config) (x y : Amount) : Nat × Int :=
  let a := align c x y
  if decide (x.mantissa < 0) = decide (y.mantissa < 0) then
    let s : Slot := ⟨a.big + a.small, a.e, a.g⟩
    if corrected c then number c (decide (x.mantissa < 0)) s.q s.e (nonempty s.g)
    else
      let shrunk := if s.q ≥ 10^(depth c + 1) || s.q > cap then drop s else s
      let p := roundWide c a.signGuard shrunk
      number c (decide (x.mantissa < 0)) p.1 p.2 false
  else
    let negative := if a.big > a.small then decide (x.mantissa < 0) else decide (y.mantissa < 0)
    let v := grow c 24 ⟨a.big - a.small + (a.small - a.big),a.e,a.g⟩
    let rem := nonempty v.g
    let dec := if corrected c then rem else increment c.mode a.signGuard v.q v.g
    let lo := 10^depth c
    let p := if !corrected c && dec then recover lo (v.q-1) v.e
      else (v.q - dec.toNat, v.e)
    let r := recover lo p.1 p.2
    number c negative r.1 r.2 (corrected c && rem)

def add (c : Config) (x y : Amount) : Except Error Amount :=
  if y = zero then .ok x
  else if x = zero then .ok y
  else if x.mantissa = 0 then make c y.mantissa y.exponent
  else if y.mantissa = 0 then make c x.mantissa x.exponent
  else if x = neg y then .ok zero
  else
    let a := liftAmount c x
    let b := liftAmount c y
    let r := if a.exponent < b.exponent then addNumbers c b a else addNumbers c a b
    make c (signed (lt x (neg y)) r.1) r.2

def sub (c : Config) (x y : Amount) : Except Error Amount := add c x (neg y)

structure Product where
  whole : Nat
  rest : Nat
  growBy : Nat
  deriving DecidableEq, Repr

def enlarge (u d : Nat) : Product :=
  let q := u / d
  let r := u % d
  let k := if r = 0 then 0 else 18 - ceilLog q
  let t := 10^k
  ⟨q*t + (r*t)/d, r*t % d, k⟩

structure Ratio where
  mag : Nat
  exp : Int
  hasRem : Bool
  deriving DecidableEq, Repr

def shrink (p : Product) (e : Int) : Ratio :=
  let h := ceilLog p.whole - 18
  let t := 10^h
  ⟨p.whole / t, e - p.growBy + h, p.rest != 0 || p.whole % t != 0⟩

def scaled (x : Amount) (num den : Nat) : Ratio :=
  shrink (enlarge (x.mantissa.natAbs * num) den) x.exponent

def adjust (c : Config) (negative roundUp : Bool) (r : Ratio)
    (x : Amount) : Except Error Amount :=
  if r.hasRem && (roundUp != negative) then
    if x.mantissa = 0 then .ok (if negative then neg minPositive else minPositive)
    else make c (x.mantissa + signed negative 1) x.exponent
  else .ok x

def mulRatio (c : Config) (x : Amount) (num den : Nat) (roundUp : Bool) :
    Except Error Amount :=
  if den = 0 then .error .division
  else
    let r := scaled x num den
    let negative := decide (x.mantissa < 0)
    match make c (signed negative r.mag) r.exp with
    | .error err => .error err
    | .ok z => adjust c negative roundUp r z

theorem sign_reversed (x : Amount) : signum (neg x) = -signum x := by
  unfold neg signum
  by_cases e : x.mantissa = 0
  · simp [e,zero,StepNear.zero]
  simp only [e,if_false]
  split <;> split <;> omega

end XRPL.IouAmount
