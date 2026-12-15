import DirectIouPath
import SandboxBalance

/-! directSendNoFeeIOU on distinct non-native endpoints. Existing lines
    store the low account's balance. The reserve flags and sponsors here
    are in sender/receiver order. -/
namespace XRPL.DirectIouSend
open DirectIou
open DirectIouPath (Row raw)
open IouAmount (Amount Config Error neg zero sub)
open IouAmountOrder (units)

structure Entry where
  row : Row
  senderReserve : Bool
  receiverReserve : Bool
  senderFrozen : Bool
  senderSponsor : Option Nat
  receiverSponsor : Option Nat
  low : Nat
  high : Nat
  deriving Repr, DecidableEq

structure Input where
  sender : Option Bool
  receiver : Option Bool
  low : Option Nat
  high : Option Nat
  removeLow : Bool := true
  removeHigh : Bool := true
  deriving Repr, DecidableEq

inductive Change
  | keep
  | acquire (account : Nat)
  | release (account : Nat) (sponsor : Option Nat)
  deriving Repr, DecidableEq

inductive Status
  | absent | blank | line (entry : Entry)
  deriving Repr, DecidableEq

structure Edit where
  code : Int
  status : Status
  low : Option Nat := none
  high : Option Nat := none
  ownership : Change := .keep
  credit : Option Sandbox.Event := none
  deriving Repr, DecidableEq

def posted (c : Context) (n before : Amount) : Sandbox.Event :=
  .iou c.src c.dst c.currency (units n).toNat (units before)

def oriented (c : Context) (b : Amount) := if c.dst < c.src then neg b else b

def issue (c : Context) (n : Amount) (srcRipple dstRipple : Bool) (lo hi : Nat) : Entry :=
  let high := decide (c.src > c.dst)
  let flags := if high then RouteDirect.Sides.mk (!dstRipple) (!srcRipple)
    else RouteDirect.Sides.mk (!srcRipple) (!dstRipple)
  let row := Row.mk ⟨false,false⟩ flags (if high then n else neg n) zero zero {}
  ⟨row,false,true,false,none,none,lo,hi⟩

def create (c : Context) (f : Input) (n : Amount) : Edit :=
  match f.receiver with
  | none => {code := -192,status := .absent}
  | some dst =>
    match f.low with
    | none => {code := 121,status := .blank}
    | some lo =>
      match f.high with
      | none => {code := 121,status := .blank,low := some lo}
      | some hi =>
        match f.sender with
        | none => {code := 138,status := .blank,low := some lo,high := some hi}
        | some src =>
          ⟨0,.line (issue c n src dst lo hi),some lo,some hi,.acquire c.dst,some (posted c n zero)⟩

def idle (c : Context) (t : Entry) :=
  let row := t.row
  let high := decide (c.dst < c.src)
  let limit := if high then row.highLimit else row.lowLimit
  let input := if high then row.qualities.highIn else row.qualities.lowIn
  let output := if high then row.qualities.highOut else row.qualities.lowOut
  limit.mantissa == 0 && input.getD 0 == 0 && output.getD 0 == 0

def drop (c : Context) (t : Entry) (defaultRipple : Bool) (b : Amount) :=
  0 < (raw c.src c.dst t.row).mantissa && b.mantissa ≤ 0 && t.senderReserve &&
    (RouteDirect.side c.src c.dst t.row.ripple != defaultRipple) && !t.senderFrozen && idle c t

def update (c : Context) (t : Entry) (b : Amount) (free : Bool) :=
  {t with
    row := {t.row with balance := oriented c b}
    senderReserve := t.senderReserve && !free
    senderSponsor := if free then none else t.senderSponsor}

def write (c : Context) (f : Input) (t : Entry) (n b : Amount) : Edit :=
  let free := drop c t (f.sender.getD false) b
  let owner := if free then Change.release c.src t.senderSponsor else .keep
  let hook := some (posted c n (raw c.src c.dst t.row))
  let state := Status.line (update c t b free)
  if free && b.mantissa == 0 && !t.receiverReserve then
    if !f.removeLow then ⟨-195,state,none,none,owner,hook⟩ else
    if !f.removeHigh then ⟨-195,state,some t.low,none,owner,hook⟩ else
    ⟨0,.absent,some t.low,some t.high,owner,hook⟩
  else ⟨0,state,none,none,owner,hook⟩

def run (cfg : Config) (c : Context) (f : Input) (t : Option Entry) (n : Amount) :
    Except Error Edit :=
  match t with
  | none => .ok (create c f n)
  | some line =>
    match sub cfg (raw c.src c.dst line.row) n with
    | .error err => .error err
    | .ok b => .ok (write c f line n b)

def apply (cfg : Config) (c : Context) (f : Input) (t : Option Entry) (z : Result) :
    Except Error (Result × Option Edit) :=
  match z.sent with
  | none => .ok (z,none)
  | some n =>
    match run cfg c f t n with
    | .error err => .error err
    | .ok e => .ok (z,some e)

variable {cfg : Config} {c : Context} {f : Input} {t : Entry} {z : Result}
  {n b : Amount} {row : Option Entry} {e : Edit}

theorem created : (create c f n).code = 0 ↔
    f.receiver.isSome = true ∧ f.low.isSome = true ∧ f.high.isSome = true ∧ f.sender.isSome = true := by
  cases a : f.receiver <;> cases l : f.low <;> cases h : f.high <;> cases s : f.sender <;>
    simp [create,a,l,h,s]

theorem start (ok : (create c f n).code = 0) :
    ∃ src dst lo hi, f.sender = some src ∧ f.receiver = some dst ∧ f.low = some lo ∧
      f.high = some hi ∧ create c f n =
      ⟨0,.line (issue c n src dst lo hi),some lo,some hi,.acquire c.dst,some (posted c n zero)⟩ := by
  obtain ⟨a,l,h,s⟩ := created.mp ok
  obtain ⟨src,p⟩ := Option.isSome_iff_exists.mp s
  obtain ⟨dst,q⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨lo,r⟩ := Option.isSome_iff_exists.mp l
  obtain ⟨hi,u⟩ := Option.isSome_iff_exists.mp h
  exact ⟨src,dst,lo,hi,p,q,r,u,by simp [create,p,q,r,u]⟩

theorem orientation (c : Context) (n : Amount) (src dst : Bool) (lo hi : Nat) :
    raw c.src c.dst (issue c n src dst lo hi).row = neg n := by
  by_cases h : c.dst < c.src <;> simp [raw,issue,h]

theorem release : (write c f t n b).ownership = .release c.src t.senderSponsor ↔
    drop c t (f.sender.getD false) b = true := by
  unfold write
  dsimp only
  (repeat' split) <;> simp_all

theorem release_iff {allow : Bool} : drop c t allow b = true ↔
    0 < (raw c.src c.dst t.row).mantissa ∧ b.mantissa ≤ 0 ∧ t.senderReserve = true ∧
    RouteDirect.side c.src c.dst t.row.ripple ≠ allow ∧ t.senderFrozen = false ∧ idle c t = true := by
  simp [drop,and_assoc]

theorem removed : (write c f t n b).status = .absent ↔
    drop c t (f.sender.getD false) b = true ∧ b.mantissa = 0 ∧ t.receiverReserve = false ∧
      f.removeLow = true ∧ f.removeHigh = true := by
  unfold write
  dsimp only
  (repeat' split) <;> simp_all [and_assoc]

theorem recorded (c : Context) (f : Input) (t : Entry) (n b : Amount) :
    (write c f t n b).credit = some (posted c n (raw c.src c.dst t.row)) := by
  unfold write
  dsimp only
  (repeat' split) <;> rfl

theorem touched (h : sub cfg (raw c.src c.dst t.row) n = .ok b) :
    run cfg c f (some t) n = .ok (write c f t n b) := by simp [run,h]

theorem applied (h : z.sent = some n) (result : run cfg c f row n = .ok e) :
    apply cfg c f row z = .ok (z,some e) := by simp [apply,h,result]

theorem stopped (h : z.sent = none) : apply cfg c f row z = .ok (z,none) := by simp [apply,h]

end XRPL.DirectIouSend
