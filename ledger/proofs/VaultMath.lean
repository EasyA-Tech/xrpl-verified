import VaultPhase
import MPTArithmetic
import Exchange
import TokenProjection
import ResetSafety

/-! Arithmetic at an observation boundary. Native and public MPT balances
    are integral. IOU values are in common exact subunits. Conversion to
    STAmount, machine Number operations and IOU mulRatio are parameters. -/
namespace XRPL.VaultMath
open FreezeLines (ID)
open MPTIndex (Issue)

inductive Asset where
  | xrp
  | token (id : Issue)
  | iou (issuer currency : ID)
  deriving DecidableEq, Repr

def native : Asset → Bool | .xrp => true | _ => false
def integral : Asset → Bool | .iou .. => false | _ => true
def issuer : Asset → Option ID
  | .xrp => none
  | .token id => some (id.extractLsb' 0 160)
  | .iou a _ => some a

inductive Mode where
  | ambient | nearest | down
  deriving DecidableEq, Repr

structure Math where
  places : Nat := 100
  add : Mode → Int → Int → Int := fun _ a b => a+b
  sub : Int → Int → Int := fun a b => a-b
  cast : Mode → Asset → Int → Int := fun _ _ n => n
  exponent : Mode → Asset → Int → Int := fun _ _ _ => 0
  addIOU : Mode → Asset → Int → Int → Int := fun _ _ a b => a+b
  subIOU : Mode → Asset → Int → Int → Int := fun _ _ a b => a-b
  ratioIOU : Asset → Int → Nat → Int := fun _ n rate => Exchange.down n Exchange.parity rate

def unitAt (m : Math) (s : Int) : Int := 10 ^ (s + m.places).toNat

def line (m : Math) (a : ClawAmount.Decimal) : Int :=
  let n : Int := a.mantissa.toNat * unitAt m a.exponent
  if a.negative then -n else n

def reference (m : Math) (value scale : Int) :=
  let n := 1000000000000000 * unitAt m scale
  if value < 0 then -n else n

def round (m : Math) (a : Asset) (n s : Int) (mode : Mode := .ambient) : Int :=
  let v := m.cast mode a n
  if integral a || v == 0 || decide (s ≤ m.exponent mode a v) then v
  else
    let b := reference m v s
    m.subIOU mode a (m.addIOU mode a v b) b

def scale (m : Math) (a : Asset) (v : Int) (mode : Mode := .ambient) :=
  if integral a then 0 else m.exponent mode a (m.cast mode a v)

def fee (m : Math) (a : Asset) (n : Int) (rate : BitVec 32) :=
  let v := m.cast .ambient a n
  if rate == 1000000000 then v
  else if integral a then Exchange.down v Exchange.parity rate.toNat
  else m.ratioIOU a v rate.toNat

def close (m : Math) (a : Asset) (fix : Bool) (s x y : Int) : Bool :=
  if !fix || integral a then x == y
  else
    let diff := m.sub x y
    decide ((if diff < 0 then -diff else diff) ≤ unitAt m s)

def below (m : Math) (a : Asset) (fix : Bool) (s x y : Int) :=
  if !fix || integral a then decide (x ≤ y)
  else decide (x ≤ m.add .ambient y (unitAt m s))

variable {m : Math} {a : Asset} {f : Bool} {s x y : Int}

theorem issuer_token (side : InvariantMPTBalance.Side) :
    issuer (.token (InvariantMPTBalance.makeID side)) = some side.issuer := by
  exact congrArg some (MPTArithmetic.id_low side)

theorem positive (m : Math) (s : Int) : 0 < unitAt m s :=
  Int.pow_pos (by decide)

theorem native_issuer (a : Asset) : (issuer a).isNone = native a := by
  cases a <;> rfl

theorem quantized (int : integral a = true) (mode : Mode) :
    round m a x s mode = m.cast mode a x ∧ scale m a x mode = 0 := by
  simp [int,round,scale]

theorem coarse (h : s ≤ m.exponent .ambient a (m.cast .ambient a x)) :
    round m a x s = m.cast .ambient a x := by simp [round,h]

theorem larger (m : Math) (s : Int) : unitAt m (s+1) = 10 * unitAt m s ∨ s + m.places < 0 := by
  by_cases h : s + m.places < 0
  · exact .inr h
  exact .inl (by
    have e : (s + 1 + m.places).toNat = (s+m.places).toNat + 1 := by omega
    rw [unitAt,e,unitAt,Int.pow_succ,Int.mul_comm])

theorem close_iff :
    close m a f s x y = true ↔
      if f = true ∧ integral a = false then
        -unitAt m s ≤ m.sub x y ∧ m.sub x y ≤ unitAt m s
      else x = y := by
  cases f <;> cases i : integral a <;> simp [close,i]
  split <;> omega

theorem exact (h : f = false ∨ integral a = true) :
    (close m a f s x y = true ↔ x = y) ∧ (below m a f s x y = true ↔ x ≤ y) := by
  rcases h with h|h <;> simp [close,below,h]

theorem tolerance (fix : f = true) (iou : integral a = false)
    (sub : m.sub x y = x-y) :
    close m a f s x y = true ↔ y - unitAt m s ≤ x ∧ x ≤ y + unitAt m s := by
  rw [close_iff,if_pos ⟨fix,iou⟩,sub]
  omega

theorem parity (m : Math) (a : Asset) (n : Int) :
    fee m a n 1000000000 = m.cast .ambient a n := by simp [fee]

theorem limit (r : BitVec 32) (hi : 1000000000 ≤ r.toNat)
    (pos : 0 ≤ x) (kind : integral a = true) (id : m.cast .ambient a x = x) :
    0 ≤ fee m a x r ∧ fee m a x r ≤ x := by
  simp only [fee,id,kind,if_true]
  split
  · exact ⟨pos,Int.le_refl _⟩
  have hp : 0 < (r.toNat : Int) := by omega
  have ha : 0 ≤ Exchange.parity := by decide
  have hb : Exchange.parity ≤ (r.toNat : Int) := by unfold Exchange.parity; omega
  have bound := Int.mul_le_mul_of_nonneg_left hb pos
  have h := Exchange.ratio_nonnegative false pos ha hp
  have k := (Exchange.floor_greatest x (Exchange.down x Exchange.parity r.toNat) ha hp).mp
    (Int.le_refl _)
  exact ⟨h,Int.le_of_mul_le_mul_right (Int.le_trans k bound) hp⟩

end XRPL.VaultMath
