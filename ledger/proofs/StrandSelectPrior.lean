import Std

/-! StrandFlow.h 471–502. The two fund observations use the same owner
and TakerGets. The booleans base/current represent authorization success. -/
namespace XRPL.StrandSelectPrior

structure Auth where
  issue : Bool
  xrp : Bool
  base : Bool
  current : Bool
  deriving DecidableEq, Repr

structure Offer where
  expired : Bool
  before : Nat
  after : Nat
  gets : Auth
  pays : Auth
  deriving DecidableEq, Repr

def authorized (a : Auth) (success : Bool) : Bool := !a.issue || a.xrp || success

def lost (a : Auth) : Bool := authorized a a.base && !authorized a a.current

def prior (fix35 : Bool) (old : Option Offer) : Bool :=
  if !fix35 then false
  else match old with
  | none => false
  | some o => if o.expired then false else o.before != o.after || lost o.gets || lost o.pays

theorem lost_iff (a : Auth) : lost a = true ↔
    a.issue = true ∧ a.xrp = false ∧ a.base = true ∧ a.current = false := by
  cases a with
  | mk i x b c => cases i <;> cases x <;> cases b <;> cases c <;> decide

theorem prior_iff {fix35 : Bool} {old : Option Offer} : prior fix35 old = true ↔
    fix35 = true ∧ ∃ o, old = some o ∧ o.expired = false ∧
      (o.before ≠ o.after ∨ lost o.gets = true ∨ lost o.pays = true) := by
  cases fix35 <;> cases old <;> simp [prior,or_assoc]

theorem disabled (old : Option Offer) : prior false old = false := rfl
theorem missing (fix35 : Bool) : prior fix35 none = false := by cases fix35 <;> rfl

theorem expired {x : Offer} (dead : x.expired = true) (fix35 : Bool) :
    prior fix35 (some x) = false := by simp [prior,dead]

theorem changed {x : Offer} (live : x.expired = false) (delta : x.before ≠ x.after) :
    prior true (some x) = true := prior_iff.mpr ⟨rfl,x,rfl,live,.inl delta⟩

theorem equal {x : Offer} (live : x.expired = false) (same : x.before = x.after) :
    prior true (some x) = true ↔ lost x.gets = true ∨ lost x.pays = true := by
  simp [prior_iff,live,same]

/-- Eligibility of the current removal for insertion into ofrsToRmOnFail.
Any previous insertion is independent of the current decision. -/
def onFailure (fix35 hadOutput : Bool) (old : Option Offer) : Bool :=
  !(hadOutput && fix35) || !prior fix35 old

theorem exclude_iff {fix35 hadOutput : Bool} {old : Option Offer} :
    onFailure fix35 hadOutput old = false ↔ hadOutput = true ∧ fix35 = true ∧
      ∃ o, old = some o ∧ o.expired = false ∧
      (o.before ≠ o.after ∨ lost o.gets = true ∨ lost o.pays = true) := by
  cases fix35 <;> cases hadOutput <;> simp [onFailure,prior_iff]

theorem initial_pass (fix35 : Bool) (old : Option Offer) :
    onFailure fix35 false old = true := rfl

end XRPL.StrandSelectPrior
