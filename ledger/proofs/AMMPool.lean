import AMMRoot
import MPTIndex
import InvariantClaw

/-! Ledger projections for ammPoolHolds with SimpleBalance, IgnoreFreeze
    and IgnoreAuth. Hooks are evaluated on the typed post-view reads. -/
namespace XRPL.AMMPool
open SHAMap (Key Hash)
open Activation (Rules enabled)
open ClawAmount (Decimal units signum)
open FreezeLines (ID Currency)

inductive Asset where
  | xrp
  | issued (issuer : ID) (currency : Currency)
  | mpt (issuance : MPTIndex.Issue)
  deriving DecidableEq, Repr

abbrev Pair := Asset × Asset

/-- The compared Issue amounts have matching native/non-native class.
    Their currency and exact sign, mantissa, exponent decide equality.
    Issuer does not participate in STAmount equality. -/
structure LP where
  currency : Currency := 0
  amount : Decimal := {}
  deriving DecidableEq, Repr

structure Root where
  drops : Int := 0
  amm : Bool := false
  vault : Bool := false
  broker : Bool := false
  effectiveOwners : BitVec 32 := 0
  effectiveAccounts : BitVec 32 := 1

structure View where
  root : Key → Option Root := fun _ => none
  trustLine : Key → Option Decimal := fun _ => none
  token : Key → Option (BitVec 64) := fun _ => none
  reserve : Int := 0
  increment : Int := 0
  xrpHook : ID → Int → Int := fun _ x => x
  iouHook : ID → ID → Currency → Decimal → Decimal := fun _ _ _ x => x
  tokenHook : ID → MPTIndex.Issue → Int → Int := fun _ _ x => x

def integral (x : Int) : Decimal := ⟨decide (x < 0),BitVec.ofNat 64 x.natAbs,0⟩

def pseudo (a : Root) := a.amm || a.vault || a.broker

def minimum (v : View) (a : Root) : Int :=
  if pseudo a then 0 else v.reserve * a.effectiveAccounts.toNat + v.increment * a.effectiveOwners.toNat

def liquid (hash : Hash) (v : View) (h : ID) : Int :=
  match v.root (hash (SHAHalf.accountInput h.toNat)) with
  | none => 0
  | some a =>
    let b := v.xrpHook h a.drops
    let r := minimum v a
    if b < r then 0 else b-r

def issued (hash : Hash) (v : View) (h i : ID) (c : Currency) : Decimal :=
  let x := (v.trustLine (hash (InvariantClaw.input h i c))).getD {}
  v.iouHook h i c (InvariantClaw.orient h i x)

def publicAmount (hash : Hash) (v : View) (h : ID) (id : MPTIndex.Issue) : Int :=
  ((v.token (MPTIndex.index hash id h)).getD 0).toNat

def tokenBalance (r : Rules) (hash : Hash) (v : View) (h : ID) (id : MPTIndex.Issue) : Int :=
  let x := publicAmount hash v h id
  if enabled r AmendmentTable.featureMPTokensV2.id then v.tokenHook h id x else x

def holds (r : Rules) (hash : Hash) (v : View) (h : ID) : Asset → Decimal
  | .xrp => integral (liquid hash v h)
  | .issued i c => issued hash v h i c
  | .mpt j => integral (tokenBalance r hash v h j)

structure Balances where
  first : Decimal
  second : Decimal
  share : Decimal

def pool (r : Rules) (hash : Hash) (v : View) (h : ID) (a : Pair) (l : LP) : Balances :=
  ⟨holds r hash v h a.1,holds r hash v h a.2,l.amount⟩

theorem integral_units (x : Int) (fits : x.natAbs < 2^64) :
    units (integral x) = x * 10^96 := by
  simp [integral,units,ClawAmount.mag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  split
  · rename_i neg
    rw [show (x.natAbs : Int) = -x by omega,Int.neg_mul,Int.neg_neg]
  rename_i nonneg
  rw [show (x.natAbs : Int) = x by omega]

variable {r : Rules} {hash : Hash} {v : View} {h i : ID} {c : Currency} {j : MPTIndex.Issue}
  {root : Root} {l : LP} {x : Decimal}

theorem liquid_nonnegative (hash : Hash) (v : View) (h : ID) : 0 ≤ liquid hash v h := by
  unfold liquid
  split
  · exact Int.le_refl _
  dsimp only
  split <;> omega

theorem pseudo_xrp (hit : v.root (hash (SHAHalf.accountInput h.toNat)) = some root)
    (amm : root.amm = true) (simple : v.xrpHook h root.drops = root.drops)
    (legal : 0 ≤ root.drops) : liquid hash v h = root.drops := by
  simp [liquid,hit,minimum,pseudo,amm,simple,Int.not_lt.mpr legal]

theorem issued_balance (found : v.trustLine (hash (InvariantClaw.input h i c)) = some x)
    (simple : ∀ b, v.iouHook h i c b = b) :
    units (issued hash v h i c) = if h > i then -units x else units x := by
  simp [issued,found,simple,InvariantClaw.orient_units]

theorem claw_balance (hash : Hash) (v : View) (h i : ID) (c : Currency) :
    issued hash v h i c =
      InvariantClaw.accountHolds {issuer := i, hash, readLine := v.trustLine, hook := fun a b => v.iouHook a b c} h c :=
  rfl

theorem token_value (simple : enabled r AmendmentTable.featureMPTokensV2.id = true →
    ∀ b, v.tokenHook h j b = b) :
    units (holds r hash v h (.mpt j)) = publicAmount hash v h j * 10^96 := by
  have computed : tokenBalance r hash v h j = publicAmount hash v h j := by
    unfold tokenBalance
    split
    · exact simple (by assumption) _
    rfl
  rw [holds,computed,integral_units]
  unfold publicAmount
  exact ((v.token (MPTIndex.index hash j h)).getD 0).isLt

theorem ordered_inputs (r : Rules) (hash : Hash) (v : View) (h : ID) (a b : Asset) (l : LP) :
    pool r hash v h (a,b) l = ⟨holds r hash v h a,holds r hash v h b,l.amount⟩ := rfl

def address (hash : Hash) (h : ID) : Asset → SHAMap.Blob
  | .xrp => SHAHalf.accountInput h.toNat
  | .issued issuer currency => InvariantClaw.input h issuer currency
  | .mpt id => MPTIndex.holderInput (hash (MPTIndex.issueInput id)) h

def Found (hash : Hash) (v : View) (h : ID) (a : Asset) : Prop :=
  let key := hash (address hash h a)
  match a with
  | .xrp => v.root key ≠ none
  | .issued .. => v.trustLine key ≠ none
  | .mpt .. => v.token key ≠ none

def ZeroPreserving (v : View) : Prop :=
  (∀ h i c, v.iouHook h i c {} = {}) ∧ (∀ h id, v.tokenHook h id 0 = 0)

theorem lengths (hash : Hash) (h i : ID) (c : Currency) (id : MPTIndex.Issue) :
    (address hash h .xrp).length = 22 ∧
    (address hash h (.issued i c)).length = 62 ∧
    (address hash h (.mpt id)).length = 54 := by
  refine ⟨SHAHalf.account_length _,?_,(MPTIndex.lengths id _ _).2⟩
  have eq := congrArg List.length (InvariantClaw.input_bytes h i c)
  simpa [address,InvariantPseudo.lineInput] using eq

theorem backed {a : Asset} (hooks : ZeroPreserving v)
    (pos : 0 < units (holds r hash v h a)) : Found hash v h a := by
  cases a with
  | xrp =>
    intro absent
    change v.root (hash (SHAHalf.accountInput h.toNat)) = none at absent
    simp [holds,liquid,absent,integral,units,ClawAmount.mag] at pos
  | issued i c =>
    intro absent
    change v.trustLine (hash (InvariantClaw.input h i c)) = none at absent
    have zero : InvariantClaw.orient h i {} = {} := by
      unfold InvariantClaw.orient; split <;> rfl
    simp only [holds,issued,absent,Option.getD_none,zero,hooks.1] at pos
    simp [units,ClawAmount.mag] at pos
  | mpt id =>
    intro absent
    change v.token (MPTIndex.index hash id h) = none at absent
    cases f : enabled r AmendmentTable.featureMPTokensV2.id <;>
      simp [holds,tokenBalance,publicAmount,absent,f,hooks.2,integral,units,ClawAmount.mag] at pos

end XRPL.AMMPool
