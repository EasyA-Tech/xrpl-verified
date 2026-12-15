import BrokerScale

/-! Post-view asset observations and the simple-balance dispatch used with
    IgnoreFreeze and IgnoreAuth. Each balance uses the same units as cover. -/
namespace XRPL.BrokerAssets
open LoanSchedule (Index index uint)
open InvariantLoan (Vault)
open BrokerScale (Arithmetic)
open AmountWalk (Tree)
open FieldPolicy (read)
open FixedTable (sfAsset sfAccount sfLoanBrokerID sfVaultID)
open Activation (Rules enabled)

abbrev ID := BitVec 160

def sfAMMID := 5*65536 + 14
def sfBalance := 6*65536 + 2
def sfMPTAmount := 3*65536 + 26
def sfOwnerCount := 2*65536 + 13
def sfLoanSequence := 2*65536 + 61
def sfDomainID := 5*65536 + 34

def owners (t : Tree) := uint t sfOwnerCount
def sequenceNo (t : Tree) := uint t sfLoanSequence
def accountID (t : Tree) := BitVec.ofNat 160 ((read t sfAccount).getD 0)
def optKey (t : Tree) (k : Nat) := (read t k).map (BitVec.ofNat 256)
def brokerRef (t : Tree) := optKey t sfLoanBrokerID
def vaultRef (t : Tree) := index t sfVaultID
def domain (t : Tree) := optKey t sfDomainID
def assetID (v : Vault) := (read v.tree sfAsset).getD 0
def pseudo (t : Tree) :=
  (read t sfAMMID).isSome || (read t sfVaultID).isSome || (read t sfLoanBrokerID).isSome

structure Holdings where
  account : ID → Option Tree := fun _ => none
  -- IOU and MPT lookups take the full typed asset identifier.
  issuer : Nat → ID := fun _ => 0
  line : ID → Nat → Option Tree := fun _ _ => none
  token : ID → Nat → Option Tree := fun _ _ => none
  -- STAmount fields, MPT unit, account reserve and view hooks.
  amount : Nat → Int := Int.ofNat
  unit : Int := 1
  reserve : ID → Tree → Int := fun _ _ => 0
  xrpHook : ID → Int → Int := fun _ x => x
  iouHook : ID → Nat → Int → Int := fun _ _ x => x
  mptHook : ID → Nat → Int → Int := fun _ _ x => x

def balance (h : Holdings) (t : Tree) := ((read t sfBalance).map h.amount).getD 0
def mptBalance (h : Holdings) (t : Tree) :=
  let n := BitVec.ofNat 64 ((read t sfMPTAmount).getD 0)
  (n.toNat : Int) * h.unit

def liquid (h : Holdings) (a : ID) : Int :=
  match h.account a with
  | none => 0
  | some t =>
    let reserve := if pseudo t then 0 else h.reserve a t
    let b := h.xrpHook a (balance h t)
    if b < reserve then 0 else b - reserve

def iou (h : Holdings) (a : ID) (k : Nat) :=
  let x := match h.line a k with
    | none => 0
    | some t => if a > h.issuer k then -(balance h t) else balance h t
  h.iouHook a k x

def mptV2 (r : Rules) := enabled r AmendmentTable.featureMPTokensV2.id
def mpt (r : Rules) (h : Holdings) (a : ID) (k : Nat) :=
  let x := ((h.token a k).map (mptBalance h)).getD 0
  if mptV2 r then h.mptHook a k x else x

def holds (r : Rules) (h : Holdings) (a : ID) (v : Vault) := match v.asset with
  | .xrp => liquid h a
  | .iou => iou h a (assetID v)
  | .mpt => mpt r h a (assetID v)

variable {r : Rules} {h : Holdings} {a : ID} {v : Vault} {t : Tree} {k : Nat} {b : Index}

theorem broker_pseudo (ref : brokerRef t = some b) : pseudo t = true := by
  unfold brokerRef optKey at ref
  cases e : read t sfLoanBrokerID <;> simp [e,pseudo] at ref ⊢

theorem liquid_nonnegative (h : Holdings) (a : ID) : 0 ≤ liquid h a := by
  unfold liquid
  split
  · omega
  · dsimp only; split <;> omega

theorem liquid_broker (acct : h.account a = some t) (ref : brokerRef t = some b) :
    liquid h a = max 0 (h.xrpHook a (balance h t)) := by
  simp only [liquid,acct,broker_pseudo ref,if_true]
  split <;> omega

theorem xrp_nonnegative (asset : v.asset = .xrp) :
    0 ≤ holds r h a v := by rw [holds,asset]; exact liquid_nonnegative h a

theorem xrp_absent (asset : v.asset = .xrp) (acct : h.account a = none) :
    holds r h a v = 0 := by simp [holds,asset,liquid,acct]

theorem xrp_broker (asset : v.asset = .xrp) (acct : h.account a = some t)
    (ref : brokerRef t = some b) (hook : h.xrpHook a (balance h t) = balance h t)
    (nn : 0 ≤ balance h t) : holds r h a v = balance h t := by
  simp only [holds,asset,liquid_broker acct ref,hook]
  omega

theorem iou_low (asset : v.asset = .iou) (line : h.line a (assetID v) = some t)
    (low : a ≤ h.issuer (assetID v)) :
    holds r h a v = h.iouHook a (assetID v) (balance h t) := by
  have ng : ¬a > h.issuer (assetID v) := BitVec.not_lt.mpr low
  simp [holds,asset,iou,line,ng]

theorem iou_high (asset : v.asset = .iou) (line : h.line a (assetID v) = some t)
    (high : a > h.issuer (assetID v)) :
    holds r h a v = h.iouHook a (assetID v) (-(balance h t)) := by
  simp [holds,asset,iou,line,high]

theorem iou_absent (asset : v.asset = .iou) (line : h.line a (assetID v) = none) :
    holds r h a v = h.iouHook a (assetID v) 0 := by simp [holds,asset,iou,line]

theorem mpt_before_v2 (asset : v.asset = .mpt) (old : mptV2 r = false) :
    holds r h a v = ((h.token a (assetID v)).map (mptBalance h)).getD 0 := by
  simp [holds,asset,mpt,old]

theorem mpt_after_v2 (asset : v.asset = .mpt) (new : mptV2 r = true) :
    holds r h a v = h.mptHook a (assetID v)
      (((h.token a (assetID v)).map (mptBalance h)).getD 0) := by
  simp [holds,asset,mpt,new]

theorem mpt_absent (asset : v.asset = .mpt) (missing : h.token a (assetID v) = none)
    (hook : mptV2 r = true → h.mptHook a (assetID v) 0 = 0) :
    holds r h a v = 0 := by
  cases e : mptV2 r
  · simp [mpt_before_v2 asset e,missing]
  · simp [mpt_after_v2 asset e,missing,hook e]

end XRPL.BrokerAssets
