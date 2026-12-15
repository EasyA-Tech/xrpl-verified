import VaultMath

/-! Derive vault and share images from the same typed trees and token
    projections used by immutable fields, loan and public MPT checks. -/
namespace XRPL.VaultData
open VaultMath
open FreezeLines (ID)
open MPTIndex (Issue)
open SHAMap (Key Hash)
open AmountWalk (Tree)
open FieldPolicy (read)
open FixedTable (sfAccount sfOwner sfShareMPTID sfAsset)
open InvariantCleanup (Event source target)
open Activation (Rules enabled)

abbrev Row := Key × Event × FieldPolicy.Fields × TokenProjection.Fields

structure Vault where
  key : Key := SHAMap.zeroDigest
  asset : Asset := .xrp
  pseudo : ID := 0
  owner : ID := 0
  share : Issue := 0
  total : Int := 0
  available : Int := 0
  maximum : Int := 0
  loss : Int := 0
  deployed : Int := 0
  accrued : Int := 0
  fixed : Bool := false
  dates : VaultPhase.Dates := {}

structure Shares where
  issue : Issue
  total : BitVec 64
  maximum : BitVec 64

structure Root where
  pseudo : Bool := false
  vault : Option Key := none

structure Env where
  math : Math := {}
  number : Nat → Int := Int.ofNat
  asset : Nat → Asset := fun _ => .xrp
  issuance : Key → Option InvariantMPTBalance.Side := fun _ => none
  account : Key → Option Root := fun _ => none
  rate : Asset → BitVec 32 := fun _ => 1000000000
  now : BitVec 32 := 0
  destination : Option ID := none
  holder : ID := 0
  amount : Int := 0
  setsMaximum : Bool := false

structure Context where
  rules : Rules
  tx : Nat
  fee : Int
  sender : ID
  nominal : ID
  paidBy : Option ID
  hash : Hash
  env : Env

def idOf (n : Nat) := BitVec.ofNat 160 n

def nominal (s : ResetSafety.Input) : ID :=
  idOf (match s.sponsor with
    | some v => if v.forFee then v.id else CommonStages.initiator s.src s.delegate
    | none => CommonStages.initiator s.src s.delegate)

def payer (s : ResetSafety.Input) : Option ID :=
  match ResetSafety.payer s with
  | .preFunded .. => none
  | .account id | .delegate id | .coSigned id => some (idOf id)

def load (r : Rules) (tx : Nat) (fee : Int) (s : ResetSafety.Input) (h : Hash) (env : Env) :
    Context := ⟨r,tx,fee,idOf s.src,nominal s,payer s,h,env⟩

theorem paying (s : ResetSafety.Input) :
    payer s = if ResetSafety.isPool s then none else some (nominal s) := by
  cases sp : s.sponsor with
  | none =>
    cases dg : s.delegate <;> simp [payer,nominal,ResetSafety.payer,ResetSafety.isPool,
      CommonStages.getFeePayer,CommonStages.initiator,sp,dg]
  | some u =>
    cases dg : s.delegate <;> cases fee : u.forFee <;> cases rel : u.relation <;>
      simp [payer,nominal,ResetSafety.payer,ResetSafety.isPool,CommonStages.getFeePayer,
        CommonStages.initiator,sp,dg,fee,rel]

def enforce (c : Context) := enabled c.rules AmendmentTable.featureSingleAssetVault.id
def fix32 (c : Context) := enabled c.rules AmendmentTable.fixCleanup3_2_0.id
def fix34 (c : Context) := enabled c.rules AmendmentTable.fixCleanup3_4_0.id
def fix35 (c : Context) := enabled c.rules AmendmentTable.fixCleanup3_5_0.id
def modern (c : Context) := FieldPolicy.v11 c.rules

def number (e : Env) (t : Tree) (i : Nat) :=
  ((read t (9*65536+i)).map e.number).getD 0

def decode (e : Env) (k : Key) (t : Tree) : Vault :=
  ⟨k,e.asset ((read t sfAsset).getD 0),idOf ((read t sfAccount).getD 0),
   idOf ((read t sfOwner).getD 0),BitVec.ofNat 192 ((read t sfShareMPTID).getD 0),
   number e t 4,number e t 2,number e t 3,number e t 5,number e t 19,number e t 18,
   VaultPhase.fixed t,VaultPhase.dates t⟩

def shares (v : InvariantMPTBalance.Side) : Shares :=
  ⟨InvariantMPTBalance.makeID v,v.outstanding,InvariantMPTBalance.ceiling v⟩

def prior (x : Row) := source x.2.1
def post (x : Row) := if x.2.1.edit.deleted then none else some (target x.2.1)

def oldVault (e : Env) (x : Row) :=
  if prior x == some 132 then some (decode e x.1 x.2.2.1.old) else none
def newVault (e : Env) (x : Row) :=
  if post x == some 132 then some (decode e x.1 x.2.2.1.new) else none
def oldShares (x : Row) :=
  if prior x == some 126 then some (shares x.2.2.2.old.side) else none
def newShares (x : Row) :=
  if post x == some 126 then some (shares x.2.2.2.new.side) else none

def shared (x : Row) : FieldPolicy.Row := (x.1,x.2.1,x.2.2.1)

theorem live {x : Row} {v : Vault} {e : Env} :
    newVault e x = some v ↔ x.2.1.edit.deleted = false ∧ target x.2.1 = 132 ∧
      decode e x.1 x.2.2.1.new = v := by
  cases d : x.2.1.edit.deleted <;> simp [newVault,post,d] <;> split <;> simp_all

theorem gone {x : Row} (d : x.2.1.edit.deleted = true) (e : Env) :
    newVault e x = none ∧ newShares x = none := by simp [newVault,newShares,post,d]

theorem identity {e : Env} {x : Row} {r : Rules}
    (v11 : FieldPolicy.v11 r = true)
    (ok : FieldPolicy.Stable r 132 x.2.2.1.old x.2.2.1.new) :
    let a := decode e x.1 x.2.2.1.old
    let b := decode e x.1 x.2.2.1.new
    a.asset = b.asset ∧ a.pseudo = b.pseudo ∧ a.owner = b.owner ∧ a.share = b.share ∧
    a.fixed = b.fixed ∧ a.dates = b.dates := by
  have eq (k : Nat) (member : k ∈ FixedTable.vault) :
      read x.2.2.1.old k = read x.2.2.1.new k :=
    ok.1 k (by simp [FieldPolicy.required,v11,member])
  simp only [decode,VaultPhase.dates,VaultPhase.fixed,LoanSchedule.closed,
    eq sfAsset (by decide),eq sfAccount (by decide),eq sfOwner (by decide),
    eq sfShareMPTID (by decide),eq FixedTable.sfLEVersion (by decide),
    eq FixedTable.sfVaultKind (by decide),eq FixedTable.sfSubscriptionDate (by decide),
    eq FixedTable.sfRedemptionDate (by decide),and_self]

theorem issuer_id (v : InvariantMPTBalance.Side) :
    (shares v).issue.extractLsb' 0 160 = v.issuer := MPTArithmetic.id_low v

theorem ceiling_absent (v : InvariantMPTBalance.Side) (no : v.maximum = none) :
    (shares v).maximum = 9223372036854775807#64 := by
  simp [shares,InvariantMPTBalance.ceiling,InvariantMPTBalance.top,no]

end XRPL.VaultData
