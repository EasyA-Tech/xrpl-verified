import MPTIndex

/-! Authorization, transfer exemptions and per-holder arithmetic.
    Lookup results for requireAuth and isFrozen remain observations. -/
namespace XRPL.MPTHolders
open MPTIndex
open FreezeLines (ID)
open Activation (Rules enabled)
open AmendmentTable

structure Issuance where
  canTransfer : Bool := false
  canTrade : Bool := false
  requireAuth : Bool := false

structure Env where
  hash : SHAMap.Hash := SHAHalf.hash
  lookup : Issue → Option Issuance := fun _ => none
  isPseudo : ID → Bool := fun _ => false
  auth : Issue → ID → Int := fun _ _ => 0
  frozen : Issue → ID → Bool := fun _ _ => false
  differs : Bool := false
  vaultAsset : Option Issue := none

structure Context where
  rules : Rules
  tx : Nat
  rc : Int
  loan : FreezePolicy.Context
  env : Env
  rows : List Row

def fixed (c : Context) := FreezePolicy.overrideFix c.rules
def enforce (c : Context) := enabled c.rules featureMPTokensV2.id || fixed c
def dex (c : Context) :=
  if c.tx == 0 then c.env.differs else c.tx == 35 || c.tx == 36 || c.tx == 7

def related (c : Context) (j : Issue) :=
  (FreezePolicy.parties c.rules c.tx c.loan).filter
    (fun p => p.currency.isNone && c.env.vaultAsset == some j)

def waives (c : Context) (j : Issue) :=
  c.tx == 37 ||
  (enabled c.rules fixCleanup3_2_0.id && (c.tx == 69 || c.tx == 77 || c.tx == 84)) ||
  (FreezePolicy.groupingFix c.rules && ((related c j).isSome || c.tx == 75))

def exempt (c : Context) (j : Issue) (a : ID) :=
  (related c j).any (fun p => a == p.broker || a == p.vault)

def pseudo (c : Context) (a : ID) := (last (cached a) c.rows).getD (c.env.isPseudo a)
def erased (c : Context) (j : Issue) (a : ID) :=
  last (deleted (index c.env.hash j a)) c.rows

def authorized (c : Context) (j : Issue) (a : ID) (req : Bool) : Bool :=
  if pseudo c a then true
  else match erased c j a with
    | some v => !req || v
    | none => c.env.auth j a == 0

def Allowed (c : Context) (j : Issue) (a : ID) (req : Bool) : Prop :=
  pseudo c a = true ∨
    ((∀ v, erased c j a = some v → req = true → v = true) ∧
      (erased c j a = none → c.env.auth j a = 0))

def safe (c : Context) (j : Issue) (a : ID) (s : Issuance) :=
  (exempt c j a || !c.env.frozen j a) && authorized c j a s.requireAuth

variable {c : Context} {j : Issue} {a : ID} {req : Bool} {s : Issuance}

theorem dex_iff : dex c = true ↔
    (c.tx = 0 ∧ c.env.differs = true) ∨ c.tx = 35 ∨ c.tx = 36 ∨ c.tx = 7 := by
  by_cases z : c.tx = 0
  · simp [dex,z]
  simp [dex,z,or_assoc]

theorem waiver : waives c j = true ↔
    c.tx = 37 ∨ (Activation.Active c.rules fixCleanup3_2_0.id ∧
      (c.tx = 69 ∨ c.tx = 77 ∨ c.tx = 84)) ∨
    (Activation.Active c.rules fixCleanup3_5_0.id ∧ ((related c j).isSome = true ∨ c.tx = 75)) := by
  simp [waives,or_assoc,FreezePolicy.groupingFix,Activation.enabled_iff]

theorem exempt_iff : exempt c j a = true ↔
    ∃ p, FreezePolicy.parties c.rules c.tx c.loan = some p ∧
      p.currency = none ∧ c.env.vaultAsset = some j ∧ (a = p.broker ∨ a = p.vault) := by
  cases h : FreezePolicy.parties c.rules c.tx c.loan <;>
    simp [exempt,related,h,Option.filter] <;> split <;> simp_all

theorem cached_before {e : Row} {xs ys : List Row} (hit : cached a e = some false)
    (tail : ∀ z ∈ ys, cached a z = none) (rs : c.rows = xs ++ e :: ys) :
    pseudo c a = false := by
  rw [pseudo,rs,forget xs hit tail]
  rfl

theorem retained {e : Row} {xs ys : List Row} (hit : removed e = true)
    (key : e.1 = index c.env.hash j a)
    (tail : ∀ z ∈ ys, deleted e.1 z = none) (rs : c.rows = xs ++ e :: ys) :
    erased c j a = some e.2.2.prior.authorized := by
  rw [erased,rs,← key]
  exact forget xs (by simp [deleted,hit,TreeUpdate.sameKey_iff]) tail

theorem authorized_iff : authorized c j a req = true ↔ Allowed c j a req := by
  cases h : pseudo c a <;> cases e : erased c j a <;> cases req <;>
    simp [authorized,Allowed,h,e]

theorem safe_iff : safe c j a s = true ↔
    (exempt c j a = true ∨ c.env.frozen j a = false) ∧ Allowed c j a s.requireAuth := by
  simp [safe,authorized_iff]

def changed (v : Value) := v.post.any (fun n => v.prior.getD 0 != n)
def more (v : Value) :=
  v.post.any (fun n => v.prior.isNone || decide (v.prior.getD 0 < n))

def sends (v : Value) := changed v && !more v
def gets (v : Value) := changed v && more v

theorem as_nat (x y : Quantity) : x = y ↔ x.toNat = y.toNat :=
  ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem rise (v : Value) :
    gets v = true ↔ ∃ n, v.post = some n ∧ v.prior.getD 0 < n := by
  rcases v with ⟨p,q⟩
  cases p <;> cases q <;> simp [gets,changed,more,BitVec.lt_def] <;>
    simp only [as_nat,show (0#64).toNat = 0 by rfl] <;> omega

theorem fall (v : Value) :
    sends v = true ↔ ∃ n, v.post = some n ∧ n < v.prior.getD 0 := by
  rcases v with ⟨p,q⟩
  cases p <;> cases q <;> simp [sends,changed,more,BitVec.lt_def] <;>
    simp only [as_nat,show (0#64).toNat = 0 by rfl] <;> omega

theorem changed_iff (v : Value) : changed v = true ↔ sends v = true ∨ gets v = true := by
  unfold sends gets
  cases more v <;> simp

end XRPL.MPTHolders
