import BridgeWitness

/-! Shared gates of the two cross-chain attestation transactions. -/
namespace XRPL.BridgeAttest
open BridgeWitness

structure Facts where
  keyType : Bool
  weak : Bool
  parsed : Bool
  verified : Bool
  sendingLegal : Bool
  rewardLegal : Bool
  sourceAsset : Nat
  deriving DecidableEq, Repr

def validAmounts (f : Facts) (a : Vote) : Bool :=
  match a.fields.createReward with
  | none => f.sendingLegal
  | some _ => f.rewardLegal && f.sendingLegal

def preflight (cleanup : Bool) (f : Facts) (a : Vote) : Int :=
  if !f.keyType then -299
  else if cleanup && f.weak then -299
  else if !f.parsed then -299
  else if !f.verified then -259
  else if !validAmounts f a then -259
  else if a.fields.amount ≤ 0 then -259
  else if a.fields.asset ≠ f.sourceAsset then -259
  else 0

def preclaim (parsed found : Bool) (signerResult : Int) (e : Env) (a : Vote) : Int :=
  if !parsed then 144
  else if !found then 140
  else if signerResult ≠ 0 then signerResult
  else keyCode e a

def scope (parsed found : Bool) (door lockDoor issueDoor : Nat) (signerResult : Int) :
    Except Int Bool :=
  if !parsed then .error 144
  else if !found then .error 140
  else if door ≠ lockDoor ∧ door ≠ issueDoor then .error 144
  else if signerResult ≠ 0 then .error signerResult
  else .ok (door != lockDoor)

variable {cleanup parsed found locking : Bool} {f : Facts} {a : Vote} {e : Env}
  {signerResult : Int} {door lockDoor issueDoor : Nat}

def WellFormed (cleanup : Bool) (f : Facts) : Prop :=
  f.keyType = true ∧ (cleanup = true → f.weak = false) ∧ f.parsed = true

def GoodProof (f : Facts) (a : Vote) : Prop :=
  f.verified = true ∧ f.sendingLegal = true ∧
  (a.fields.createReward.isSome = true → f.rewardLegal = true) ∧
  0 < a.fields.amount ∧ a.fields.asset = f.sourceAsset

theorem valid_iff : validAmounts f a = true ↔ f.sendingLegal = true ∧
    (a.fields.createReward.isSome = true → f.rewardLegal = true) := by
  cases eq : a.fields.createReward <;> simp [validAmounts,eq,and_comm]

theorem branch (p : Prop) [Decidable p] (a b t : Int) :
    (if p then a else b) = t ↔ (p ∧ a = t) ∨ (¬p ∧ b = t) := by
  by_cases h : p <;> simp [h]

theorem preflight_iff : preflight cleanup f a = 0 ↔ WellFormed cleanup f ∧ GoodProof f a := by
  cases cleanup <;> simp [preflight,branch,WellFormed,GoodProof,valid_iff,and_assoc]

theorem malformed : preflight cleanup f a = -299 ↔ ¬ WellFormed cleanup f := by
  cases cleanup <;> simp [preflight,branch,WellFormed]
  all_goals cases hk : f.keyType <;> cases hw : f.weak <;> cases hp : f.parsed <;> simp

theorem bad_proof : preflight cleanup f a = -259 ↔ WellFormed cleanup f ∧ ¬ GoodProof f a := by
  have alternatives : preflight cleanup f a = -299 ∨ preflight cleanup f a = -259 ∨
      preflight cleanup f a = 0 := by
    unfold preflight
    repeat' split
    all_goals decide
  have h := @malformed cleanup f a
  have g := @preflight_iff cleanup f a
  by_cases w : WellFormed cleanup f <;> by_cases p : GoodProof f a <;> simp_all <;> omega

theorem preclaim_iff : preclaim parsed found signerResult e a = 0 ↔
    parsed = true ∧ found = true ∧ signerResult = 0 ∧ Eligible e a := by
  by_cases s : signerResult = 0 <;> simp [preclaim,s,key_iff,branch]

theorem scope_iff : scope parsed found door lockDoor issueDoor signerResult = .ok locking ↔
    parsed = true ∧ found = true ∧ signerResult = 0 ∧
      ((door = lockDoor ∧ locking = false) ∨
       (door ≠ lockDoor ∧ door = issueDoor ∧ locking = true)) := by
  cases parsed <;> cases found <;> cases locking <;> by_cases h : door = lockDoor <;>
    by_cases g : door = issueDoor <;> by_cases s : signerResult = 0 <;> simp [scope,h,g,s]

theorem accepted {xs : List Vote} (pc : preclaim parsed found signerResult e a = 0) :
    (add e xs a).changed = true ∧ a ∈ (add e xs a).votes := by
  have ok := key_iff.mpr (preclaim_iff.mp pc).2.2.2
  exact ⟨add_changed.mpr ok,add_mem ok⟩


end XRPL.BridgeAttest
