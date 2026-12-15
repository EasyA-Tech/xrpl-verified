import FreezeGroups

/-! Group-independent policy for each directional change. -/
namespace XRPL.FreezePolicy
open FreezeLines
open FreezeGroups
open Activation (Rules enabled Active enabled_iff)
open AmendmentTable (featureDeepFreeze fixCleanup3_4_0 fixCleanup3_5_0)

def enforce (r : Rules) := enabled r featureDeepFreeze.id
def overrideFix (r : Rules) := enabled r fixCleanup3_4_0.id
def groupingFix (r : Rules) := enabled r fixCleanup3_5_0.id

theorem rule_ids (r : Rules) :
    (enforce r = true ↔ Active r featureDeepFreeze.id) ∧
    (overrideFix r = true ↔ Active r fixCleanup3_4_0.id) ∧
    (groupingFix r = true ↔ Active r fixCleanup3_5_0.id) :=
  ⟨enabled_iff,enabled_iff,enabled_iff⟩

abbrev Index := BitVec 256

structure Broker where
  account : ID
  vault : Index

structure Vault where
  account : ID
  issuer : ID
  currency : Option Currency

/-- The three loan callbacks return the fields consumed from their respective
    SLEs, when present. Account lookup is separate from the callback cache. -/
structure Context where
  flags : Flags := 0
  lookup : ID → Option Account := fun _ => none
  loanID : Index := 0
  loan : Index → Option Index := fun _ => none
  broker : Index → Option Broker := fun _ => none
  vault : Index → Option Vault := fun _ => none

structure Parties where
  issuer : ID
  broker : ID
  vault : ID
  currency : Option Currency

def parties (r : Rules) (tx : Nat) (e : Context) : Option Parties :=
  if tx == 82 && flagged e.flags 0x00010000 && overrideFix r then do
    let k ← e.loan e.loanID
    let b ← e.broker k
    let v ← e.vault b.vault
    return ⟨v.issuer,b.account,v.account,v.currency⟩
  else none

def pair (l : Line) (a b : ID) :=
  (l.low == a && l.high == b) || (l.low == b && l.high == a)

def exempt (r : Rules) (tx : Nat) (e : Context) (l : Line) :=
  match parties r tx e with
  | none => false
  | some p => p.currency == some l.currency &&
    (pair l p.issuer p.broker || pair l p.issuer p.vault)

def ordinary (a : Account) (l : Line) :=
  if l.low == a.id then lowFreeze l else highFreeze l

def deep (a : Account) (l : Line) :=
  if l.low == a.id then lowDeep l else highDeep l

def frozen (a : Account) (z : Leg) :=
  global a || deep a z.line || (z.sender && ordinary a z.line)

def privilege (r : Rules) (tx : Nat) (a : Account) (l : Line) :=
  (overrideFix r || !amm l || global a) && tx == 31

def allow (r : Rules) (tx : Nat) (e : Context) (a : Account) (z : Leg) : Bool :=
  if !frozen a z then true
  else if privilege r tx a z.line then true
  else if exempt r tx e z.line then true
  else !enforce r

variable {r : Rules} {tx : Nat} {e : Context} {l : Line} {a : Account} {z : Leg}
  {p : Parties}

theorem default_bit (w : Flags) : flagged w 0x00010000 = w.getLsbD 16 := by
  exact masked_bit w 16 (by decide)

theorem parties_iff :
    parties r tx e = some p ↔ tx = 82 ∧ e.flags.getLsbD 16 = true ∧
      overrideFix r = true ∧ ∃ k b v, e.loan e.loanID = some k ∧
        e.broker k = some b ∧ e.vault b.vault = some v ∧
        (⟨v.issuer,b.account,v.account,v.currency⟩ : Parties) = p := by
  unfold parties
  rw [default_bit]
  cases hl : e.loan e.loanID with
  | none => simp [hl]
  | some k =>
    cases hb : e.broker k with
    | none => simp [hb]
    | some b => cases hv : e.vault b.vault <;> simp [hb,hv,and_assoc]

theorem pair_iff {i j : ID} :
    pair l i j = true ↔ (l.low = i ∧ l.high = j) ∨ (l.low = j ∧ l.high = i) := by
  simp [pair]

theorem exempt_iff :
    exempt r tx e l = true ↔ tx = 82 ∧ e.flags.getLsbD 16 = true ∧
      overrideFix r = true ∧ ∃ k b v, e.loan e.loanID = some k ∧
        e.broker k = some b ∧ e.vault b.vault = some v ∧ v.currency = some l.currency ∧
        (pair l v.issuer b.account = true ∨ pair l v.issuer v.account = true) := by
  have iff : exempt r tx e l = true ↔ ∃ p, parties r tx e = some p ∧
      p.currency = some l.currency ∧ (pair l p.issuer p.broker = true ∨
                                     pair l p.issuer p.vault = true) := by
    unfold exempt
    cases parties r tx e <;> simp
  rw [iff]
  constructor
  · rintro ⟨p,hp,hc,hb⟩
    obtain ⟨t,f,o,k,b,v,g,h,j,rfl⟩ := parties_iff.mp hp
    exact ⟨t,f,o,k,b,v,g,h,j,hc,hb⟩
  · rintro ⟨t,f,o,k,b,v,g,h,j,hc,hb⟩
    exact ⟨_,parties_iff.mpr ⟨t,f,o,k,b,v,g,h,j,rfl⟩,hc,hb⟩

theorem frozen_iff :
    frozen a z = true ↔ global a = true ∨ deep a z.line = true ∨
      (z.sender = true ∧ ordinary a z.line = true) := by
  simp [frozen,or_assoc]

theorem unfrozen_iff :
    frozen a z = false ↔ global a = false ∧ deep a z.line = false ∧
      (z.sender = true → ordinary a z.line = false) := by
  simp [frozen,and_assoc]

theorem privilege_iff :
    privilege r tx a l = true ↔ tx = 31 ∧
      (overrideFix r = true ∨ amm l = false ∨ global a = true) := by
  simp [privilege,or_assoc,and_comm]

theorem allow_iff :
    allow r tx e a z = true ↔ enforce r = true → frozen a z = true →
      privilege r tx a z.line = true ∨ exempt r tx e z.line = true := by
  unfold allow
  cases enforce r <;> cases frozen a z <;> cases privilege r tx a z.line <;>
    cases exempt r tx e z.line <;> simp

theorem ordinary_tx (onRule : enforce r = true) (claw : tx ≠ 31) (loan : tx ≠ 82) :
    allow r tx e a z = true ↔ global a = false ∧ deep a z.line = false ∧
      (z.sender = true → ordinary a z.line = false) := by
  rw [← unfrozen_iff,allow_iff,privilege_iff,exempt_iff]
  simp [onRule,claw,loan]

theorem clawback_fixed (fix : overrideFix r = true) : allow r 31 e a z = true := by
  exact allow_iff.mpr fun _ _ => Or.inl (privilege_iff.mpr ⟨rfl,Or.inl fix⟩)

theorem clawback_legacy (fix : overrideFix r = false) (onRule : enforce r = true) :
    allow r 31 e a z = true ↔ frozen a z = false ∨ amm z.line = false ∨ global a = true := by
  rw [allow_iff,privilege_iff,exempt_iff]
  cases frozen a z <;> simp [fix,onRule]

theorem linked_freeze (hd : noDeep true xs = true)
    (mem : z ∈ legs xs) (dp : deep a z.line = true) : ordinary a z.line = true := by
  obtain ⟨x,m,hc,xz⟩ := mem_legs.mp mem
  have hm : Selected true xs x.2.line := line_iff.mpr ⟨x,m,hc.1,rfl⟩
  obtain ⟨lo,hi⟩ := noDeep_iff.mp hd _ hm
  rcases xz with rfl | rfl <;> simp only [deep,ordinary,lowLeg,highLeg] at dp ⊢ <;>
    split at dp <;> simp_all

end XRPL.FreezePolicy
