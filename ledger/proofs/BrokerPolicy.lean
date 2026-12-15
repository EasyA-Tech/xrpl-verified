import BrokerAssets

/-! The per-broker predicates, including those for the prior entry of a deletion. -/
namespace XRPL.BrokerPolicy
open Activation (Rules enabled)
open LoanSchedule (Index U32 U64)
open FieldPolicy (read flags v11 v12)
open AmountWalk (Tree)
open InvariantLoan (Vault)
open BrokerAssets
open BrokerScale (Arithmetic debt cover rounded Dust)

structure Directory where
  tree : Tree := {}
  indexes : List Index := []

structure Context where
  math : Arithmetic := {}
  holdings : Holdings := {}
  broker : Index → Option Tree := fun _ => none
  vault : Index → Option Vault := fun _ => none
  directory : ID → Option Directory := fun _ => none
  tag : Index → Option Nat := fun _ => none

def sfIndexNext := 3*65536 + 1
def sfIndexPrevious := 3*65536 + 2
def link (d : Directory) (k : Nat) := BitVec.ofNat 64 ((read d.tree k).getD 0)
def page (e : Context) (d : Directory) :=
  if link d sfIndexPrevious != 0 || link d sfIndexNext != 0 then false
  else if d.indexes.length > 1 then false
  else if d.indexes.length = 1 then
    match e.tag (d.indexes.headD 0) with
    | none => false
    | some tag => if tag != 114 && tag != 127 then false else true
  else true

def GoodPage (e : Context) (d : Directory) :=
  link d sfIndexPrevious = 0 ∧ link d sfIndexNext = 0 ∧
    (d.indexes = [] ∨ ∃ i, d.indexes = [i] ∧ (e.tag i = some 114 ∨ e.tag i = some 127))

def directory (e : Context) (t : Tree) :=
  if owners t == 0 then (e.directory (accountID t)).all (page e) else true

def GoodDirectory (e : Context) (t : Tree) :=
  owners t = 0 → ∀ d, e.directory (accountID t) = some d → GoodPage e d

def mask : U32 := 0x00010000
def privacy (f : U32) (dom : Option Index) :=
  if dom.isSome && (f &&& mask) == 0 then false
  else if dom == some 0 then false
  else if (f &&& ~~~mask) != 0 then false
  else true

def flagsOK (r : Rules) (t : Tree) :=
  if v12 r then privacy (flags t) (domain t) else true

def Privacy (f : U32) (dom : Option Index) : Prop :=
  (f = 0 ∨ f = mask) ∧ ∀ d, dom = some d → f = mask ∧ d ≠ 0

def cleared (e : Context) (t : Tree) :=
  let x := debt e.math t
  if x ≠ 0 then
    match e.vault (vaultRef t) with
    | none => false
    | some v => rounded e.math v x == 0
  else true

def Cleared (e : Context) (t : Tree) :=
  debt e.math t = 0 ∨
    ∃ v, e.vault (vaultRef t) = some v ∧ Dust e.math v (debt e.math t)

def remove (tx : Nat) (e : Context) (t : Tree) :=
  if tx != 75 then false else if !cleared e t then false else owners t == 0

def MayRemove (tx : Nat) (e : Context) (t : Tree) :=
  tx = 75 ∧ owners t = 0 ∧ Cleared e t

def cleanup (r : Rules) := enabled r AmendmentTable.fixCleanup3_1_3.id
def balanceOK (r : Rules) (tx : Nat) (c b : Int) :=
  if c < b then false
  else if cleanup r then
    if tx != 75 && decide (c > b) then false else true
  else true

def Covered (r : Rules) (tx : Nat) (c b : Int) :=
  b ≤ c ∧ (cleanup r = true → tx ≠ 75 → c = b)

def backing (r : Rules) (tx : Nat) (e : Context) (t : Tree) :=
  match e.vault (vaultRef t) with
  | none => false
  | some v => balanceOK r tx (cover e.math t) (holds r e.holdings (accountID t) v)

def Backed (r : Rules) (tx : Nat) (e : Context) (t : Tree) :=
  ∃ v, e.vault (vaultRef t) = some v ∧
    Covered r tx (cover e.math t) (holds r e.holdings (accountID t) v)

def sequenceOK (old : Option Tree) (t : Tree) :=
  if old.any (fun a => decide (sequenceNo a > sequenceNo t)) then false else true

def entry (r : Rules) (tx : Nat) (e : Context) (old : Option Tree) (t : Tree) :=
  if !flagsOK r t then false
  else if !directory e t then false
  else if !sequenceOK old t then false
  else if debt e.math t < 0 then false
  else if cover e.math t < 0 then false
  else backing r tx e t

structure Sound (r : Rules) (tx : Nat) (e : Context) (old : Option Tree) (t : Tree) : Prop where
  privacy : v12 r = true → Privacy (flags t) (domain t)
  root : GoodDirectory e t
  monotone : ∀ a, old = some a → sequenceNo a ≤ sequenceNo t
  debtNonnegative : 0 ≤ debt e.math t
  coverNonnegative : 0 ≤ cover e.math t
  backing : Backed r tx e t

variable {r : Rules} {tx : Nat} {e : Context} {t : Tree} {old : Option Tree}
variable {d : Directory} {f : U32} {dom : Option Index} {b c : Int} {v : Vault}

theorem page_iff : page e d = true ↔ GoodPage e d := by
  unfold page GoodPage
  cases h : d.indexes with
  | nil => simp
  | cons i xs =>
    cases xs with
    | nil =>
      cases tag : e.tag i with
      | none => simp [tag]
      | some k =>
        by_cases a : k = 114
        · subst k; simp [tag]
        by_cases b : k = 127
        · subst k; simp [tag]
        simp [tag,a,b]
    | cons j rest => simp

theorem directory_iff : directory e t = true ↔ GoodDirectory e t := by
  by_cases z : owners t = 0#32 <;> cases h : e.directory (accountID t) <;>
    simp [directory,GoodDirectory,h,page_iff,z]

theorem mask_bit (i : Nat) : mask.getLsbD i = decide (16 = i) := by
  change (BitVec.twoPow 32 16 : BitVec 32).getLsbD i = _
  rw [BitVec.getLsbD_twoPow]
  simp

theorem allowed_flags : (f &&& ~~~mask) = 0 ↔ f = 0 ∨ f = mask := by
  constructor
  · intro eq
    have other : ∀ i, i < 32 → 16 ≠ i → f.getLsbD i = false := by
      intro i lt ne
      have k := congrArg (fun a : U32 => a.getLsbD i) eq
      dsimp only at k
      rw [BitVec.getLsbD_and,BitVec.getLsbD_not,mask_bit] at k
      simpa [lt,ne] using k
    cases b : f.getLsbD 16
    · left
      apply BitVec.eq_of_getLsbD_eq
      intro i lt
      by_cases atBit : 16 = i
      · subst i; simpa using b
      simpa using other i lt atBit
    · right
      apply BitVec.eq_of_getLsbD_eq
      intro i lt
      rw [mask_bit]
      by_cases atBit : 16 = i
      · subst i; simpa using b
      simp [other i lt atBit,atBit]
  · rintro (rfl|rfl)
    · decide
    · exact BitVec.and_not_self _

theorem privacy_iff : privacy f dom = true ↔ Privacy f dom := by
  by_cases a : f = 0#32 ∨ f = mask
  · have nz : mask ≠ 0#32 := by decide
    rcases a with rfl|rfl <;> cases dom <;>
      simp [privacy,Privacy,allowed_flags,BitVec.and_self,nz,Ne.symm nz]
  have neq : (f &&& ~~~mask) ≠ 0#32 := mt allowed_flags.mp a
  simp [privacy,Privacy,a,neq]

theorem flags_iff :
    flagsOK r t = true ↔ (v12 r = true → Privacy (flags t) (domain t)) := by
  cases h : v12 r <;> simp [flagsOK,h,privacy_iff]

theorem cleared_iff : cleared e t = true ↔ Cleared e t := by
  by_cases z : debt e.math t = 0
  · simp [cleared,Cleared,z]
  cases h : e.vault (vaultRef t) <;> simp [cleared,Cleared,z,h,BrokerScale.rounded_zero]

theorem remove_iff : remove tx e t = true ↔ MayRemove tx e t := by
  simp [remove,MayRemove,← cleared_iff,and_assoc,and_left_comm,and_comm]

theorem balance_iff : balanceOK r tx c b = true ↔ Covered r tx c b := by
  unfold Covered balanceOK
  cases cleanup r <;> by_cases h : tx = 75 <;> simp [h] <;> omega

theorem backing_iff : backing r tx e t = true ↔ Backed r tx e t := by
  cases h : e.vault (vaultRef t) <;> simp [backing,Backed,h,balance_iff]

theorem sequence_iff :
    sequenceOK old t = true ↔ (∀ a, old = some a → sequenceNo a ≤ sequenceNo t) := by
  cases old <;> simp [sequenceOK,BitVec.not_lt]

theorem entry_iff : entry r tx e old t = true ↔ Sound r tx e old t := by
  simp [entry,flags_iff,directory_iff,sequence_iff,backing_iff]
  exact ⟨fun ⟨p,g,s,a,b,c⟩ => ⟨p,g,s,a,b,c⟩,
    fun h => ⟨h.privacy,h.root,h.monotone,h.debtNonnegative,h.coverNonnegative,h.backing⟩⟩

theorem public_absent (s : Sound r tx e old t) (onRule : v12 r = true) (public : flags t = 0) :
    domain t = none := by
  cases h : domain t
  · rfl
  · have eq := (s.privacy onRule).2 _ h
    exact False.elim ((show (0 : U32) ≠ mask by decide) (public.symm.trans eq.1))

theorem one_entry (s : Sound r tx e old t) (zero : owners t = 0)
    (found : e.directory (accountID t) = some d) (i : Index) (mem : i ∈ d.indexes) :
    d.indexes = [i] ∧ (e.tag i = some 114 ∨ e.tag i = some 127) := by
  rcases (s.root zero d found).2.2 with empty|⟨j,single,tag⟩
  · simp [empty] at mem
  · simp [single] at mem
    subst j; exact ⟨single,tag⟩

theorem cover_bounds (s : Sound r tx e old t) (found : e.vault (vaultRef t) = some v) :
    Covered r tx (cover e.math t) (holds r e.holdings (accountID t) v) := by
  obtain ⟨u,id,ok⟩ := s.backing
  cases id.symm.trans found
  exact ok

theorem cover_equal (s : Sound r tx e old t) (found : e.vault (vaultRef t) = some v)
    (fix : cleanup r = true) (other : tx ≠ 75) :
    cover e.math t = holds r e.holdings (accountID t) v :=
  (cover_bounds s found).2 fix other

theorem balance_nonnegative (s : Sound r tx e old t) (found : e.vault (vaultRef t) = some v)
    (fix : cleanup r = true) (other : tx ≠ 75) :
    0 ≤ holds r e.holdings (accountID t) v := by
  rw [← cover_equal s found fix other]
  exact s.coverNonnegative

theorem debt_grid {q : Nat} (gone : MayRemove tx e t)
    (found : e.vault (vaultRef t) = some v) (grid : BrokerScale.Grid e.math v (debt e.math t) q) :
    (debt e.math t).natAbs < q := by
  rcases gone.2.2 with z|⟨u,h,dust⟩
  · simpa [z] using grid.pos
  · cases h.symm.trans found
    exact (BrokerScale.dust_iff_small grid).mp dust

theorem aligned_debt {q : Nat} (gone : MayRemove tx e t)
    (found : e.vault (vaultRef t) = some v) (grid : BrokerScale.Grid e.math v (debt e.math t) q)
    (aligned : (q : Int) ∣ debt e.math t) : debt e.math t = 0 := by
  rcases gone.2.2 with z|⟨u,h,dust⟩
  · exact z
  · cases h.symm.trans found
    exact (BrokerScale.unit_debt grid aligned).mp dust

end XRPL.BrokerPolicy
