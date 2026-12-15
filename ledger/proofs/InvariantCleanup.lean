import Activation
import Accounting

/-! Protocol checks on the active change list. Facts external to the XRP
    projection are observations of final fields and of post-state lookups. -/
namespace XRPL.InvariantCleanup
open Accounting (Entry Change clean)
open Activation (Rules enabled)

inductive Direct where
  | account | ownerDir | signerList | nftMin | nftMax | did
  deriving DecidableEq
inductive Pseudo where
  | amm | vault | loanBroker
  deriving DecidableEq

def direct : List Direct := [.account,.ownerDir,.signerList,.nftMin,.nftMax,.did]
def pseudo : List Pseudo := [.amm,.vault,.loanBroker]

structure Facts where
  -- Only consulted for entries with no modeled XRP slot.
  oldOther : Nat := 100
  newOther : Nat := 100
  owners : Nat := 0
  sponsoredOwnerCount : Bool := false
  sponsoringOwnerCount : Bool := false
  sponsoringAccountCount : Bool := false
  sponsor : Bool := false
  found : Direct → Bool := fun _ => false
  nextPage : Bool := false
  present : Pseudo → Bool := fun _ => false
  linked : Pseudo → Bool := fun _ => false

structure Event where
  edit : Change
  facts : Facts

def tag (other : Nat) : Entry → Nat
  | .account _ => 97
  | .escrow _ => 117
  | .channel .. => 120
  | .sponsorship _ => 144
  | .other => other

def source (e : Event) := e.edit.before.map (tag e.facts.oldOther)
def target (e : Event) := tag e.facts.newOther e.edit.after
def typeOK (e : Event) :=
  (source e).all (· == target e) && Catalog.entries.contains (target e)

def removed (e : Event) := e.edit.deleted && (source e == some 97)
def count (es : List Event) := (es.filter removed).length

def must : List Nat := [21,40,67,75]
def may : List Nat := [31,37]

def deletionOK (tx : Nat) (rc : Int) (n : BitVec 32) :=
  if must.contains tx && rc == 0 then n == 1
  else if may.contains tx && rc == 0 && n == 1 then true
  else n == 0

def increment (n : BitVec 32) (e : Event) := if removed e then n + 1 else n
def deleteCheck (tx : Nat) (rc : Int) (es : List Event) :=
  deletionOK tx rc (es.foldl increment 0)

def enforce (r : Rules) := enabled r AmendmentTable.fixCleanup3_2_0.id ||
  enabled r AmendmentTable.featureSponsor.id || enabled r AmendmentTable.featureSingleAssetVault.id ||
  enabled r AmendmentTable.featureLendingProtocol.id

def zeroed (e : Event) := match e.edit.after with
  | .account b => b == 0
  | _ => false

def noSponsor (f : Facts) := !(f.sponsoredOwnerCount || f.sponsoringOwnerCount ||
    f.sponsoringAccountCount || f.sponsor)

def clear (e : Event) := zeroed e && e.facts.owners == 0 && noSponsor e.facts &&
  !(direct.any e.facts.found) && !e.facts.nextPage &&
  !(pseudo.any fun k => e.facts.present k && e.facts.linked k)

def cleanup (r : Rules) (es : List Event) :=
  !enforce r || (es.filter removed).all clear

def sweep (tx : Nat) (rc : Int) := (must.contains tx || may.contains tx) && rc == 0

variable {es : List Event} {e : Event} {tx : Nat} {rc : Int} {r : Rules}

theorem type_iff (e : Event) :
    typeOK e = true ↔ (∀ v ∈ source e, v = target e) ∧ target e ∈ Catalog.entries := by
  cases h : source e <;> simp [typeOK,h]

theorem counted (es : List Event) (n : BitVec 32) :
    es.foldl increment n = n + BitVec.ofNat 32 (count es) := by
  induction es generalizing n with
  | nil => simp [count]
  | cons e es ih =>
    cases h : removed e <;> simp [increment,count,List.foldl_cons,h,ih,BitVec.ofNat_add,
      BitVec.add_assoc]
    rw [BitVec.add_comm (1#32)]

theorem narrow (size : es.length < 2^32) :
    (es.foldl increment 0).toNat = count es := by
  have bound : count es < 2^32 := Nat.lt_of_le_of_lt (List.length_filter_le ..) size
  rw [counted]
  simp [Nat.mod_eq_of_lt bound]

theorem delete_iff (size : es.length < 2^32) :
    deleteCheck tx rc es = true ↔
    if tx ∈ must ∧ rc = 0 then count es = 1
    else if tx ∈ may ∧ rc = 0 then count es ≤ 1 else count es = 0 := by
  have one : es.foldl increment 0 = 1 ↔ count es = 1 := by
    rw [BitVec.toNat_eq,narrow size]; rfl
  have zero : es.foldl increment 0 = 0 ↔ count es = 0 := by
    rw [BitVec.toNat_eq,narrow size]; rfl
  simp only [deleteCheck,deletionOK,Bool.and_eq_true,beq_iff_eq,List.contains_iff]
  split
  · exact (beq_iff_eq ..).trans one
  split
  · rename_i h
    simp [h.1,one.mp h.2]
  rename_i h
  simp only [beq_iff_eq,zero]
  split
  · rename_i ok
    have ne : count es ≠ 1 := fun eq => h ⟨ok,one.mpr eq⟩
    omega
  rfl

theorem at_most_one (size : es.length < 2^32) (ok : deleteCheck tx rc es = true) :
    count es ≤ 1 := by
  rw [delete_iff size] at ok
  split at ok
  · omega
  split at ok <;> omega

theorem privilege (size : es.length < 2^32) (ok : deleteCheck tx rc es = true)
    (mem : e ∈ es) (yes : removed e = true) : sweep tx rc = true := by
  have pos : 0 < count es :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,yes⟩)
  rw [delete_iff size] at ok
  simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff,beq_iff_eq]
  split at ok
  · rename_i h; exact ⟨.inl h.1,h.2⟩
  split at ok
  · rename_i h; exact ⟨.inr h.1,h.2⟩
  omega

theorem enforcement (r : Rules) :
    enforce r = true ↔ Activation.Active r AmendmentTable.fixCleanup3_2_0.id ∨
      Activation.Active r AmendmentTable.featureSponsor.id ∨
      Activation.Active r AmendmentTable.featureSingleAssetVault.id ∨
      Activation.Active r AmendmentTable.featureLendingProtocol.id := by
  simp only [enforce,Bool.or_eq_true,Activation.enabled_iff,or_assoc]

theorem absent_objects (active : enforce r = true) (ok : cleanup r es = true)
    (mem : e ∈ es) (yes : removed e = true) :
    zeroed e = true ∧ e.facts.owners = 0 ∧ noSponsor e.facts = true ∧
    (∀ k, e.facts.found k = false) ∧ e.facts.nextPage = false ∧
    (∀ k, e.facts.present k = true → e.facts.linked k = false) := by
  have fields := List.all_eq_true.mp (show (es.filter removed).all clear = true by
    simpa [cleanup,active] using ok) e (List.mem_filter.mpr ⟨mem,yes⟩)
  simp only [clear,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true,List.any_eq_false,
    Bool.not_eq_true',and_assoc] at fields
  obtain ⟨z,n,f,d,p,l⟩ := fields
  refine ⟨z,n,f,fun k => d k ?_,p,fun k h => ?_⟩
  · cases k <;> decide
  have one := l k (by cases k <;> decide)
  simpa [h] using one

theorem removed_iff (existsRow : e.edit.deleted = true → e.edit.before.isSome = true)
    (types : typeOK e = true) :
    removed e = true ↔ e.edit.deleted = true ∧ target e = 97 := by
  have same := (type_iff e).mp types
  cases d : e.edit.deleted with
  | false => simp [removed,d]
  | true =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (existsRow d)
    have s : source e = some (tag e.facts.oldOther x) := by simp [source,hx]
    have eq := same.1 _ (by rw [s]; exact Option.mem_some_self _)
    simp [removed,d,s,eq]

theorem clean_entries (size : es.length < 2^32)
    (history : ∀ v ∈ es, v.edit.deleted = true → v.edit.before.isSome = true)
    (types : es.all typeOK = true) (allowed : deleteCheck tx rc es = true)
    (deleted : cleanup r es = true)
    (policy : sweep tx rc = true → enforce r = true) :
    (es.map Event.edit).all clean = true := by
  rw [List.all_eq_true]
  intro c mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  have eq := removed_iff (history v hv) (List.all_eq_true.mp types v hv)
  cases hv₁ : v.edit.after with
  | account n =>
    cases hd : v.edit.deleted with
    | false => simp [clean,hv₁,hd]
    | true =>
      have yes := eq.mpr ⟨hd,by simp [target,hv₁,tag]⟩
      have z := (absent_objects (policy (privilege size allowed hv yes)) deleted hv yes).1
      simpa [zeroed,clean,hv₁,hd] using z
  | _ => simp [clean,hv₁]

end XRPL.InvariantCleanup
