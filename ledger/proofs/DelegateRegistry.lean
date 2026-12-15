import Activation

/-! Transaction-wide and granular permission declarations in rippled 3.5.0.
    Field codes are packed SField codes. -/
namespace XRPL.DelegateRegistry
open Activation (Rules)

def full : List Nat :=
  [0,1,2,4,7,8,10,13,14,15,16,17,18,19,20,25,26,27,28,29,30,31,35,36,37,38,39,40,
   41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,86,87,88,89,91,92]

structure Entry where
  value : Nat
  kind : Nat
  flags : Nat
  fields : List Nat
  deriving DecidableEq, Repr

def payments : List Nat := [524291,393217,393225,327697,131086,1245189]

def table : List Entry := [
  ⟨65537,20,0xc0010000,[393219]⟩, -- TrustlineAuthorize
  ⟨65538,20,0xc0100000,[393219]⟩, -- TrustlineFreeze
  ⟨65539,20,0xc0200000,[393219]⟩, -- TrustlineUnfreeze
  ⟨65540,3,0xc0000000,[458759]⟩, -- AccountDomainSet
  ⟨65541,3,0xc0000000,[262145]⟩, -- AccountEmailHashSet
  ⟨65542,3,0xc0000000,[458754]⟩, -- AccountMessageKeySet
  ⟨65543,3,0xc0000000,[131083]⟩, -- AccountTransferRateSet
  ⟨65544,3,0xc0000000,[1048592]⟩, -- AccountTickSizeSet
  ⟨65545,0,0xc0000000,payments⟩, -- PaymentMint
  ⟨65546,0,0xc0000000,payments⟩, -- PaymentBurn
  ⟨65547,56,0xc0000001,[1376257,524299]⟩, -- MPTokenIssuanceLock
  ⟨65548,56,0xc0000002,[1376257,524299]⟩] -- MPTokenIssuanceUnlock

def lookup (value : Nat) := table.find? (fun p => p.value == value)
def target (value : Nat) := (lookup value).map Entry.kind
def hasGranular (kind : Nat) := table.any (fun p => p.kind == kind)

def decode (value : Nat) : Option Nat :=
  if value = 0 ∨ value > 65536 then none else some (value-1)

def active (r : Rules) (kind : Nat) : Bool := Activation.typeGate r kind == some true

def delegable (r : Rules) (value : Nat) : Bool :=
  if value = 0 then false else
  match target value with
  | some kind => active r kind
  | none =>
    match decode value with
    | none => false
    | some kind => full.contains kind && active r kind

theorem size : full.length = 57 ∧ table.length = 12 ∧
    full.Nodup ∧ (table.map Entry.value).Nodup := by decide


variable {r : Rules} {v k : Nat} {p : Entry}

def codes (a : Entry) := a.fields ++ Registry.transactionsCommon.map Template.Spec.code

def compatible (a : Entry) :=
  match FormatCheck.select true a.kind with
  | none => false
  | some fmt => (codes a).all (fun c => (fmt.fields.map Template.Spec.code).contains c)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem declarations : (∀ k ∈ full, k ∈ Catalog.transactions ∧ k < 65536) ∧
    ∀ a ∈ table, 65536 < a.value ∧ a.value < 2^32 ∧ a.flags < 2^32 ∧
      a.kind ∈ Catalog.transactions ∧ compatible a = true ∧ lookup a.value = some a := by
  decide

theorem template (h : p ∈ table) : ∃ fmt, FormatCheck.select true p.kind = some fmt ∧
    ∀ c ∈ codes p, c ∈ fmt.fields.map Template.Spec.code := by
  have fits := (declarations.2 p h).2.2.2.2.1
  cases hit : FormatCheck.select true p.kind with
  | none => simp [compatible,hit] at fits
  | some fmt => exact ⟨fmt,rfl,by simpa [compatible,hit,List.all_eq_true] using fits⟩

theorem lookup_iff : lookup v = some p ↔ p ∈ table ∧ p.value = v := by
  constructor
  · intro h
    have eq := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,eq_of_beq eq⟩
  · rintro ⟨h,rfl⟩
    exact (declarations.2 p h).2.2.2.2.2

theorem target_iff : target v = some k ↔ ∃ a ∈ table, a.value = v ∧ a.kind = k := by
  simp [target,Option.map_eq_some,lookup_iff,and_assoc]

theorem target_range (h : target v = some k) : 65536 < v := by
  obtain ⟨a,ha,rfl,_⟩ := target_iff.mp h
  exact (declarations.2 _ ha).1

theorem target_small (small : v ≤ 65536) : target v = none := by
  cases h : target v with
  | none => rfl
  | some k => exact (Nat.not_le.mpr (target_range h) small).elim

theorem decode_iff : decode v = some k ↔ k < 65536 ∧ v = k+1 := by
  unfold decode
  split <;> simp <;> omega

theorem whole_iff (small : k < 65536) : delegable r (k+1) = true ↔
    k ∈ full ∧ Activation.typeGate r k = some true := by
  simp [delegable,target_small small,decode_iff.mpr ⟨small,rfl⟩,active]

theorem granular_iff (h : target v = some k) :
    delegable r v = true ↔ Activation.typeGate r k = some true := by
  have nz : v ≠ 0 := by have := target_range h; omega
  simp [delegable,nz,h,active]

theorem delegable_iff : delegable r v = true ↔
    (∃ k ∈ full, v = k+1 ∧ Activation.typeGate r k = some true) ∨
    (∃ k, target v = some k ∧ Activation.typeGate r k = some true) := by
  constructor
  · intro ok
    cases h : target v with
    | some k => exact .inr ⟨k,rfl,(granular_iff h).mp ok⟩
    | none =>
      cases d : decode v with
      | none => simp [delegable,h,d] at ok
      | some k =>
        obtain ⟨small,rfl⟩ := decode_iff.mp d
        obtain ⟨eligible,active⟩ := (whole_iff small).mp ok
        exact .inl ⟨k,eligible,rfl,active⟩
  · rintro (⟨k,h,rfl,ok⟩ | ⟨k,h,ok⟩)
    · exact (whole_iff (declarations.1 k h).2).mpr ⟨h,ok⟩
    · exact (granular_iff h).mpr ok

theorem monotone {s : Rules} (extension : ∀ i, Activation.Active r i → Activation.Active s i)
    (ok : delegable r v = true) : delegable s v = true := by
  rw [delegable_iff] at ok ⊢
  rcases ok with ⟨k,h,a,b⟩|⟨k,h,b⟩
  · exact .inl ⟨k,h,a,Activation.monotone extension b⟩
  · exact .inr ⟨k,h,Activation.monotone extension b⟩

theorem account_only (r : Rules) : delegable r 4 = false ∧
    ∀ v ∈ [65540,65541,65542,65543,65544], delegable r v = true := by
  have restricted : 3 ∉ full := by decide
  have account : ∀ v ∈ [65540,65541,65542,65543,65544], target v = some 3 := by decide
  constructor
  · exact Bool.eq_false_iff.mpr (fun h => restricted ((whole_iff (k := 3) (by decide)).mp h).1)
  · intro v h
    exact (granular_iff (account _ h)).mpr (Activation.ungated (by decide) _)

theorem mpt (r : Rules) (v : Nat) (h : v ∈ [57,65547,65548]) :
    delegable r v = true ↔ Activation.Active r AmendmentTable.featureMPTokensV1.id := by
  have gate : Activation.typeGate r 56 = some true ↔
      Activation.Active r AmendmentTable.featureMPTokensV1.id :=
    Activation.gated (by decide) (by decide)
  rcases List.mem_cons.mp h with rfl | rest
  · have h : 56 ∈ full := by decide
    rw [whole_iff (k := 56) (by decide),gate,and_iff_right h]
  · have eq : ∀ v ∈ [65547,65548], target v = some 56 := by decide
    exact (granular_iff (eq _ rest)).trans gate


end XRPL.DelegateRegistry
