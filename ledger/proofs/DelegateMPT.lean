import DelegateFields

/-! MPTokenIssuanceSet. Specialize preflight to the permission envelope
    obtained from an actual delegated lock or unlock grant. -/
namespace XRPL.DelegateMPT
open DelegateFields
open DelegateSet (Row)
open DelegateUtils (values)
open CommonStages (Early)
open Activation (enabled Rules)
open AmendmentTable

def family : Family := ⟨56,[
  ⟨65547,56,0xc0000001,[1376257,524299]⟩,
  ⟨65548,56,0xc0000002,[1376257,524299]⟩],by decide⟩

/-- Key options retain presence and the observed point-validation result.
    Metadata retains presence and byte length. -/
structure Packet where
  account : Nat
  issuance : Nat
  flags : Nat := 0
  holder : Option Nat := none
  domain : Bool := false
  metadata : Option Nat := none
  fee : Option Nat := none
  immutable : Option Nat := none
  issuerKey : Option Bool := none
  auditorKey : Option Bool := none
  deriving DecidableEq, Repr

def codes (x : Packet) := [1376257] ++ need x.holder.isSome 524299 ++ need x.domain 327714 ++
  need x.metadata.isSome 458782 ++ need x.fee.isSome 65540 ++ need x.immutable.isSome 131125 ++
  need x.issuerKey.isSome 458787 ++ need x.auditorKey.isSome 458796

def check (d : Nat) (row : Option Row) (x : Packet) : Early :=
  DelegateUtils.check (some d) row family.kind x.flags (codes x) .success

def run (t : DelegateGrant.Table) (d : Nat) (x : Packet) := check d (t x.account d) x

def Shape (x : Packet) := x.domain = false ∧ x.metadata = none ∧ x.fee = none ∧
  x.immutable = none ∧ x.issuerKey = none ∧ x.auditorKey = none

def extra (r : Rules) (x : Packet) :=
  !x.domain || (enabled r featurePermissionedDomains.id && enabled r featureSingleAssetVault.id)

def mutate (x : Packet) :=
  (x.flags &&& 0x1fc != 0) || x.metadata.isSome || x.fee.isSome || x.immutable.isSome

def privacy (x : Packet) := x.flags &&& 0x100 != 0

def strict (r : Rules) := enabled r featureSingleAssetVault.id ||
  enabled r featureDynamicMPT.id || enabled r featureConfidentialTransfer.id

def lock (x : Packet) := x.flags.testBit 0
def unlock (x : Packet) := x.flags.testBit 1

def preflight (r : Rules) (x : Packet) : Int :=
  let dyn := enabled r featureDynamicMPT.id
  let held := x.holder.isSome
  let keys := x.issuerKey.isSome || x.auditorKey.isSome
  let frozen := x.immutable.getD 0 &&& 0x80 != 0
  if mutate x && !dyn then -273 else
  if (keys || privacy x || frozen) && !(enabled r featureConfidentialTransfer.id) then -273 else
  if x.domain && held then -299 else
  if privacy x && held then -299 else
  if lock x && unlock x then -276 else
  if x.holder = some x.account then -299 else
  if strict r && (x.flags == 0) && !x.domain && !keys && !mutate x then -299 else
  if dyn && mutate x && held then -299 else
  if dyn && mutate x && (lock x || unlock x) then -299 else
  if dyn ∧ x.fee.getD 0 > 50000 then -251 else
  if dyn ∧ x.fee.getD 0 > 0 ∧ privacy x then -251 else
  if dyn ∧ x.metadata.getD 0 > 1024 then -299 else
  if dyn && x.immutable.any (fun k => k == 0 || (k &&& 0xfffcff01 != 0)) then -276 else
  if held && keys then -299 else
  if x.auditorKey.isSome && !x.issuerKey.isSome && !(enabled r featureConfidentialMPTKeyRotation.id)
    then -299 else
  if x.issuerKey = some false then -299 else
  if x.auditorKey = some false then -299 else 0

variable {r : Rules} {x : Packet} {row : Option Row} {d : Nat}

theorem has_iff : held family row ↔ 65547 ∈ values row ∨ 65548 ∈ values row := by
  simp [held,family]

theorem shape_iff (h : held family row) : fields family row (codes x) ↔ Shape x := by
  have same : ∀ p ∈ family.entries, p.fields = [1376257,524299] := by decide
  have good : ∀ c ∈ [1376257,524299], covers family row c :=
    fun _ m => (uniform h same).mpr (.inr m)
  have bad : ∀ c ∈ [327714,458782,65540,131125,458787,458796], ¬covers family row c := by
    simp only [uniform h same]
    decide
  simp only [Shape,codes,allowed_append,allowed_single,allowed_need,
    good 1376257 (by decide),good 524299 (by decide),
    bad 327714 (by decide),bad 458782 (by decide),bad 65540 (by decide),
    bad 131125 (by decide),bad 458787 (by decide),bad 458796 (by decide)]
  simp [and_assoc]

theorem check_iff : check d row x = .success ↔ 57 ∈ values row ∨
    ((65547 ∈ values row ∨ 65548 ∈ values row) ∧
      flags family row x.flags ∧ Shape x) := by
  rw [check,DelegateFields.check_iff,← has_iff,
    show family.kind+1 = 57 by rfl]
  by_cases h : held family row
  · simp [h,shape_iff h]
  simp [h]

theorem restrictions (bounded : x.flags < 2^32) (limited : 57 ∉ values row)
    (pass : check d row x = .success) :
    x.flags &&& 0x3ffffffc = 0 ∧
    (lock x = true → 65547 ∈ values row) ∧
    (unlock x = true → 65548 ∈ values row) := by
  have ok := ((check_iff.mp pass).resolve_left limited).2.1
  exact ⟨ceiling (word := 0xc0000003) bounded ok (by decide),
    fun h => one_bit (i := 0) bounded ok h (by decide),
    fun h => one_bit (i := 1) bounded ok h (by decide)⟩

theorem lock_shape (bounded : x.flags < 2^32) (limited : 57 ∉ values row)
    (pass : check d row x = .success) :
    Shape x ∧ extra r x = true ∧ mutate x = false ∧ privacy x = false := by
  have h := ((check_iff.mp pass).resolve_left limited).2.2
  have ⟨a,b,c,f,_,_⟩ := h
  have mask := (restrictions bounded limited pass).1
  have none (m : Nat) (sub : 0x3ffffffc &&& m = m) : x.flags &&& m = 0 := by
    calc
      x.flags &&& m = x.flags &&& (0x3ffffffc &&& m) := by rw [sub]
      _ = 0 := by rw [← Nat.and_assoc,mask,Nat.zero_and]
  exact ⟨h,by simp [extra,a],by simp [mutate,none 0x1fc (by decide),b,c,f],
    by simp [privacy,none 0x100 (by decide)]⟩

theorem flight (bounded : x.flags < 2^32) (limited : 57 ∉ values row)
    (pass : check d row x = .success) :
    preflight r x =
      if lock x && unlock x then -276
      else if x.holder = some x.account then -299
      else if strict r && (x.flags == 0) then -299 else 0 := by
  obtain ⟨⟨dom,meta,fee,imm,issuer,auditor⟩,_,noMut,priv⟩ :=
    lock_shape (r := r) bounded limited pass
  simp [preflight,noMut,priv,dom,meta,fee,imm,issuer,auditor]

theorem allowed_iff (bounded : x.flags < 2^32) (limited : 57 ∉ values row)
    (pass : check d row x = .success) :
    preflight r x = 0 ↔
    (lock x = true → unlock x = false) ∧ x.holder ≠ some x.account ∧
      (strict r = true → x.flags ≠ 0) := by
  rw [flight bounded limited pass]
  simp [CommonStages.ite_eq_iff]

end XRPL.DelegateMPT
