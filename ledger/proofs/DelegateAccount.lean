import DelegateFields
import DelegatePolicy
import AccountSettings

/-! AccountSet has granular rights but no issuable whole-transaction right.
    Preserve explicit zero SetFlag/ClearFlag presence through the sandbox. -/
namespace XRPL.DelegateAccount
open DelegateFields
open DelegateSet (Row Well)
open DelegateUtils (values)
open AccountFlags (Word)
open CommonStages (Early)
open Activation (Rules)

def family : Family := ⟨3,[
  ⟨65540,3,0xc0000000,[458759]⟩,
  ⟨65541,3,0xc0000000,[262145]⟩,
  ⟨65542,3,0xc0000000,[458754]⟩,
  ⟨65543,3,0xc0000000,[131083]⟩,
  ⟨65544,3,0xc0000000,[1048592]⟩],by decide⟩

structure Packet where
  flags : Word := 0
  setFlag : Option Word := none
  clearFlag : Option Word := none
  data : AccountSettings.Fields := {}
  deriving DecidableEq, Repr

def tx (x : Packet) : AccountSettings.Tx :=
  ⟨⟨x.flags,x.setFlag.getD 0,x.clearFlag.getD 0⟩,x.data⟩

def codes (x : Packet) :=
  need x.data.email.isSome 262145 ++ need x.data.locator.isSome 327687 ++
  need x.data.walletSize.isSome 131084 ++ need x.data.message.isSome 458754 ++
  need x.data.domain.isSome 458759 ++ need x.data.rate.isSome 131083 ++
  need x.setFlag.isSome 131105 ++ need x.clearFlag.isSome 131106 ++
  need x.data.tick.isSome 1048592 ++ need x.data.minter.isSome 524297

def check (d : Nat) (row : Option Row) (x : Packet) : Early :=
  DelegateUtils.check (some d) row family.kind x.flags.toNat (codes x) .success

def Shape (x : Packet) := x.data.locator = none ∧ x.data.walletSize = none ∧
  x.data.minter = none ∧ x.setFlag = none ∧ x.clearFlag = none

def Grants (row : Option Row) (x : Packet) :=
  (x.data.domain.isSome = true → 65540 ∈ values row) ∧
  (x.data.email.isSome = true → 65541 ∈ values row) ∧
  (x.data.message.isSome = true → 65542 ∈ values row) ∧
  (x.data.rate.isSome = true → 65543 ∈ values row) ∧
  (x.data.tick.isSome = true → 65544 ∈ values row)

def AnyGrant (row : Option Row) :=
  65540 ∈ values row ∨ 65541 ∈ values row ∨ 65542 ∈ values row ∨
    65543 ∈ values row ∨ 65544 ∈ values row

variable {x : Packet} {row : Option Row} {d : Nat} {r : Rules}
  {c : AccountSettings.Context} {s : AccountSettings.Row}

theorem limited (ok : Well row) : 4 ∉ values row := by
  intro h
  obtain ⟨prior,yes⟩ := DelegatePolicy.previous ok h
  have bad := (DelegateRegistry.whole_iff (k := 3) (r := prior) (by decide)).mp yes
  exact (by decide : 3 ∉ DelegateRegistry.full) bad.1

theorem held_iff : held family row ↔ AnyGrant row := by
  simp [held,AnyGrant,family]

theorem covers_iff {k : Nat} : covers family row k ↔ k ∈ common ∨
    (65540 ∈ values row ∧ k = 458759) ∨ (65541 ∈ values row ∧ k = 262145) ∨
    (65542 ∈ values row ∧ k = 458754) ∨ (65543 ∈ values row ∧ k = 131083) ∨
    (65544 ∈ values row ∧ k = 1048592) := by
  simp [covers,family]

theorem fields_iff : fields family row (codes x) ↔ Shape x ∧ Grants row x := by
  have separate : ∀ k ∈ [262145,327687,131084,458754,458759,131083,131105,131106,1048592,524297],
      k ∉ common := by decide
  simp only [codes,allowed_append,allowed_need,covers_iff,Shape,Grants,
    separate 262145 (by decide),separate 327687 (by decide),separate 131084 (by decide),
    separate 458754 (by decide),separate 458759 (by decide),separate 131083 (by decide),
    separate 131105 (by decide),separate 131106 (by decide),separate 1048592 (by decide),
    separate 524297 (by decide)]
  simp [and_assoc,and_comm,and_left_comm]

theorem check_iff (ok : Well row) : check d row x = .success ↔ AnyGrant row ∧
    x.flags.toNat &&& 0x3fffffff = 0 ∧ Shape x ∧ Grants row x := by
  rw [check,DelegateFields.check_iff,show family.kind+1 = 4 by rfl,or_iff_right (limited ok),
    fields_iff,← held_iff]
  by_cases h : held family row
  · simp [uniform_flags h (by decide)]
  simp [h]

theorem no_legacy (mask : x.flags.toNat &&& 0x3fffffff = 0) :
    ∀ i, i < 30 → x.flags.getLsbD i = false := by
  intro i hi
  have h := congrArg (fun n : Nat => n.testBit i) mask
  dsimp only at h
  have eq : (0x3fffffff : Nat) = 2^30-1 := by decide
  rw [eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.and_true,Nat.zero_testBit] at h
  exact h

theorem unchanged (mask : x.flags.toNat &&& 0x3fffffff = 0) (ok : Shape x)
    (w : Word) (escrow : Bool) :
    AccountFlags.output (tx x).change escrow w = w := by
  obtain ⟨_,_,_,set,clear⟩ := ok
  apply BitVec.eq_of_getLsbD_eq
  intro i small
  rw [AccountFlags.output_bit _ _ _ _ small]
  have off := no_legacy mask
  simp [-BitVec.getLsbD_eq_getElem, AccountFlags.atBit,AccountFlags.nextLock,AccountFlags.nextFreeze,AccountFlags.nextNoFreeze,
    AccountFlags.guarded,AccountFlags.ordinary,AccountFlags.off,AccountFlags.on_,AccountFlags.legacy,
    tx,set,clear,off 16 (by decide),off 17 (by decide),off 18 (by decide),off 19 (by decide),
    off 20 (by decide),off 21 (by decide)]
  have pick (n : Nat) : (if i = n then w.getLsbD n else w.getLsbD i) = w.getLsbD i := by
    split
    · rename_i yes
      rw [yes]
    rfl
  simp only [pick]

def run (t : DelegateGrant.Table) (d : Nat) (x : Packet) (r : Rules)
    (c : AccountSettings.Context) (s : AccountSettings.Row)
    (obs : CommonFlight.Context) (base : CommonFlight.Tx) :=
  let b := {base with src := c.source.toNat, delegate := some d}
  let flight := AccountSettings.invoke r (tx x) obs b
  let authorized := CommonStages.code (check d (t c.source.toNat d) x)
  CommonFlight.first [flight,authorized,AccountSettings.preclaim c (tx x).change (some s),
    AccountSettings.guardedApply c (tx x).change (some s)]

theorem run_iff {t : DelegateGrant.Table} {obs : CommonFlight.Context} {base : CommonFlight.Tx} :
    run t d x r c s obs base = 0 ↔
    AccountSettings.full r c (tx x) (some s) obs
      {base with src := c.source.toNat,delegate := some d} = 0 ∧
    check d (t c.source.toNat d) x = .success := by
  simp only [run,AccountSettings.full,CommonFlight.first_cons,CommonStages.code_zero,
    and_assoc,and_comm,and_left_comm]

def Frame (row : Option Row) (s out : AccountSettings.Row) :=
  out.flags = s.flags ∧ out.regular = s.regular ∧ out.fields.locator = s.fields.locator ∧
  out.fields.walletSize = s.fields.walletSize ∧ out.fields.minter = s.fields.minter ∧
  (65540 ∉ values row → out.fields.domain = s.fields.domain) ∧
  (65541 ∉ values row → out.fields.email = s.fields.email) ∧
  (65542 ∉ values row → out.fields.message = s.fields.message) ∧
  (65543 ∉ values row → out.fields.rate = s.fields.rate) ∧
  (65544 ∉ values row → out.fields.tick = s.fields.tick)

theorem omitted {α : Type} {v : Option α} {k : Nat}
    (guard : v.isSome = true → k ∈ values row) (denied : k ∉ values row) : v = none := by
  cases v with
  | none => rfl
  | some _ => exact (denied (guard rfl)).elim

theorem effect (ok : Well row) (pass : check d row x = .success) :
    Frame row s (AccountSettings.effect r c (tx x) s) ∧
    (AccountSettings.effect r c (tx x) s).tracked = s.tracked.map (fun _ => c.txid) := by
  obtain ⟨_,mask,shape,domain,email,message,rate,tick⟩ := (check_iff ok).mp pass
  have fixed := unchanged mask shape s.flags (AccountSettings.escrow r)
  obtain ⟨loc,_,_,set,clear⟩ := shape
  refine ⟨⟨fixed,rfl,?_,rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [AccountSettings.effect,AccountSettings.updateFields,tx,loc,AccountSettings.update]
  · simp [AccountSettings.effect,AccountSettings.updateFields,tx,set,clear]
  · intro no
    simp [AccountSettings.effect,AccountSettings.updateFields,tx,omitted domain no,AccountSettings.update]
  · intro no
    simp [AccountSettings.effect,AccountSettings.updateFields,tx,omitted email no,AccountSettings.update]
  · intro no
    simp [AccountSettings.effect,AccountSettings.updateFields,tx,omitted message no,AccountSettings.update]
  · intro no
    simp [AccountSettings.effect,AccountSettings.updateFields,tx,omitted rate no,AccountSettings.update]
  · intro no
    simp [AccountSettings.effect,AccountSettings.updateFields,tx,omitted tick no,AccountSettings.update]
  cases old : s.tracked <;> simp [AccountSettings.effect,AccountSettings.track,tx,set,clear,old]

theorem retained (ok : Well row) (pass : check d row x = .success) :
    Frame row s (AccountSettings.retain r c (tx x) s) := by
  unfold AccountSettings.retain
  split
  · exact (effect ok pass).1
  simp [Frame]

theorem changed {t : DelegateGrant.Table} {obs : CommonFlight.Context}
    {base : CommonFlight.Tx} (ok : Well (t c.source.toNat d)) (pass : run t d x r c s obs base = 0) :
    d ≠ c.source.toNat ∧ Activation.Active r AmendmentTable.featurePermissionDelegationV1_1.id ∧
      Frame (t c.source.toNat d) s (AccountSettings.retain r c (tx x) s) := by
  obtain ⟨full,granted⟩ := run_iff.mp pass
  have invoked := ((AccountSettings.full_iff ..).mp full).1
  have common := ((AccountSettings.invoke_iff ..).mp invoked).1
  have permission := ((CommonFlight.preflight1_iff ..).mp common).1
  obtain ⟨active,distinct,_⟩ := (CommonFlight.delegation_iff ..).mp permission d rfl
  exact ⟨distinct,Activation.enabled_iff.mp active,retained ok granted⟩

end XRPL.DelegateAccount
