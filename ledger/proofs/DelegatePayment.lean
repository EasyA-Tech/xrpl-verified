import DelegateFields
import GranularPayment

/-! Derive payment rights from the row, then check the actual projected
    payment shape, asset, issuer, line orientation and amount. -/
namespace XRPL.DelegatePayment
open DelegateFields
open DelegateSet (Row)
open DelegateUtils (values granular)
open GranularPayment (Request Rights balance destLimit Direct Allowed)
open CommonStages (Early)
open Activation (Rules)

def family : Family := ⟨0,[
  ⟨65545,0,0xc0000000,DelegateRegistry.payments⟩,
  ⟨65546,0,0xc0000000,DelegateRegistry.payments⟩],by decide⟩

structure Packet where
  pay : Request
  flags : Nat := 0
  invoice : Bool := false
  tag : Bool := false
  credentials : Bool := false
  paths : Bool := false
  deliverMin : Bool := false
  domain : Bool := false

def codes (x : Packet) :=
  [524291] ++ [393217] ++ need x.pay.sendMax.isSome 393225 ++ need x.invoice 327697 ++
    need x.tag 131086 ++ need x.credentials 1245189 ++ need x.paths 1179649 ++
    need x.deliverMin 393226 ++ need x.domain 327714

def rights (old : Option Row) : Rights :=
  ⟨(granular old 0).contains 65545,(granular old 0).contains 65546⟩

def cleanup (r : Rules) := Activation.enabled r AmendmentTable.fixCleanup3_4_0.id

def semantic (r : Rules) (old : Option Row) (x : Packet) : Early :=
  if GranularPayment.check (cleanup r) (rights old) x.pay = 0 then .success else .noDelegate

def check (d : Nat) (old : Option Row) (r : Rules) (x : Packet) :=
  DelegateUtils.check (some d) old family.kind x.flags (codes x) (semantic r old x)

def run (t : DelegateGrant.Table) (d : Nat) (r : Rules) (x : Packet) :=
  check d (t x.pay.src d) r x

def Shape (x : Packet) :=
  x.flags &&& 0x3fffffff = 0 ∧ x.paths = false ∧ x.deliverMin = false ∧ x.domain = false

variable {old : Option Row} {r : Rules} {x : Packet} {d : Nat}

theorem mint_iff : (rights old).mint = true ↔ 65545 ∈ values old := by
  simp [rights,DelegateUtils.granular_iff,
    show DelegateRegistry.target 65545 = some 0 by decide]

theorem burn_iff : (rights old).burn = true ↔ 65546 ∈ values old := by
  simp [rights,DelegateUtils.granular_iff,
    show DelegateRegistry.target 65546 = some 0 by decide]

theorem has_iff : held family old ↔ 65545 ∈ values old ∨ 65546 ∈ values old := by
  simp [held,family]

theorem shape_iff (h : held family old) :
    flags family old x.flags ∧ fields family old (codes x) ↔ Shape x := by
  have same : ∀ p ∈ family.entries, p.fields = DelegateRegistry.payments := by decide
  have codes_iff (k) := uniform (k := k) h same
  have good : ∀ k ∈ DelegateRegistry.payments, covers family old k :=
    fun k m => (codes_iff k).mpr (.inr m)
  have bad : ∀ k ∈ [1179649,393226,327714], ¬covers family old k := by
    simp only [codes_iff]
    decide
  rw [uniform_flags h (by decide)]
  simp only [Shape,codes,allowed_append,allowed_single,allowed_need,
    good 524291 (by decide),good 393217 (by decide),good 393225 (by decide),
    good 327697 (by decide),good 131086 (by decide),good 1245189 (by decide),
    bad 1179649 (by decide),bad 393226 (by decide),bad 327714 (by decide)]
  simp [and_assoc]

theorem semantic_iff : semantic r old x = .success ↔ Allowed (cleanup r) (rights old) x.pay := by
  simp [semantic,← GranularPayment.check_iff,GranularPayment.ok]

theorem check_iff : check d old r x = .success ↔ 1 ∈ values old ∨
    ((65545 ∈ values old ∨ 65546 ∈ values old) ∧ Shape x ∧
      Allowed (cleanup r) (rights old) x.pay) := by
  rw [check,DelegateFields.check_iff,semantic_iff,← has_iff,
    show family.kind+1 = 1 by rfl]
  by_cases h : held family old
  · rw [← shape_iff (old := old) h,and_assoc]
  simp [h]

theorem xrp (asset : x.pay.asset = .xrp) :
    check d old r x = .success ↔ 1 ∈ values old := by
  simp [check_iff,Allowed,asset]

theorem mpt {seq issuer : Nat} (asset : x.pay.asset = .mpt seq issuer) :
    check d old r x = .success ↔ 1 ∈ values old ∨
      (Shape x ∧ Direct x.pay ∧
       ((65545 ∈ values old ∧ issuer = x.pay.src) ∨
        (65546 ∈ values old ∧ issuer = x.pay.dst))) := by
  simp only [check_iff,Allowed,asset,mint_iff,burn_iff]
  apply or_congr_right
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  exact h.2.2.imp And.left And.left

theorem iou {currency issuer : Nat} (asset : x.pay.asset = .iou currency issuer) :
    check d old r x = .success ↔ 1 ∈ values old ∨
      ((65545 ∈ values old ∨ 65546 ∈ values old) ∧ Shape x ∧ Direct x.pay ∧
       (issuer = x.pay.src ∨ issuer = x.pay.dst) ∧
       ∃ l, x.pay.line = some l ∧
         let low := decide (x.pay.src < x.pay.dst)
         GranularPayment.Required (cleanup r) (rights old) (balance low l)
           (destLimit low l).value x.pay.delivered.value) := by
  simp only [check_iff,Allowed,asset]

theorem split {currency issuer : Nat} (asset : x.pay.asset = .iou currency issuer)
    (positive : 0 < x.pay.delivered.value) (fix : cleanup r = true)
    (limited : 1 ∉ values old) (pass : check d old r x = .success) :
    Shape x ∧ Direct x.pay ∧ (issuer = x.pay.src ∨ issuer = x.pay.dst) ∧
    ∃ l, x.pay.line = some l ∧
      let low := decide (x.pay.src < x.pay.dst)
      let bal := balance low l
      let qty := x.pay.delivered.value
      (0 < GranularPayment.redeemed bal qty → 65546 ∈ values old) ∧
      (0 < GranularPayment.issued bal qty → 65545 ∈ values old ∧ 0 < (destLimit low l).value) := by
  obtain ⟨_,shape,direct,endpoint,l,eq,req⟩ := ((iou asset).mp pass).resolve_left limited
  refine ⟨shape,direct,endpoint,l,eq,?_⟩
  dsimp only at req ⊢
  rwa [fix,GranularPayment.cleanup_iff positive,GranularPayment.canMint,mint_iff,burn_iff] at req

theorem direct (limited : 1 ∉ values old) (pass : check d old r x = .success) :
    Shape x ∧ Direct x.pay := by
  have h := (check_iff.mp pass).resolve_left limited
  exact ⟨h.2.1,h.2.2.1⟩

def caller (old : Option Row) (x : Packet) : GranularPayment.Caller :=
  let p := DelegateUtils.observations old family.kind x.flags (codes x)
  ⟨true,p.row,p.whole,p.granular,p.sandbox⟩

theorem same_invocation :
    CommonStages.code (check d old r x) =
      GranularPayment.invoke (caller old x) (cleanup r) (rights old) x.pay := by
  let obs := DelegateUtils.observations old family.kind x.flags (codes x)
  have pair : obs.held = ((rights old).mint || (rights old).burn) := by
    apply Bool.eq_iff_iff.mpr
    change (! (granular old family.kind).isEmpty) = true ↔ _
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff,held_iff,has_iff]
    simp only [Bool.or_eq_true,mint_iff,burn_iff]
  have sem : CommonStages.code (semantic r old x) =
      GranularPayment.check (cleanup r) (rights old) x.pay := by
    rcases GranularPayment.check_codes (cleanup r) (rights old) x.pay with h | h <;>
      rw [semantic,h] <;> rfl
  change CommonStages.code (CommonStages.invokeCheckPermission (some d) obs (semantic r old x)) =
    GranularPayment.invoke ⟨true,obs.row,obs.whole,obs.granular,obs.sandbox⟩ _ _ _
  rw [GranularPayment.invoke,← pair]
  cases a : obs.row <;> cases b : obs.whole <;> cases c : obs.granular <;>
    cases e : obs.held <;> cases f : obs.sandbox <;>
      simp [CommonStages.invokeCheckPermission,CommonStages.checkPermission,a,b,c,e,f,
        sem,GranularPayment.ok,GranularPayment.denied] <;> rfl

end XRPL.DelegatePayment
