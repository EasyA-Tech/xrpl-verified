import AmendmentTable
import Amendments
import FormatCheck

/-! Amendment lookup at a fixed snapshot. Coverage of TxSettings is distinct
    from behavioral coverage of per-type checks. See Activation.md. -/
namespace XRPL.Activation
open AmendmentTable

structure Rules where
  presets : List Nat
  ledger : List Nat
  deriving Repr

/-- The ledger contribution needs a digest and a readable amendments entry. -/
def loadRules (presets : List Nat) (hasDigest : Bool) (entry : Option (List Nat)) : Rules :=
  ⟨presets,if hasDigest then entry.getD [] else []⟩

def enabled (r : Rules) (id : Nat) : Bool := r.presets.contains id || r.ledger.contains id

def Active (r : Rules) (id : Nat) : Prop := id ∈ r.presets ∨ id ∈ r.ledger

def change (k : Nat) : Bool := k == 100 || k == 101 || k == 102

/-- None denotes an unknown type. Some 0 denotes a declared type without a gate. -/
def gate (k : Nat) : Option Nat := Prod.snd <$> gates.find? (fun row => row.1 == k)

def typeGate (r : Rules) (k : Nat) : Option Bool :=
  (fun id => id == 0 || enabled r id) <$> gate k

inductive Stage where
  | unknown
  | system
  | typeDisabled
  | extraDisabled
  | proceed
  deriving DecidableEq, Repr

/-- Only the first two checks of ordinary invokePreflight. "extra" is
    T::checkExtraFeatures. System transactions use a different function. -/
def dispatch (r : Rules) (k : Nat) (extra : Bool) : Stage :=
  match typeGate r k with
  | none => .unknown
  | some pass =>
    if change k then .system
    else if !pass then .typeDisabled
    else if !extra then .extraDisabled
    else .proceed

variable {r s : Rules} {k id j : Nat} {extra : Bool}

theorem enabled_iff : enabled r id = true ↔ Active r id := by
  simp [enabled,Active]

theorem loaded (presets : List Nat) (digest : Bool) (field : Option (List Nat)) (id : Nat) :
    enabled (loadRules presets digest field) id = true ↔
      id ∈ presets ∨ (digest = true ∧ ∃ ids, field = some ids ∧ id ∈ ids) := by
  cases digest <;> cases field <;> simp [enabled_iff,Active,loadRules]

theorem gate_unique {rows : List (Nat × Nat)} (unique : (rows.map Prod.fst).Nodup)
    (h : (k,id) ∈ rows) (g : (k,j) ∈ rows) : id = j := by
  induction rows with
  | nil => contradiction
  | cons row rows ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp h with rfl|mem <;> rcases List.mem_cons.mp g with eq|mem'
    · exact (Prod.mk.inj eq).2.symm
    · exact (fresh (List.mem_map.mpr ⟨_,mem',rfl⟩)).elim
    · subst row
      exact (fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)).elim
    · exact ih tail mem mem'

theorem gate_iff : gate k = some id ↔ (k,id) ∈ gates := by
  rw [gate,Option.map_eq_some]
  constructor
  · rintro ⟨⟨tag,x⟩,found,rfl⟩
    have same := List.find?_some found
    change (tag == k) = true at same
    rw [beq_iff_eq] at same
    subst tag
    exact List.mem_of_find?_eq_some found
  intro h
  cases hit : gates.find? (fun row => row.1 == k) with
  | none =>
    have absent := List.find?_eq_none.mp hit _ h
    simp at absent
  | some pair =>
    obtain ⟨tag,x⟩ := pair
    have same := List.find?_some hit
    change (tag == k) = true at same
    rw [beq_iff_eq] at same
    subst tag
    exact ⟨_,rfl,gate_unique tx_unique (List.mem_of_find?_eq_some hit) h⟩

theorem registered : (∃ id, gate k = some id) ↔ k ∈ Catalog.transactions := by
  rw [← keys.1]
  simp only [gate_iff,List.mem_map]
  constructor
  · rintro ⟨i,mem⟩
    exact ⟨_,mem,rfl⟩
  · rintro ⟨⟨tag,i⟩,mem,eq⟩
    change tag = k at eq
    subst tag
    exact ⟨_,mem⟩

theorem table_agrees : (∃ id, gate k = some id) ↔
    ∃ f, FormatCheck.select true k = some f := by
  rw [registered,← show (FormatCheck.table true).map Registry.Format.kind =
      Catalog.transactions from (FormatCheck.table_keys true).1]
  simp [List.mem_map,FormatCheck.select_iff]

theorem gate_known (g : gate k = some id) (nz : id ≠ 0) :
    ∃ a ∈ entries, a.id = id ∧ a.retired = false ∧ 0 < id ∧ id < 2^256 := by
  obtain ⟨a,mem,rfl,live⟩ := gate_target (gate_iff.mp g) nz
  exact ⟨a,mem,rfl,live,id_range _ mem⟩

theorem unknown_iff : typeGate r k = none ↔ k ∉ Catalog.transactions := by
  rw [← registered]
  cases h : gate k <;> simp [typeGate,h]

theorem open_iff : typeGate r k = some true ↔
    ∃ i, (k,i) ∈ gates ∧ (i = 0 ∨ Active r i) := by
  simp [typeGate,Option.map_eq_some,gate_iff,enabled_iff]

theorem shut_iff : typeGate r k = some false ↔
    ∃ i, (k,i) ∈ gates ∧ i ≠ 0 ∧ ¬Active r i := by
  simp [typeGate,Option.map_eq_some,gate_iff,enabled_iff,Bool.eq_false_iff]

theorem gated (g : gate k = some id) (nz : id ≠ 0) :
    typeGate r k = some true ↔ Active r id := by
  simp [typeGate,g,nz,enabled_iff]

theorem ungated (g : gate k = some 0) (r : Rules) : typeGate r k = some true := by
  simp [typeGate,g]

theorem change_iff : change k = true ↔ k ∈ [100,101,102] := by
  simp [change,or_assoc]

theorem change_ungated (h : change k = true) : gate k = some 0 := by
  have mem := change_iff.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> decide

theorem total_counts :
    (gates.filter fun p => change p.1).length = 3 ∧
    (gates.filter fun p => !change p.1 && p.2 == 0).length = 25 ∧
    (gates.filter fun p => !change p.1 && p.2 != 0).length = 58 := by decide

theorem dispatch_proceed : dispatch r k extra = .proceed ↔
    change k = false ∧ typeGate r k = some true ∧ extra = true := by
  cases h : typeGate r k with
  | none => simp [dispatch,h]
  | some pass => cases pass <;> cases c : change k <;> cases extra <;> simp [dispatch,h,c]

theorem dispatch_system : dispatch r k extra = .system ↔ change k = true := by
  cases c : change k with
  | true => simp [dispatch,ungated (change_ungated c),c]
  | false =>
    cases h : typeGate r k with
    | none => simp [dispatch,h]
    | some pass => cases pass <;> cases extra <;> simp [dispatch,h,c]

theorem dispatch_disabled :
    (dispatch r k extra = .typeDisabled ↔ change k = false ∧ typeGate r k = some false) ∧
    (dispatch r k extra = .extraDisabled ↔
      change k = false ∧ typeGate r k = some true ∧ extra = false) := by
  cases h : typeGate r k with
  | none => simp [dispatch,h]
  | some pass => cases pass <;> cases c : change k <;> cases extra <;> simp [dispatch,h,c]

/-- Monotonicity of the declared gate only. Some later feature checks are
    intentionally more restrictive when additional amendments are enabled. -/
theorem monotone (extension : ∀ a, Active r a → Active s a)
    (passed : typeGate r k = some true) : typeGate s k = some true := by
  obtain ⟨a,mem,ok⟩ := open_iff.mp passed
  exact open_iff.mpr ⟨a,mem,ok.imp_right (extension a)⟩

theorem depends_only_on_target (g : gate k = some id)
    (eq : Active r id ↔ Active s id) : typeGate r k = typeGate s k := by
  have same : enabled r id = enabled s id := by
    apply Bool.eq_iff_iff.mpr
    rwa [enabled_iff,enabled_iff]
  simp [typeGate,g,same]

def activate (r : Rules) (id : Nat) : Rules := { r with ledger := id :: r.ledger }

theorem activation_effect (g : gate k = some id) (r : Rules) (j : Nat) :
    typeGate (activate r j) k = some true ↔
      typeGate r k = some true ∨ id = j := by
  simp [typeGate,g,enabled_iff,Active,activate,or_assoc,or_left_comm,or_comm]

theorem activation_witness (blocked : typeGate r k = some false) :
    ∃ a ∈ entries, a.retired = false ∧ ¬Active r a.id ∧
      ∀ j, typeGate (activate r j) k = some true ↔ j = a.id := by
  obtain ⟨i,mem,nz,off⟩ := shut_iff.mp blocked
  have g := gate_iff.mpr mem
  obtain ⟨a,amem,rfl,live,_⟩ := gate_known g nz
  exact ⟨a,amem,live,off,fun j => by rw [activation_effect g,blocked]; simp [eq_comm]⟩

/-- Link the earlier one-amendment voting model only when its history is
    known to describe inclusion in this particular rules snapshot. -/
theorem history_gate (g : gate k = some id) (nz : id ≠ 0)
    (delay : Nat) (history : List Amendments.Round)
    (reflects : id ∈ r.ledger ↔ Amendments.run delay history = .enabled) :
    typeGate r k = some true ↔ id ∈ r.presets ∨ Amendments.EnabledProof delay history := by
  rw [gated g nz,Active,reflects,Amendments.activation_iff]

theorem unsupported_example :
    featureCosign.supported = false ∧
    gate 95 = some featureCosign.id ∧
    typeGate ⟨[],[featureCosign.id]⟩ 95 = some true := by decide

theorem supported_example :
    featureAMM.supported = true ∧
    gate 35 = some featureAMM.id ∧
    typeGate ⟨[],[]⟩ 35 = some false := by decide

theorem payment_gate (r : Rules) : typeGate r 0 = some true :=
  ungated (by decide) r

theorem payment_dispatch (r : Rules) (extra : Bool) :
    dispatch r 0 extra = .proceed ↔ extra = true := by
  simp [dispatch_proceed,payment_gate,change]

def paymentExtra (r : Rules) (credentials domain : Bool) : Bool :=
  if credentials && !enabled r featureCredentials.id then false
  else if domain && !enabled r featurePermissionedDEX.id then false
  else true

def paymentFields (r : Rules) (xs : List Template.Field) : Bool :=
  paymentExtra r (xs.any (fun f => f.code == 1245189)) (xs.any (fun f => f.code == 327714))

theorem payment_extra_iff {credentials domain : Bool} :
    paymentExtra r credentials domain = true ↔
      (credentials = true → Active r featureCredentials.id) ∧
      (domain = true → Active r featurePermissionedDEX.id) := by
  cases credentials <;> cases domain <;> simp [paymentExtra,enabled_iff]

theorem payment_fields_iff (r : Rules) (xs : List Template.Field) :
    dispatch r 0 (paymentFields r xs) = .proceed ↔
      (1245189 ∈ xs.map Template.Field.code → Active r featureCredentials.id) ∧
      (327714 ∈ xs.map Template.Field.code → Active r featurePermissionedDEX.id) := by
  simp [payment_dispatch,paymentFields,payment_extra_iff,List.any_eq_true,List.mem_map]

abbrev Flags := BitVec 32

def fullyCanonical : Flags := 0x80000000
def innerBatch : Flags := 0x40000000
def noDirect : Flags := 0x00010000
def partialPayment : Flags := 0x00020000
def limitQuality : Flags := 0x00040000
def sponsorCreated : Flags := 0x00080000
def universal : Flags := fullyCanonical ||| innerBatch

def paymentMask (r : Rules) (dstMPT : Bool) : Flags :=
  if dstMPT && !enabled r featureMPTokensV2.id then ~~~(universal ||| partialPayment)
  else ~~~(universal ||| noDirect ||| partialPayment ||| limitQuality ||| sponsorCreated)

def changeMask (r : Rules) : Flags :=
  if enabled r featureLendingProtocol.id then ~~~(universal ||| 0x00010000 ||| 0x00020000)
  else 0

theorem payment_masks (r : Rules) :
    paymentMask r false = 0x3ff0ffff ∧
    paymentMask r true = if enabled r featureMPTokensV2.id then 0x3ff0ffff else 0x3ffdffff := by
  cases h : enabled r featureMPTokensV2.id <;> simp only [paymentMask,h] <;> exact ⟨rfl,rfl⟩

theorem system_mask (r : Rules) :
    changeMask r = if enabled r featureLendingProtocol.id then 0x3ffcffff else 0 := by
  rfl

def clear (flags mask : Flags) : Bool := (flags &&& mask) == 0

/-- Projection onto flag conditions along the direct native-to-native path,
    including the existing-destination condition from preclaim. -/
def directFlags (r : Rules) (parent existing : Bool) (flags : Flags) : Bool :=
  let inner := !clear flags innerBatch
  let sponsored := !clear flags sponsorCreated
  clear flags (paymentMask r false) &&
    (!inner || enabled r featureBatchV1_1.id) && (inner == parent) &&
    (!sponsored || enabled r featureSponsor.id) &&
    clear flags partialPayment && clear flags limitQuality && clear flags noDirect &&
    !(existing && sponsored)

theorem clear_union (flags a b : Flags) :
    clear flags (a ||| b) = (clear flags a && clear flags b) := by
  have h : flags &&& (a ||| b) = flags &&& a ||| flags &&& b := by
    rw [BitVec.toNat_eq]
    simp only [BitVec.toNat_and,BitVec.toNat_or,Nat.and_or_distrib_left]
  apply Bool.eq_iff_iff.mpr
  simp only [clear,h,beq_iff_eq,Bool.and_eq_true]
  exact BitVec.or_eq_zero_iff

theorem cleared_31 (flags : Flags) :
    clear flags 0x7fffffff = true ↔ flags = 0 ∨ flags = fullyCanonical := by
  simp only [clear,beq_iff_eq,BitVec.toNat_eq,BitVec.toNat_and]
  change flags.toNat &&& (2^31 - 1) = 0 ↔ flags.toNat = 0 ∨ flags.toNat = 2^31
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have fit := flags.isLt
  omega

theorem direct_iff (r : Rules) (parent existing : Bool) (flags : Flags) :
    directFlags r parent existing flags = true ↔
      clear flags 0x3ff7ffff = true ∧
      (!clear flags innerBatch) = parent ∧
      (parent = true → Active r featureBatchV1_1.id) ∧
      (clear flags sponsorCreated = false → Active r featureSponsor.id ∧ existing = false) := by
  have combine : clear flags 0x3ff7ffff =
      (((clear flags 0x3ff0ffff && clear flags partialPayment) &&
        clear flags limitQuality) && clear flags noDirect) := by
    rw [← clear_union,← clear_union,← clear_union]
    rfl
  rw [directFlags,combine,← enabled_iff,← enabled_iff,(payment_masks r).1]
  cases parent <;> cases existing <;> cases clear flags sponsorCreated <;>
    cases clear flags innerBatch <;> simp [and_assoc,and_left_comm,and_comm]

theorem standalone_existing (r : Rules) (flags : Flags) :
    directFlags r false true flags = true ↔ flags = 0 ∨ flags = fullyCanonical := by
  rw [direct_iff,← cleared_31]
  have combine : clear flags 0x7fffffff =
      ((clear flags 0x3ff7ffff && clear flags innerBatch) && clear flags sponsorCreated) := by
    rw [← clear_union,← clear_union]
    rfl
  rw [combine]
  simp [and_assoc]

theorem single_mask (x n : Nat) : x &&& 2^n = 0 ∨ x &&& 2^n = 2^n := by
  cases bit : x.testBit n with
  | false =>
    left
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : n = i
    · subst i
      simp [Nat.testBit_and,Nat.testBit_two_pow,bit]
    · simp [Nat.testBit_and,Nat.testBit_two_pow,h]
  | true =>
    right
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : n = i
    · subst i
      simp [Nat.testBit_and,Nat.testBit_two_pow,bit]
    · simp [Nat.testBit_and,Nat.testBit_two_pow,h]

theorem single_flag (flags mask : Flags) (single : ∃ n : Nat, mask.toNat = 2^n) :
    (flags &&& mask) = mask ↔ clear flags mask = false := by
  obtain ⟨n,h⟩ := single
  simp only [clear,beq_eq_false_iff_ne,Ne,BitVec.toNat_eq,BitVec.toNat_and,h]
  have pos := Nat.two_pow_pos n
  rcases single_mask flags.toNat n with eq|eq <;> rw [eq] <;> change (_ ↔ ¬_ = 0) <;> omega

theorem named_flags (mask : Flags)
    (mem : mask ∈ [innerBatch,noDirect,partialPayment,limitQuality,sponsorCreated]) :
    ∃ n : Nat, mask.toNat = 2^n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact ⟨30,rfl⟩
  · exact ⟨16,rfl⟩
  · exact ⟨17,rfl⟩
  · exact ⟨18,rfl⟩
  · exact ⟨19,rfl⟩

/-- The caller interprets sfFlags.value as its decoded unsigned 32-bit value. -/
def flagsOf (xs : List Template.Field) : Flags :=
  match (Template.rows xs 131074).head? with
  | some f => BitVec.ofNat 32 f.value
  | none => 0

def direct (r : Rules) (parent existing : Bool) (xs : List Template.Field) : Bool :=
  decide (dispatch r 0 (paymentFields r xs) = .proceed) &&
    directFlags r parent existing (flagsOf xs)

theorem direct_existing (r : Rules) (xs : List Template.Field) :
    direct r false true xs = true ↔
      ((1245189 ∈ xs.map Template.Field.code → Active r featureCredentials.id) ∧
       (327714 ∈ xs.map Template.Field.code → Active r featurePermissionedDEX.id)) ∧
      (flagsOf xs = 0 ∨ flagsOf xs = fullyCanonical) := by
  rw [direct,Bool.and_eq_true,decide_eq_true_eq,payment_fields_iff,standalone_existing]

theorem flags_absent {xs : List Template.Field}
    (absent : 131074 ∉ xs.map Template.Field.code) : flagsOf xs = 0 := by
  have miss : Template.rows xs 131074 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf eq
    exact absent (List.mem_map.mpr ⟨f,hf,eq_of_beq eq⟩)
  rw [flagsOf,miss]
  rfl

theorem minimal (r : Rules) {xs : List Template.Field}
    (shape : xs.map Template.Field.code =
      [65538,131076,393217,393224,458755,458756,524289,524291]) :
    direct r false true xs = true := by
  have missing : 131074 ∉ xs.map Template.Field.code := by rw [shape]; decide
  rw [direct_existing,flags_absent missing,shape]
  simp

theorem dispatch_unknown : dispatch r k extra = .unknown ↔ k ∉ Catalog.transactions := by
  rw [← unknown_iff (r := r)]
  cases h : typeGate r k with
  | none => simp [dispatch,h]
  | some pass => cases pass <;> cases c : change k <;> cases extra <;> simp [dispatch,h,c]

#print axioms loaded
#print axioms gate_iff
#print axioms gate_known
#print axioms table_agrees
#print axioms dispatch_proceed
#print axioms dispatch_system
#print axioms activation_witness
#print axioms history_gate
#print axioms payment_fields_iff
#print axioms single_flag
#print axioms direct_iff
#print axioms standalone_existing
#print axioms minimal

end XRPL.Activation
