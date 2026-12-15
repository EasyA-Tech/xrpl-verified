import Shapes
import Signing
import SigningMask

/-! Decoded field selection for full and signing-only serialization.
    See SignedFields.md for the scope of the release correspondence. -/
namespace XRPL.SignedFields
open Template

/-- true is WithAllFields. false is OmitSigningFields. -/
def shouldInclude (allFields : Bool) (code : Nat) : Bool :=
  decide (code % 65536 < 256) && (allFields || !SigningMask.excluded.contains code)

def eligible (allFields : Bool) (xs : List Field) : List Field :=
  xs.filter (fun x => shouldInclude allFields x.code)

def leCode (a b : Field) : Bool := decide (a.code ≤ b.code)

def select (allFields : Bool) (xs : List Field) : List Field :=
  (eligible allFields xs).mergeSort leCode

def getSortedFields (allFields : Bool) (out : List Slot) : List Field :=
  select allFields (out.filterMap Slot.field)

def Strict (xs : List Field) := xs.Pairwise (fun a b => a.code < b.code)

def Unique (xs : List Field) := (xs.map Field.code).Nodup

theorem included (allFields : Bool) (code : Nat) :
    shouldInclude allFields code = true ↔
    code%65536 < 256 ∧ (allFields = true ∨ code ∉ SigningMask.excluded) := by
  simp [shouldInclude]

theorem field_index (allFields : Bool) (t i : Nat) (hi : i < 65536) :
    shouldInclude allFields (t <<< 16 ||| i) = true ↔
    i < 256 ∧ (allFields = true ∨ 65536*t+i ∉ SigningMask.excluded) := by
  rw [Template.packed_code t i hi,included]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hi]

theorem boundary (t : Nat) :
    shouldInclude true (65536*t+256) = false ∧ discardable (65536*t+256) = false ∧
    shouldInclude true (65536*t+257) = false ∧ discardable (65536*t+257) = true := by
  simp [shouldInclude,discardable,Nat.add_mod]

theorem select_perm (b : Bool) (xs : List Field) : (select b xs).Perm (eligible b xs) :=
  List.mergeSort_perm _ _

theorem select_sorted (b : Bool) (xs : List Field) :
    (select b xs).Pairwise (fun a c => a.code ≤ c.code) := by
  have trans (x y z : Field) (h : leCode x y = true) (k : leCode y z = true) :
      leCode x z = true := by simp [leCode] at *; omega
  have total (x y : Field) : (leCode x y || leCode y x) = true := by
    simp [leCode]
    omega
  exact List.Pairwise.imp (fun {_ _} => of_decide_eq_true)
    (List.sorted_mergeSort trans total (eligible b xs))

variable {b : Bool} {xs ys : List Field} {out : List Slot}
  {tx : Bool} {kind : Nat} {x : Field}

theorem mem_select : x ∈ select b xs ↔
    x ∈ xs ∧ x.code%65536 < 256 ∧ (b = true ∨ x.code ∉ SigningMask.excluded) := by
  rw [(select_perm b xs).mem_iff]
  simp only [eligible,List.mem_filter,included]

theorem ordered {a : List Field} (weak : a.Pairwise (fun x y => x.code ≤ y.code))
    (nd : Unique a) : Strict a := by
  have ne : a.Pairwise (fun x y => x.code ≠ y.code) := List.pairwise_map.mp nd
  exact weak.imp₂ (fun _ _ le hne => Nat.lt_of_le_of_ne le hne) ne

theorem unique_of_strict (strict : Strict xs) : Unique xs :=
  List.pairwise_map.mpr (strict.imp (fun lt => Nat.ne_of_lt lt))

theorem unique_perm (p : xs.Perm ys) : Unique xs ↔ Unique ys :=
  (p.map Field.code).nodup_iff

theorem select_strict (bound : Unique (eligible b xs)) : Strict (select b xs) :=
  ordered (select_sorted b xs) ((unique_perm (select_perm b xs)).mpr bound)

theorem strict_equality (left : Strict xs) (right : Strict ys) (p : xs.Perm ys) :
    xs = ys :=
  List.Perm.eq_of_sorted (fun _ _ _ _ lt gt => False.elim (Nat.lt_asymm lt gt)) left right p

theorem select_congr (bound : Unique (eligible b xs))
    (p : (eligible b xs).Perm (eligible b ys)) : select b xs = select b ys :=
  strict_equality (select_strict bound) (select_strict ((unique_perm p).mp bound))
    (((select_perm b xs).trans p).trans (select_perm b ys).symm)

theorem permutation (bound : Unique (eligible b xs)) (p : xs.Perm ys) :
    select b xs = select b ys := select_congr bound (p.filter _)

theorem eligible_unique
    (bound : ∀ k, discardable k = false → (rows xs k).length ≤ 1) (b : Bool) :
    Unique (eligible b xs) := by
  induction xs with
  | nil => simp [Unique,eligible]
  | cons x xs ih =>
    have smaller (k : Nat) (h : discardable k = false) : (rows xs k).length ≤ 1 := by
      have q := bound k h
      rw [rows_cons] at q
      split at q
      · rw [List.length_cons] at q
        omega
      exact q
    specialize ih smaller
    simp only [eligible,List.filter_cons]
    split
    · next keep =>
        have binary := ((included ..).mp keep).1
        have low : discardable x.code = false := by simp [discardable]; omega
        have count := bound x.code low
        rw [rows_cons,if_pos rfl,List.length_cons] at count
        have none : rows xs x.code = [] := List.length_eq_zero_iff.mp (by omega)
        refine List.nodup_cons.mpr ⟨?_,ih⟩
        intro hit
        obtain ⟨f,hf,eq⟩ := List.mem_map.mp hit
        have bad : f ∈ rows xs x.code :=
          List.mem_filter.mpr ⟨(List.mem_filter.mp hf).1,beq_iff_eq.mpr eq⟩
        simp [none] at bad
    · exact ih

theorem checked_unique (ok : FormatCheck.check tx kind xs = some (.ok out)) (b : Bool) :
    Unique (eligible b xs) := by
  obtain ⟨_,_,_,_,_,bound⟩ := FormatCheck.required_once ok
  exact eligible_unique bound b

theorem encodable (ok : FormatCheck.check tx kind xs = some (.ok out))
    (present : x ∈ xs) (kept : discardable x.code = false) :
    Catalog.encodable x.code = true := by
  obtain ⟨f,mem,rfl,_⟩ := FormatCheck.accepts_iff.mp ok
  have key := ((FormatCheck.exact_rules mem).mp ⟨_,ok⟩).2 x present kept
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp key
  rw [← eq]
  exact ((Registry.checked (FormatCheck.includes mem)).2.1 s hs).1

theorem checked_selection (ok : FormatCheck.check tx kind xs = some (.ok out)) (b : Bool) :
    getSortedFields b out = select b xs := by
  obtain ⟨f,mem,_,acc⟩ := FormatCheck.accepts_iff.mp ok
  have nd := (Registry.checked (FormatCheck.includes mem)).1
  obtain ⟨rest,_,drop,perm⟩ := Template.preservation nd ((Template.ok_iff nd).mpr acc)
  have absent : eligible b rest = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy keep
    have low := ((included ..).mp keep).1
    have high := drop y hy
    simp [discardable] at high
    omega
  have p : (eligible b xs).Perm (eligible b (out.filterMap Slot.field)) := by
    have all : (eligible b xs).Perm (eligible b (out.filterMap Slot.field ++ rest)) :=
      perm.symm.filter _
    unfold eligible at all absent
    simpa only [List.filter_append,absent,List.append_nil] using all
  exact (select_congr (checked_unique ok b) p).symm

theorem checked_fields (ok : FormatCheck.check tx kind xs = some (.ok out)) (b : Bool) :
    Strict (getSortedFields b out) ∧ Unique (getSortedFields b out) ∧
    (getSortedFields b out).Perm (eligible b xs) ∧
    (∀ y, y ∈ getSortedFields b out ↔
      y ∈ xs ∧ y.code%65536 < 256 ∧ (b = true ∨ y.code ∉ SigningMask.excluded)) := by
  rw [checked_selection ok]
  have order := select_strict (checked_unique ok b)
  exact ⟨order,unique_of_strict order,select_perm b xs,fun _ => mem_select⟩

theorem checked_rule (ok : FormatCheck.check tx kind xs = some (.ok out)) (b : Bool) :
    x ∈ getSortedFields b out ↔
      x ∈ xs ∧ discardable x.code = false ∧ (b = true ∨ x.code ∉ SigningMask.excluded) := by
  rw [checked_selection ok,mem_select]
  constructor
  · rintro ⟨mem,low,keep⟩
    exact ⟨mem,by simp [discardable]; omega,keep⟩
  rintro ⟨mem,nd,keep⟩
  have good := encodable ok mem nd
  simp only [Catalog.encodable,decide_eq_true_eq] at good
  exact ⟨mem,good.2.2.2,keep⟩

theorem checked_permutation (ok : FormatCheck.check tx kind xs = some (.ok out))
    (p : xs.Perm ys) (b : Bool) :
    FormatCheck.check tx kind ys = some (.ok out) ∧
    getSortedFields b out = select b ys ∧ select b xs = select b ys := by
  have accepted := FormatCheck.permute ok p
  exact ⟨accepted,checked_selection accepted b,permutation (checked_unique ok b) p⟩

def signed (x : Field) : Bool := !SigningMask.excluded.contains x.code

theorem omit_signatures (xs : List Field) : eligible false xs = (eligible true xs).filter signed := by
  simp [eligible,List.filter_filter,shouldInclude,signed,Bool.and_comm]

theorem signing_projection (ok : FormatCheck.check tx kind xs = some (.ok out)) :
    getSortedFields false out = (getSortedFields true out).filter signed := by
  obtain ⟨ord,_,p,_⟩ := checked_fields ok false
  obtain ⟨strong,_,q,_⟩ := checked_fields ok true
  rw [omit_signatures] at p
  exact strict_equality ord (List.Pairwise.sublist List.filter_sublist strong)
    (p.trans (q.filter signed).symm)

theorem signing_exact {vs : List Slot}
    (left : FormatCheck.check tx kind xs = some (.ok out))
    (right : FormatCheck.check tx kind ys = some (.ok vs)) :
    getSortedFields false out = getSortedFields false vs ↔
      (eligible false xs).Perm (eligible false ys) := by
  rw [checked_selection left,checked_selection right]
  constructor
  · intro eq
    exact (select_perm false xs).symm.trans (eq ▸ select_perm false ys)
  exact select_congr (checked_unique left false)

theorem ignored {extra : List Field}
    (hidden : ∀ f ∈ extra, f.code ∈ SigningMask.excluded) :
    select false (xs ++ extra ++ ys) = select false (xs ++ ys) := by
  have empty : eligible false extra = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf keep
    exact (((included ..).mp keep).2.resolve_left (by decide)) (hidden f hf)
  unfold eligible at empty
  simp only [select,eligible,List.filter_append,empty,List.append_nil]

/-- Format-specific unsigned fields before the common unsigned fields. -/
def omissions (kind : Nat) : List Spec :=
  (match kind with
    | 15 => [⟨458758,.optional⟩]
    | 45 | 46 => [⟨458758,.required⟩]
    | 71 => [⟨983071,.optional⟩]
    | 80 => [⟨917541,.optional⟩]
    | _ => []) ++ [⟨458756,.optional⟩,⟨983043,.optional⟩,⟨917542,.optional⟩]

def unsignedSpecs (f : Registry.Format) : List Spec :=
  f.fields.filter (fun s => SigningMask.excluded.contains s.code)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem mask_profile :
    Registry.transactions.all (fun f =>
      decide (unsignedSpecs f = omissions f.kind) &&
      f.fields.any (fun s => decide (s = (⟨458755,.required⟩ : Spec)))) = true ∧
    Registry.ledger_entries.all (fun f => (unsignedSpecs f).isEmpty) = true := by decide

theorem ledger_unmasked (ok : FormatCheck.check false kind xs = some (.ok out)) :
    getSortedFields false out = getSortedFields true out := by
  obtain ⟨f,mem,eq,_⟩ := FormatCheck.accepts_iff.mp ok
  have clear := List.all_eq_true.mp mask_profile.2 f mem
  have none : unsignedSpecs f = [] := List.isEmpty_iff.mp clear
  rw [signing_projection ok]
  apply List.filter_eq_self.mpr
  intro y hy
  obtain ⟨inside,kept,_⟩ := (checked_rule ok true).mp hy
  have pass : FormatCheck.check false f.kind xs = some (.ok out) := by rw [eq]; exact ok
  have key := ((FormatCheck.exact_rules mem).mp ⟨_,pass⟩).2 y inside kept
  obtain ⟨s,hs,hk⟩ := List.mem_map.mp key
  have notSigned := List.filter_eq_nil_iff.mp none s hs
  simpa [signed,← hk] using notSigned

theorem transaction_profile {f : Registry.Format} (mem : f ∈ FormatCheck.table true) :
    unsignedSpecs f = omissions f.kind ∧ (⟨458755,.required⟩ : Spec) ∈ f.fields := by
  have ok := List.all_eq_true.mp mask_profile.1 f mem
  simpa using ok

theorem signing_key (ok : FormatCheck.check true kind xs = some (.ok out)) :
    ∃ y ∈ getSortedFields false out, y.code = 458755 := by
  obtain ⟨f,mem,_,required,_⟩ := FormatCheck.required_once ok
  have len := required _ (transaction_profile mem).2 rfl
  obtain ⟨y,eq⟩ := List.length_eq_one_iff.mp len
  have hy : y ∈ rows xs 458755 := by rw [eq]; exact List.mem_cons_self
  obtain ⟨inside,code⟩ := List.mem_filter.mp hy
  have key := beq_iff_eq.mp code
  refine ⟨y,(checked_rule ok false).mpr ⟨inside,?_⟩,key⟩
  rw [key]
  decide

theorem transaction_omitted (ok : FormatCheck.check true kind xs = some (.ok out))
    (present : x ∈ getSortedFields true out) :
    x ∉ getSortedFields false out ↔ x.code ∈ (omissions kind).map Spec.code := by
  obtain ⟨f,mem,eq,_⟩ := FormatCheck.accepts_iff.mp ok
  obtain ⟨inside,kept,_⟩ := (checked_rule ok true).mp present
  have pass : FormatCheck.check true f.kind xs = some (.ok out) := by rw [eq]; exact ok
  have key := ((FormatCheck.exact_rules mem).mp ⟨_,pass⟩).2 x inside kept
  rw [checked_rule ok false,← eq,← (transaction_profile mem).1]
  simp only [inside,kept,Bool.false_eq_true,false_or,true_and,Classical.not_not]
  constructor
  · intro hidden
    obtain ⟨s,hs,code⟩ := List.mem_map.mp key
    exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp [code,hidden]⟩,code⟩
  intro hit
  obtain ⟨s,hs,code⟩ := List.mem_map.mp hit
  simpa [code] using (List.mem_filter.mp hs).2

open Shapes
open PaymentPacket (Packet)

/-- The decoded payload bytes remain with the original packet. Resolve their
    identity by code in that packet, where the codes are known to be unique. -/
def payload (pieces : List Piece) (x : Field) : List Nat :=
  ((pieces.find? (fun p => 65536*p.ty+p.index == x.code)).map Piece.data).getD []

def emit (pieces : List Piece) (fields : List Field) : List Nat :=
  (fields.map (fun x => Codec.field (x.code/65536) (x.code%65536) ++ payload pieces x)).flatten

def packetFields (p : Packet) (d : Piece → Bool) (v : Piece → Nat) : List Field :=
  (payment p).map (project d v)

theorem payload_preserved (p : Packet) (d : Piece → Bool) (v : Piece → Nat)
    {x : Piece} (mem : x ∈ payment p) : payload (payment p) (project d v x) = x.data := by
  simp only [payment,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem preserve_order (order : Strict xs) (b : Bool) : select b xs = eligible b xs := by
  have filtered : Strict (eligible b xs) := List.Pairwise.sublist List.filter_sublist order
  exact strict_equality (select_strict (unique_of_strict filtered)) filtered (select_perm b xs)

theorem payment_order (p : Packet) (d : Piece → Bool) (v : Piece → Nat) :
    Strict (packetFields p d v) := by
  suffices ((packetFields p d v).map Field.code).Pairwise (fun a b => a < b) from List.pairwise_map.mp this
  change List.Pairwise (fun a b : Nat => a < b)
    [65538,131076,393217,393224,458755,458756,524289,524291]
  decide

theorem payment_codes (p : Packet) (d : Piece → Bool) (v : Piece → Nat) :
    (select true (packetFields p d v)).map Field.code =
      [65538,131076,393217,393224,458755,458756,524289,524291] ∧
    (select false (packetFields p d v)).map Field.code =
      [65538,131076,393217,393224,458755,524289,524291] := by
  rw [preserve_order (payment_order p d v),preserve_order (payment_order p d v)]
  constructor <;> simp [packetFields,eligible,payment,project,shouldInclude,SigningMask.excluded]

theorem payment_packet (p : Packet) (d : Piece → Bool) (v : Piece → Nat) :
    emit (payment p) (select true (packetFields p d v)) = PaymentPacket.encode p ∧
    [0x53,0x54,0x58,0] ++ emit (payment p) (select false (packetFields p d v)) =
      PaymentPacket.signingBytes p := by
  rw [preserve_order (payment_order p d v),preserve_order (payment_order p d v)]
  constructor <;> simp [packetFields,eligible,payment,project,shouldInclude,
    SigningMask.excluded,emit,payload,List.append_assoc,PaymentPacket.encode,
    PaymentPacket.signingBytes,PaymentPacket.body,PaymentPacket.blob,
    NativeWire.amountField,NativeWire.accountField] <;> rfl

def message (p : Packet) (out : List Slot) (enabled : Bool) : SHAMap.Blob :=
  Signing.message enabled
    ⟨.transaction,TxMap.bytes (emit (payment p) (getSortedFields false out)),none⟩

theorem signing_agreement (p : Packet) (d : Piece → Bool) (v : Piece → Nat)
    (ok : FormatCheck.check true 0 (packetFields p d v) = some (.ok out)) (enabled : Bool) :
    message p out enabled = TxMap.bytes (PaymentPacket.signingBytes p) := by
  have bytes := (payment_packet p d v).2
  unfold message
  rw [checked_selection ok,← bytes]
  cases enabled <;> simp only [Signing.message,Signing.asRole,Signing.suffix,List.append_nil]
    <;> rfl

theorem payment_agreement (p : Packet) (d : Piece → Bool) (v : Piece → Nat) :
    ∃ slots, FormatCheck.check true 0 (packetFields p d v) = some (.ok slots) ∧
      (∀ ys, (packetFields p d v).Perm ys → FormatCheck.check true 0 ys = some (.ok slots)) ∧
      emit (payment p) (getSortedFields true slots) = PaymentPacket.encode p ∧
      [0x53,0x54,0x58,0] ++ emit (payment p) (getSortedFields false slots) =
        PaymentPacket.signingBytes p ∧
      ∀ enabled, message p slots enabled = TxMap.bytes (PaymentPacket.signingBytes p) := by
  obtain ⟨f,mem,eq,acc⟩ := (Shapes.accepted_iff ..).mp (Shapes.payment_shape p d v).2
  have ok : FormatCheck.check true 0 (packetFields p d v) =
      some (.ok (layout f.fields (packetFields p d v))) :=
    FormatCheck.accepts_iff.mpr ⟨f,mem,eq,acc,rfl⟩
  refine ⟨_,ok,fun _ => FormatCheck.permute ok,?_,?_,signing_agreement p d v ok⟩
  · rw [checked_selection ok]
    exact (payment_packet p d v).1
  rw [checked_selection ok]
  exact (payment_packet p d v).2

theorem payment_binding {p q : Packet} {vs : List Slot}
    (hp : PaymentPacket.Valid p) (hq : PaymentPacket.Valid q)
    {d d' : Piece → Bool} {v v' : Piece → Nat}
    (left : FormatCheck.check true 0 (packetFields p d v) = some (.ok out))
    (right : FormatCheck.check true 0 (packetFields q d' v') = some (.ok vs))
    (e f : Bool) :
    message p out e = message q vs f ↔ PaymentPacket.unsigned p = PaymentPacket.unsigned q := by
  rw [signing_agreement _ _ _ left,signing_agreement _ _ _ right,
    ← PaymentPacket.signing_iff hp hq]
  constructor
  · intro eq
    have same := congrArg (List.map Fin.val) eq
    rwa [TxMap.bytes_exact (PaymentPacket.signing_bytes hp),
      TxMap.bytes_exact (PaymentPacket.signing_bytes hq)] at same
  exact congrArg TxMap.bytes

#print axioms checked_fields
#print axioms checked_permutation
#print axioms signing_exact
#print axioms transaction_omitted
#print axioms ledger_unmasked
#print axioms signing_key
#print axioms payment_agreement
#print axioms payment_binding

end XRPL.SignedFields
