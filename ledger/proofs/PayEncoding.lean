import PayRows
import SignedFields
import ObjectOrder

/-! From the 87-byte AccountRoot subset through the transaction invariant
    field tree and registered ledger template, back to the source bytes. -/
namespace XRPL.PayEncoding
open SHAMap (Blob)
open RootCodec (Row Valid)
open NativeWire (putBE nativeWord unpack)
open Template (Field Slot)
open FixedTable (sfLedgerEntryType sfFlags sfAccount sfSequence)
open FieldPolicy (read)
open PayRows (tree)

def sfPreviousTxnLgrSeq : Nat := 131077
def sfOwnerCount : Nat := 131085
def sfPreviousTxnID : Nat := 327685
def sfBalance : Nat := 393218

def fields (r : Row) : List Field := (tree r).fields.map Nested.top

def codes := [sfLedgerEntryType,sfFlags,sfSequence,sfPreviousTxnLgrSeq,sfOwnerCount,
  sfPreviousTxnID,sfBalance,sfAccount]

def unsigned (xs : List Nat) := xs.foldl (fun n b => n*256+b) 0

theorem uint {x n : Nat} (bound : x < 256^n) : unsigned (putBE n x) = x := by
  induction n generalizing x with
  | zero => simp at bound; simp [unsigned,putBE]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    have prev := ih (x := x/256) (by omega)
    unfold unsigned at prev ⊢
    rw [putBE,List.foldl_append,prev,List.foldl_cons,List.foldl_nil]
    omega

theorem digest_num (bs : Blob) : unsigned (bs.map Fin.val) = Finality.number bs := by
  rw [unsigned,List.foldl_map]
  rfl

theorem put_number (bs : Blob) :
    Finality.number bs < 256^bs.length ∧
    putBE bs.length (Finality.number bs) = bs.map Fin.val := by
  rw [← List.reverse_reverse bs]
  generalize bs.reverse = rev
  induction rev with
  | nil => exact ⟨by decide,rfl⟩
  | cons a l ih =>
    have snoc : Finality.number (l.reverse ++ [a]) = Finality.number l.reverse * 256 + a.val := by
      simp only [Finality.number,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [List.reverse_cons,snoc,List.length_append,List.length_singleton,Nat.pow_succ,putBE]
    rw [show (Finality.number l.reverse * 256 + a.val) / 256 = Finality.number l.reverse by omega,
      show (Finality.number l.reverse * 256 + a.val) % 256 = a.val by omega,ih.2,List.map_append]
    exact ⟨by omega,rfl⟩

theorem digest_bytes (r : Row) :
    putBE 32 (Finality.number (List.ofFn r.previousID)) = (List.ofFn r.previousID).map Fin.val := by
  simpa only [List.length_ofFn] using (put_number (List.ofFn r.previousID)).2

/-- STAccount data starts with its length octet in this fixed subset.
    The value of sfBalance is the native word, including its sign bit. -/
def pieceValue (p : Shapes.Piece) :=
  unsigned (if p.ty == 8 then p.data.drop 1 else p.data)

def pieceDefault (p : Shapes.Piece) :=
  if p.ty == 8 then p.data == [0]
  else if p.ty == 6 then pieceValue p == 2^62
  else pieceValue p == 0

def fromWire (r : Row) := (Shapes.root r).map (Shapes.project pieceDefault pieceValue)

variable {r : Row} {bs : Blob} {slots : List Slot}

theorem balance_word (ok : Valid r) : nativeWord r.balance < 256^8 :=
  NativeWire.word_fits _ (NativeWire.legal_fits (fee := true) ok.balance)

theorem zero_word (ok : Valid r) : (nativeWord r.balance == 2^62) = (r.balance == 0) := by
  have nonneg := ok.balance.1
  apply Bool.eq_iff_iff.mpr
  simp [nativeWord,Int.not_lt.mpr nonneg]
  omega

theorem payloads (ok : Valid r) : fromWire r = fields r := by
  have amountValue := uint (balance_word ok)
  have zero := zero_word ok
  have address : (r.address == 0) = false := by have := ok.address.1; simp; omega
  have full (xs : List Nat) : (Codec.vl 20 ++ xs == [0]) = false := by
    simp [show Codec.vl 20 = [20] from rfl]
  have data (xs : List Nat) : (Codec.vl 20 ++ xs).drop 1 = xs := by
    simp [show Codec.vl 20 = [20] from rfl]
  simp only [fromWire,Shapes.root,List.map_cons,List.map_nil,Shapes.project,pieceDefault,
    pieceValue,show (1 == 8) = false by rfl,show (2 == 8) = false by rfl,
    show (5 == 8) = false by rfl,show (6 == 8) = false by rfl,show (8 == 8) = true by rfl,
    show (1 == 6) = false by rfl,show (2 == 6) = false by rfl,show (5 == 6) = false by rfl,
    show (6 == 6) = true by rfl,Bool.false_eq_true,if_false,if_true,NativeWire.account,full,data,
    uint (n := 2) (x := 97) (by decide),uint (n := 4) ok.flags,uint (n := 4) ok.sequence,
    uint (n := 4) ok.previousLedger,uint (n := 4) ok.owners,digest_num,NativeWire.amount,
    amountValue,zero,uint (n := 20) ok.address.2]
  simp only [fields,tree,PayRows.scalar,List.map_cons,List.map_nil,Nested.top,address]
  rfl

theorem tag_order (r : Row) : (fields r).map Field.code = codes := rfl

theorem ordered (r : Row) : SignedFields.Strict (fields r) := by
  suffices ((fields r).map Field.code).Pairwise (fun a b => a < b) from List.pairwise_map.mp this
  rw [tag_order]
  decide

theorem unique (r : Row) : ((fields r).map Field.code).Nodup :=
  SignedFields.unique_of_strict (ordered r)

theorem format (ok : Valid r) :
    ∃ out, FormatCheck.check false 97 (fields r) = some (.ok out) := by
  have accepted := (Shapes.root_shape r pieceDefault pieceValue).2
  obtain ⟨f,mem,tag,acc⟩ := (Shapes.accepted_iff ..).mp accepted
  rw [← payloads ok]
  exact ⟨_,FormatCheck.accepts_iff.mpr ⟨f,mem,tag,acc,rfl⟩⟩

theorem ordered_check (pass : FormatCheck.check false 97 (fields r) = some (.ok slots))
    (strict : Bool) : ObjectOrder.check false 97 false strict
      ((fields r).map ObjectOrder.Token.field) = .ok (slots,[]) := by
  refine ObjectOrder.check_iff.mpr ⟨fields r,⟨rfl,rfl⟩,?_,FormatCheck.accepts_iff.mp pass⟩
  intro _
  change ((fields r).map Field.code).Pairwise (· < ·)
  rw [tag_order]
  decide

theorem binary (r : Row) : ∀ f ∈ fields r, f.code % 65536 < 256 := by
  have all : ∀ k ∈ codes, k % 65536 < 256 := by decide
  intro f mem
  apply all
  rw [← tag_order r]
  exact List.mem_map_of_mem mem

theorem selected (pass : FormatCheck.check false 97 (fields r) = some (.ok slots))
    (everything : Bool) : SignedFields.getSortedFields everything slots = fields r := by
  have same : SignedFields.getSortedFields everything slots = SignedFields.getSortedFields true slots :=
    by cases everything; exact SignedFields.ledger_unmasked pass; rfl
  rw [same,SignedFields.checked_selection pass,SignedFields.preserve_order (ordered r)]
  apply List.filter_eq_self.mpr
  intro f mem
  exact (SignedFields.included ..).mpr ⟨binary r f mem,.inl rfl⟩

def payload (f : Field) : List Nat :=
  match f.code / 65536 with
  | 1 => putBE 2 f.value
  | 2 => putBE 4 f.value
  | 5 => putBE 32 f.value
  | 6 => putBE 8 f.value
  | 8 => NativeWire.account (some f.value)
  | _ => []

def serialize (fs : List Field) :=
  fs.flatMap (fun f => Codec.field (f.code / 65536) (f.code % 65536) ++ payload f)

theorem field_bytes (r : Row) :
    serialize (fields r) = (RootCodec.encode r).map Fin.val := by
  rw [RootCodec.release_fields]
  simp only [serialize,fields,tree,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    PayRows.scalar,Nested.top,sfLedgerEntryType,sfFlags,sfSequence,sfAccount,payload,
    Nat.reduceDiv,Nat.reduceMod,digest_bytes,List.append_nil,List.append_assoc]
  rfl

theorem reserialize (pass : FormatCheck.check false 97 (fields r) = some (.ok slots))
    (everything : Bool) :
    serialize (SignedFields.getSortedFields everything slots) = (RootCodec.encode r).map Fin.val := by
  rw [selected pass,field_bytes]

def scalarCode (k : Nat) :=
  Catalog.codes.contains k && Catalog.encodable k &&
    !(InnerTable.objects.contains k) && !(InnerTable.arrays.contains k)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
theorem scalar_codes : codes.all scalarCode = true := by decide

theorem inspection (r : Row) : (tree r).fields.all Nested.inspect = true := by
  apply List.all_eq_true.mpr
  intro child mem
  have h : (Nested.top child).code ∈ codes := by
    rw [← tag_order r]
    exact List.mem_map_of_mem (List.mem_map_of_mem mem)
  have code := List.all_eq_true.mp scalar_codes _ h
  have isField : ∃ f, child = .scalar f := by
    simp only [tree,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨f,rfl⟩ := isField
  have v : Nested.validNode (.scalar f) = true := code
  rw [Nested.inspect,Nested.visit,v]
  rfl

theorem nested (pass : FormatCheck.check false 97 (fields r) = some (.ok slots)) :
    Nested.check false 97 (tree r).fields = some slots := by
  rw [Nested.check,inspection]
  unfold fields at pass
  simp [pass]

theorem exact_readings (r : Row) :
    read (tree r) sfLedgerEntryType = some 97 ∧
    read (tree r) sfFlags = some r.flags ∧
    read (tree r) sfSequence = some r.sequence ∧
    read (tree r) sfPreviousTxnLgrSeq = some r.previousLedger ∧
    read (tree r) sfOwnerCount = some r.owners ∧
    read (tree r) sfPreviousTxnID = some (Finality.number (List.ofFn r.previousID)) ∧
    read (tree r) sfBalance = some (nativeWord r.balance) ∧
    read (tree r) sfAccount = some r.address :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem flag_value (ok : Valid r) : (FieldPolicy.flags (tree r)).toNat = r.flags := by
  rw [FieldPolicy.flags,(exact_readings r).2.1]
  simp only [Option.getD_some,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.flags]

theorem balance_value (ok : Valid r) :
    (read (tree r) sfBalance).bind unpack = some r.balance ∧
    Template.rows (fields r) sfBalance =
      [⟨sfBalance,r.balance == 0,nativeWord r.balance⟩] ∧
    ∀ f ∈ fields r, f.code / 65536 = 6 →
      f.code = sfBalance ∧ (tree r).decode f = .xrp r.balance := by
  refine ⟨?_,rfl,?_⟩
  · change unpack (nativeWord r.balance) = some r.balance
    exact (NativeWire.unpack_iff ..).mpr ⟨NativeWire.legal_fits (fee := true) ok.balance,rfl⟩
  intro f mem ty
  simp only [fields,tree,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨rfl,rfl⟩ | simp [Nested.top,PayRows.scalar,sfAccount,sfLedgerEntryType,sfFlags,sfSequence] at ty

theorem unbytes (bs : Blob) : TxMap.bytes (bs.map Fin.val) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,TxMap.bytes] at ih ⊢
    rw [ih]
    exact congrArg (· :: bs) (Fin.ext (Nat.mod_eq_of_lt b.isLt))

theorem digest_word (r : Row) :
    (RootCodec.word 32 (Finality.number (List.ofFn r.previousID))).toList =
      List.ofFn r.previousID := by
  rw [RootCodec.word_bytes,digest_bytes,unbytes]

theorem prior_value (r : Row) :
    RootCodec.readWord 32 ((RootCodec.encode r).drop 24) =
      Finality.number (List.ofFn r.previousID) := by
  have enough := (put_number (List.ofFn r.previousID)).1
  rw [List.length_ofFn] at enough
  have get := RootCodec.read_word 32 _ enough
  rw [digest_word] at get
  simp (disch := simp) only [RootCodec.encode,List.append_assoc,RootCodec.skip,List.length_cons,
    List.length_nil,Vector.length_toList,Nat.reduceSub,Nat.reduceAdd,List.drop_zero]
  exact get _

theorem ledger_tag (r : Row) : RootCodec.readWord 2 ((RootCodec.encode r).drop 1) = 97 := by
  simp only [RootCodec.encode,List.append_assoc,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero]
  rfl

structure Readings (bs : Blob) (r : Row) : Prop where
  tag : read (tree r) sfLedgerEntryType = some (RootCodec.readWord 2 (bs.drop 1))
  flags : read (tree r) sfFlags = some (RootCodec.readWord 4 (bs.drop 4))
  sequence : read (tree r) sfSequence = some (RootCodec.readWord 4 (bs.drop 9))
  priorLedger : read (tree r) sfPreviousTxnLgrSeq = some (RootCodec.readWord 4 (bs.drop 14))
  owners : read (tree r) sfOwnerCount = some (RootCodec.readWord 4 (bs.drop 19))
  priorID : read (tree r) sfPreviousTxnID = some (RootCodec.readWord 32 (bs.drop 24))
  balance : read (tree r) sfBalance = some (RootCodec.readWord 8 (bs.drop 57))
  address : read (tree r) sfAccount = some (RootCodec.readWord 20 (bs.drop 67))
  bits : (FieldPolicy.flags (tree r)).toNat = RootCodec.readWord 4 (bs.drop 4)
  amount : unpack (RootCodec.readWord 8 (bs.drop 57)) = some r.balance
  hash : ∀ j : Fin 32, bs[24+j.val]? = some (r.previousID j)

theorem readings (decoded : RootCodec.decode bs = some r) : Readings bs r := by
  obtain ⟨ok,rfl⟩ := RootCodec.decode_iff.mp decoded
  have matchRow := RootCodec.candidate_encode ok
  have flags := congrArg Row.flags matchRow
  have seq := congrArg Row.sequence matchRow
  have ledger := congrArg Row.previousLedger matchRow
  have own := congrArg Row.owners matchRow
  have addr := congrArg Row.address matchRow
  simp only [RootCodec.candidate] at flags seq ledger own addr
  have tag := ledger_tag r
  have amount : RootCodec.readWord 8 ((RootCodec.encode r).drop 57) = nativeWord r.balance := by
    simp (disch := simp) only [RootCodec.encode,List.append_assoc,RootCodec.skip,List.length_cons,
      List.length_nil,Vector.length_toList,List.length_ofFn,Nat.reduceSub,Nat.reduceAdd,
      List.drop_zero,RootCodec.read_word _ _ (balance_word ok)]
  obtain ⟨kind,f,s,p,o,d,a,k⟩ := exact_readings r
  refine ⟨by rw [tag,kind],f.trans (congrArg some flags.symm),
    s.trans (congrArg some seq.symm),
    p.trans (congrArg some ledger.symm),
    o.trans (congrArg some own.symm),by rw [prior_value,d],
    by rw [amount,a],k.trans (congrArg some addr.symm),
    (flag_value ok).trans flags.symm,?_,?_⟩
  · rw [amount]
    exact (NativeWire.unpack_iff ..).mpr ⟨NativeWire.legal_fits (fee := true) ok.balance,rfl⟩
  intro j
  have byte := congrFun (RootCodec.read_digest r) j
  have bound : 24 + j.val < (RootCodec.encode r).length := by
    rw [RootCodec.length_encode]; omega
  simpa only [List.getElem?_eq_getElem bound,Option.getD_some,Option.some.injEq] using byte

structure Formatted (r : Row) (out : List Slot) : Prop where
  layout : FormatCheck.check false 97 (fields r) = some (.ok out)
  nested : Nested.check false 97 (tree r).fields = some out
  ordered : ∀ strict, ObjectOrder.check false 97 false strict
    ((fields r).map ObjectOrder.Token.field) = .ok (out,[])
  retained : (out.filterMap Slot.field).Perm (fields r)
  sorted : ∀ all, SignedFields.getSortedFields all out = fields r

theorem formatted (ok : Valid r) : ∃ out, Formatted r out := by
  obtain ⟨out,pass⟩ := format ok
  exact ⟨out,pass,nested pass,ordered_check pass,
    FormatCheck.retained pass (binary r),selected pass⟩

theorem reconstruct (h : Formatted r slots) (all : Bool) :
    TxMap.bytes (serialize (SignedFields.getSortedFields all slots)) = RootCodec.encode r := by
  rw [reserialize h.layout,unbytes]

structure Aligned (bs : Blob) (r : Row) : Prop where
  valid : Valid r
  length : bs.length = 87
  stream : Shapes.pack (Shapes.root r) = bs.map Fin.val
  payloads : fromWire r = fields r
  readings : Readings bs r
  amount : (read (tree r) sfBalance).bind unpack = some r.balance
  amounts : AmountWalk.Valid (tree r)
  layout : ∃ out, Formatted r out ∧
    ∀ all, TxMap.bytes (serialize (SignedFields.getSortedFields all out)) = bs

theorem aligned (decoded : RootCodec.decode bs = some r) : Aligned bs r := by
  have all := readings decoded
  obtain ⟨ok,rfl⟩ := RootCodec.decode_iff.mp decoded
  obtain ⟨out,h⟩ := formatted ok
  exact ⟨ok,RootCodec.length_encode r,(Shapes.root_shape r pieceDefault pieceValue).1,
    payloads ok,all,(balance_value ok).1,PayRows.valid ok,out,h,reconstruct h⟩

theorem aligned_iff : Aligned bs r ↔ RootCodec.decode bs = some r := by
  refine ⟨?_,aligned⟩
  intro ok
  obtain ⟨out,layout,source⟩ := ok.layout
  exact RootCodec.decode_iff.mpr
    ⟨ok.valid,(source true).symm.trans (reconstruct layout true)⟩

theorem binding {a b : Row} (left : Valid a) (right : Valid b) :
    fields a = fields b ↔ a = b := by
  refine ⟨?_,fun eq => eq ▸ rfl⟩
  intro same
  apply RootCodec.injective left right
  have bytes := congrArg (fun fs => TxMap.bytes (serialize fs)) same
  simpa only [field_bytes,unbytes] using bytes

theorem distinct_slots {a b : Row} (left : Valid a) (right : Valid b)
    (one : Formatted a slots) (two : Formatted b slots) : a = b :=
  (binding left right).mp ((one.sorted true).symm.trans (two.sorted true))

theorem alignment_keeps_bytes {cs : Blob} {u : Row}
    (a : Aligned bs r) (b : Aligned cs u) :
    fields r = fields u ↔ bs = cs := by
  have left := aligned_iff.mp a
  have right := aligned_iff.mp b
  rw [binding a.valid b.valid]
  constructor
  · intro same
    rw [(RootCodec.decode_iff.mp left).2,(RootCodec.decode_iff.mp right).2,same]
  intro same
  rw [same,right] at left
  exact (Option.some.inj left).symm

variable {z : PayRows.Roots} {k : SHAMap.Key} {x : InvariantView.Context}
  {t : InvariantView.Attempt}

theorem guard_fields (ok : Aligned bs (z.new k)) :
    (PayRows.line z k).account.flags.toNat = RootCodec.readWord 4 (bs.drop 4) ∧
    (PayRows.account z k).flags = RootCodec.readWord 4 (bs.drop 4) ∧
    (PayRows.account z k).sequence = RootCodec.readWord 4 (bs.drop 9) ∧
    (PayRows.lookup (z.new k)).owners = RootCodec.readWord 4 (bs.drop 19) ∧
    (PayRows.line z k).account.id.toNat = RootCodec.readWord 20 (bs.drop 67) := by
  obtain ⟨_,a,b,_,c,_,_,d⟩ := exact_readings (z.new k)
  have id := Option.some.inj (d.symm.trans ok.readings.address)
  exact ⟨ok.readings.bits,Option.some.inj (a.symm.trans ok.readings.flags),
    Option.some.inj (b.symm.trans ok.readings.sequence),
    Option.some.inj (c.symm.trans ok.readings.owners),
    (show (BitVec.ofNat 160 (z.new k).address).toNat = (z.new k).address from
      by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.valid.address.2]).trans id⟩

theorem after_image (h : PayRows.Ordinary x t z) {change : Accounting.Change}
    (member : (k,change) ∈ PayRows.events x t) :
    let bytes := RootCodec.encode (z.new k)
    Aligned bytes (z.new k) ∧
    unpack (RootCodec.readWord 8 (bytes.drop 57)) = some (Accounting.held change.after) ∧
    (t.lookups k).owners = RootCodec.readWord 4 (bytes.drop 19) ∧
    (PayRows.line z k).account.flags.toNat = RootCodec.readWord 4 (bytes.drop 4) := by
  have v : Valid (z.new k) := h.bounded _ member
  have ok := aligned (RootCodec.decode_encode v)
  have eq : change = PayRows.change (z.old k) (z.new k) := h.edits _ member
  dsimp only
  rw [eq,h.facts]
  exact ⟨ok,ok.readings.amount,(guard_fields ok).2.2.2.1,(guard_fields ok).1⟩

theorem journal_pair (h : PayRows.Ordinary x t z) {change : Accounting.Change} {prior post : Blob}
    (member : (k,change) ∈ PayRows.events x t)
    (old : RootCodec.decode prior = some (z.old k)) (new : RootCodec.decode post = some (z.new k)) :
    Aligned prior (z.old k) ∧ Aligned post (z.new k) ∧
    unpack (RootCodec.readWord 8 (prior.drop 57)) = change.before.map Accounting.held ∧
    unpack (RootCodec.readWord 8 (post.drop 57)) = some (Accounting.held change.after) ∧
    (PayRows.account z k).oldSequence = RootCodec.readWord 4 (prior.drop 9) ∧
    (PayRows.account z k).sequence = RootCodec.readWord 4 (post.drop 9) := by
  have eq : change = PayRows.change (z.old k) (z.new k) := h.edits _ member
  rw [eq]
  have a := aligned old
  have b := aligned new
  exact ⟨a,b,a.readings.amount,b.readings.amount,
    Option.some.inj ((exact_readings (z.old k)).2.2.1.symm.trans a.readings.sequence),
    (guard_fields b).2.2.1⟩

end XRPL.PayEncoding
