import ProposalHelpers
import SignedFields
import Wire

/-! Build the neutralized signing stream. The additional fields use their
    complete encoded values. For arrays and objects these include the
    element stream and final marker. -/
namespace XRPL.ProposalPayload

open ProposalHelpers
abbrev Part := Nat × List Nat
abbrev Slot := Nat × Option Nat

/-- Numeric fields in code order. The neutralized SigningPubKey is the
    one-byte length of an empty variable-length field. -/
def slots (x : Tx) : List Slot :=
  [(65538,x.kind),(131074,x.flags),(131076,some x.sequence),(131099,x.lastLedger),
   (131113,x.ticket),(458755,some 0),(524289,some x.account),(524300,x.delegate)]

def codes := [65538,131074,131076,131099,131113,458755,524289,524300]

def width (k : Nat) :=
  if k = 65538 then 2 else if k = 458755 then 1 else
  if k = 524289 ∨ k = 524300 then 20 else 4

def tag (k : Nat) : List Nat := if k = 524289 ∨ k = 524300 then [20] else []

def numeric (k n : Nat) : List Nat := tag k ++ NativeWire.putBE (width k) n

def part (s : Slot) : Option Part := s.2.map (fun n => (s.1,numeric s.1 n))
def fields (x : Tx) := (slots x).filterMap part

def omitted (x : Tx) : List Part :=
  [(458756,x.txnSignature),(458758,x.signature),(458770,x.masterSignature),
   (917541,x.counterpartySignature),(917542,x.sponsorSignature),(983043,x.signers),
   (983071,x.batchSigners)].filterMap fun p => p.2.map (fun b => (p.1,b))

def raw (x : Tx) := fields x ++ x.payload ++ omitted x

def included (a : Part) := SignedFields.shouldInclude false a.1

def le (a b : Part) := decide (a.1 ≤ b.1)
def select (ps : List Part) := (ps.filter included).mergeSort le
def selected (x : Tx) := select (raw x)
def Strict (ps : List Part) := ps.Pairwise (fun a b => a.1 < b.1)

def emit : List Part → List Nat
  | [] => []
  | a::as => Wire.header a.1 ++ (a.2 ++ emit as)

def bytes (x : Tx) := emit (selected x)

def Fits (ss : List Slot) :=
  ∀ k n, (k,some n) ∈ ss → n < 256 ^ width k

def Valid (decodeInner : List Part → List (Option Nat)) (x : Tx) :=
  Fits (slots x) ∧ Strict x.payload ∧
  (∀ a ∈ x.payload, a.1 ∉ codes ∧ included a = true ∧ Catalog.encodable a.1 = true) ∧
  decodeInner x.payload = x.inner

variable {x y : Tx} {ss tt : List Slot} {a : Part} {k m n : Nat}
  {decodeInner : List Part → List (Option Nat)}

theorem slots_codes (x : Tx) : (slots x).map Prod.fst = codes := rfl

theorem field_code (h : a ∈ ss.filterMap part) : a.1 ∈ ss.map Prod.fst := by
  obtain ⟨⟨k,v⟩,mem,eq⟩ := List.mem_filterMap.mp h
  cases v with
  | none => contradiction
  | some n =>
    have same : a = (k,numeric k n) := (Option.some.inj eq).symm
    subst a
    exact List.mem_map_of_mem mem

theorem field_numeric (h : a ∈ ss.filterMap part) : ∃ n, a.2 = numeric a.1 n := by
  obtain ⟨⟨k,v⟩,_,eq⟩ := List.mem_filterMap.mp h
  cases v with
  | none => contradiction
  | some n =>
    have same : a = (k,numeric k n) := (Option.some.inj eq).symm
    exact ⟨n,by rw [same]⟩

theorem numeric_eq (hm : m < 256 ^ width k) (hn : n < 256 ^ width k)
    (h : numeric k m = numeric k n) : m = n := by
  have eq := List.append_cancel_left h
  have l := NativeWire.getBE_roundtrip _ _ hm []
  have r := NativeWire.getBE_roundtrip _ _ hn []
  rw [eq,r] at l
  exact (Prod.mk.inj (Option.some.inj l)).1.symm

theorem slot_tail (ok : Fits ((k,a')::ss)) : Fits ss :=
  fun j v mem => ok j v (List.mem_cons_of_mem _ mem)

theorem recover (hs : Fits ss) (ht : Fits tt) (same : ss.map Prod.fst = tt.map Prod.fst)
    (nd : (ss.map Prod.fst).Nodup) (eq : ss.filterMap part = tt.filterMap part) : ss = tt := by
  induction ss generalizing tt with
  | nil => cases tt <;> simp_all
  | cons s ss ih =>
    obtain ⟨k,v⟩ := s
    cases tt with
    | nil => contradiction
    | cons t tt =>
      obtain ⟨j,w⟩ := t
      obtain ⟨rfl,tail⟩ := List.cons.inj same
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      have later := ih (slot_tail hs) (slot_tail ht) tail rest
      cases v <;> cases w
      · exact congrArg (List.cons _) (later eq)
      · rename_i b
        have key : (k,numeric k b) ∈ ss.filterMap part := by
          change ss.filterMap part = _ :: _ at eq
          rw [eq]; exact .head _
        exact (fresh (field_code key)).elim
      · rename_i b
        have key : (k,numeric k b) ∈ tt.filterMap part := by
          change _ :: _ = tt.filterMap part at eq
          rw [←eq]; exact .head _
        exact (fresh (tail.symm ▸ field_code key)).elim
      · rename_i b c
        change (k,numeric k b) :: ss.filterMap part = (k,numeric k c) :: tt.filterMap part at eq
        obtain ⟨first,last⟩ := List.cons.inj eq
        have bc := numeric_eq (hs k b (.head _)) (ht k c (.head _)) (Prod.mk.inj first).2
        rw [bc,later last]


theorem core_strict (x : Tx) : Strict (fields x) := by
  have ordered : (slots x).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_map.mp (show ((slots x).map Prod.fst).Pairwise (· < ·) by rw [slots_codes]; decide)
  apply List.Pairwise.filterMap part _ ordered
  intro a b lt u hu v hv
  have same {s : Slot} {p : Part} (h : p ∈ part s) : p.1 = s.1 := by
    cases s with
    | mk k val =>
      cases val with
      | none => contradiction
      | some m =>
        have e : (k,numeric k m) = p := Option.some.inj h
        rw [←e]
  rw [same hu,same hv]
  exact lt

theorem core_code (mem : a ∈ fields x) : a.1 ∈ codes := field_code mem

theorem core_tags (mem : a ∈ fields x) :
    included a = true ∧ Catalog.encodable a.1 = true := by
  have accepted : ∀ c ∈ codes,
      SignedFields.shouldInclude false c = true ∧ Catalog.encodable c = true := by
    simp [codes]
    decide
  exact accepted _ (core_code mem)

theorem hidden (x : Tx) : (omitted x).filter included = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a h
  obtain ⟨⟨k,v⟩,mem,eq⟩ := List.mem_filterMap.mp h
  cases v with
  | none => contradiction
  | some bs =>
    have same : (k,bs) = a := Option.some.inj eq
    have sub : k ∈ SigningMask.excluded := List.mem_map_of_mem (f := Prod.fst) mem
    rw [←same,included,SignedFields.included]
    simp [sub]

theorem visible (ok : Valid decodeInner x) :
    (raw x).filter included = fields x ++ x.payload := by
  have first : (fields x).filter included = fields x :=
    List.filter_eq_self.mpr (fun _ h => (core_tags h).1)
  have second : x.payload.filter included = x.payload :=
    List.filter_eq_self.mpr (fun a h => (ok.2.2.1 a h).2.1)
  simp [raw,List.filter_append,first,second,hidden]

theorem parts (ok : Valid decodeInner x) :
    (selected x).Perm (fields x ++ x.payload) := by
  rw [←visible ok]; exact List.mergeSort_perm _ _

theorem core_order (ok : Valid decodeInner x) :
    ((selected x).filter fun a => codes.contains a.1).Perm (fields x) := by
  have first : (fields x).filter (fun a => codes.contains a.1) = fields x :=
    List.filter_eq_self.mpr fun _ h => List.contains_iff_mem.mpr (core_code h)
  have second : x.payload.filter (fun a => codes.contains a.1) = [] :=
    List.filter_eq_nil_iff.mpr fun a h t => (ok.2.2.1 a h).1 (List.contains_iff_mem.mp t)
  simpa only [List.filter_append,first,second,List.append_nil] using
    (parts ok).filter (fun a => codes.contains a.1)

theorem extra_order (ok : Valid decodeInner x) :
    ((selected x).filter fun a => !codes.contains a.1).Perm x.payload := by
  have first : (fields x).filter (fun a => !codes.contains a.1) = [] :=
    List.filter_eq_nil_iff.mpr fun _ h => by simp [core_code h]
  have second : x.payload.filter (fun a => !codes.contains a.1) = x.payload :=
    List.filter_eq_self.mpr fun a h => by simp [(ok.2.2.1 a h).1]
  simpa only [List.filter_append,first,second,List.nil_append] using
    (parts ok).filter (fun a => !codes.contains a.1)

theorem ordered_eq {ps qs : List Part} (h : Strict ps) (g : Strict qs) (p : ps.Perm qs) :
    ps = qs :=
  List.Perm.eq_of_sorted (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim) h g p

theorem select_iff (ok : Valid decodeInner x) (good : Valid decodeInner y) :
    selected x = selected y ↔ payloadMatches x y = true := by
  rw [payload_iff]
  constructor
  · intro h
    have core := core_order ok
    have extra := extra_order ok
    rw [h] at core extra
    have hf := ordered_eq (core_strict x) (core_strict y)
      (core.symm.trans (core_order good))
    have he := ordered_eq ok.2.1 good.2.1 (extra.symm.trans (extra_order good))
    have hi : x.inner = y.inner := by rw [←ok.2.2.2,←good.2.2.2,he]
    have hs := recover ok.1 good.1 (by rw [slots_codes,slots_codes])
      (by rw [slots_codes]; decide) hf
    simp only [slots,List.cons.injEq,Prod.mk.injEq,Option.some.injEq,true_and,and_true] at hs
    obtain ⟨k,f,s,l,t,a,d⟩ := hs
    exact ⟨k,f,hi,a,d,s,t,l,he⟩
  rintro ⟨k,f,_,a,d,s,t,l,he⟩
  simp only [selected,select,visible ok,visible good,fields,slots,k,f,a,d,s,t,l,he]


/-- A value reader is required only for the remaining fields. Each value
    must consume exactly its bytes, regardless of any following fields. -/
abbrev Reader := Nat → List Nat → Option (List Nat × List Nat)

def Framed (reader : Reader) (x : Tx) :=
  ∀ a ∈ x.payload, ∀ tail, reader a.1 (a.2 ++ tail) = some (a.2,tail)

variable {reader : Reader} {b : Part} {ps qs : List Part} {us vs : List Nat}

theorem encoded (ok : Valid decodeInner x) (mem : a ∈ selected x) :
    Catalog.encodable a.1 = true := by
  rcases List.mem_append.mp ((parts ok).mem_iff.mp mem) with h|h
  · exact (core_tags h).2
  exact (ok.2.2.1 _ h).2.2

theorem framed_piece (ok : Valid decodeInner x) (frame : Framed reader x)
    (mem : a ∈ selected x) (us : List Nat) :
    (a.1 ∈ codes ∧ a.2.length = (tag a.1).length + width a.1) ∨
    (a.1 ∉ codes ∧ reader a.1 (a.2 ++ us) = some (a.2,us)) := by
  rcases List.mem_append.mp ((parts ok).mem_iff.mp mem) with h|h
  · obtain ⟨z,r⟩ := field_numeric h
    exact .inl ⟨core_code h,by rw [r]; simp [numeric]⟩
  exact .inr ⟨(ok.2.2.1 _ h).1,frame _ h _⟩

theorem field_prefix (ok : Valid decodeInner x) (good : Valid decodeInner y)
    (fx : Framed reader x) (fy : Framed reader y)
    (ma : a ∈ selected x) (mb : b ∈ selected y)
    (eq : Wire.header a.1 ++ (a.2 ++ us) = Wire.header b.1 ++ (b.2 ++ vs)) :
    a = b ∧ us = vs := by
  have head := Codec.field_prefix_free (Wire.valid_parts (encoded ok ma))
    (Wire.valid_parts (encoded good mb)) eq
  obtain ⟨t,i,body⟩ := head
  have key : a.1 = b.1 := by omega
  have value : a.2 = b.2 ∧ us = vs := by
    have left := framed_piece ok fx ma us
    have right := framed_piece good fy mb vs
    rw [key] at left
    rcases left with ⟨h,l⟩|⟨h,l⟩ <;> rcases right with ⟨g,r⟩|⟨g,r⟩
    · exact List.append_inj body (l.trans r.symm)
    · contradiction
    · contradiction
    rw [body,r] at l
    exact Prod.mk.inj (Option.some.inj l.symm)
  exact ⟨Prod.ext key value.1,value.2⟩

theorem nonempty (a : Part) (as : List Part) : emit (a::as) ≠ [] := by
  simp only [emit,Wire.header,Codec.field]
  split <;> split <;> simp

theorem parse (ok : Valid decodeInner x) (good : Valid decodeInner y)
    (fx : Framed reader x) (fy : Framed reader y)
    (left : ps ⊆ selected x) (right : qs ⊆ selected y)
    (eq : emit ps = emit qs) : ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons b qs => exact (nonempty _ _ eq.symm).elim
  | cons a ps ih =>
    cases qs with
    | nil => exact (nonempty _ _ eq).elim
    | cons b qs =>
      rw [emit,emit] at eq
      obtain ⟨same,tail⟩ := field_prefix ok good fx fy
        (left List.mem_cons_self) (right List.mem_cons_self) eq
      rw [same,ih (fun _ h => left (List.mem_cons_of_mem _ h))
        (fun _ h => right (List.mem_cons_of_mem _ h)) tail]

theorem bytes_iff (ok : Valid decodeInner x) (good : Valid decodeInner y)
    (fx : Framed reader x) (fy : Framed reader y) :
    bytes x = bytes y ↔ payloadMatches x y = true := by
  rw [←select_iff ok good]
  exact ⟨parse ok good fx fy (List.Subset.refl _) (List.Subset.refl _),congrArg emit⟩


theorem all_disjoint (ok : Valid decodeInner x) :
    ((fields x ++ x.payload).map Prod.fst).Nodup := by
  rw [List.map_append,List.Nodup,List.pairwise_append]
  refine ⟨List.pairwise_map.mpr ((core_strict x).imp fun lt => Nat.ne_of_lt lt),
    List.pairwise_map.mpr (ok.2.1.imp fun lt => Nat.ne_of_lt lt),?_⟩
  intro i hi j hj same
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact (ok.2.2.1 b hb).1 (same ▸ core_code ha)

theorem ordered (ok : Valid decodeInner x) : Strict (selected x) := by
  have trans (a b c : Part) (h : le a b = true) (g : le b c = true) : le a c = true := by
    simp only [le,decide_eq_true_eq] at *; omega
  have total (a b : Part) : (le a b || le b a) = true := by
    simp only [Bool.or_eq_true,le,decide_eq_true_eq]; omega
  have weak : (selected x).Pairwise (fun a b => le a b = true) :=
    List.sorted_mergeSort trans total _
  have unequal : (selected x).Pairwise (fun a b => a.1 ≠ b.1) :=
    List.pairwise_map.mp (((parts ok).map Prod.fst).nodup_iff.mpr (all_disjoint ok))
  exact weak.imp₂ (fun _ _ h ne => Nat.lt_of_le_of_ne (of_decide_eq_true h) ne) unequal

def project (d : Part → Bool) (v : Part → Nat) (a : Part) : Template.Field :=
  ⟨a.1,d a,v a⟩

theorem fields_agree (ok : Valid decodeInner x) (d : Part → Bool) (v : Part → Nat) :
    (selected x).map (project d v) = SignedFields.select false ((raw x).map (project d v)) := by
  have pass : SignedFields.eligible false ((raw x).map (project d v)) =
      ((raw x).filter included).map (project d v) := by
    rw [SignedFields.eligible,List.filter_map]
    rfl
  have ord : SignedFields.Strict ((selected x).map (project d v)) :=
    List.pairwise_map.mpr (ordered ok)
  have unique : SignedFields.Unique (SignedFields.eligible false ((raw x).map (project d v))) := by
    rw [pass,visible ok,SignedFields.Unique,List.map_map]
    exact all_disjoint ok
  apply SignedFields.strict_equality ord (SignedFields.select_strict unique)
  apply List.Perm.trans _ (SignedFields.select_perm _ _).symm
  rw [pass,visible ok]
  exact (parts ok).map _

theorem checked (ok : Valid decodeInner x) (d : Part → Bool) (v : Part → Nat)
    {out : List Template.Slot} {kind : Nat}
    (pass : FormatCheck.check true kind ((raw x).map (project d v)) = some (.ok out)) :
    (selected x).map (project d v) = SignedFields.getSortedFields false out := by
  rw [fields_agree ok,SignedFields.checked_selection pass]

theorem selected_byte (ok : Valid decodeInner x)
    (body : ∀ p ∈ x.payload, ∀ n ∈ p.2, n < 256)
    (mem : a ∈ selected x) (val : n ∈ a.2) : n < 256 := by
  rcases List.mem_append.mp ((parts ok).mem_iff.mp mem) with h|h
  · obtain ⟨z,r⟩ := field_numeric h
    rw [r,numeric] at val
    rcases List.mem_append.mp val with t|t
    · unfold tag at t; split at t <;> simp_all
    exact NativeWire.putBE_bytes _ _ _ t
  exact body a h _ val

theorem bounded (ok : Valid decodeInner x)
    (body : ∀ p ∈ x.payload, ∀ n ∈ p.2, n < 256) :
    ∀ n ∈ bytes x, n < 256 := by
  suffices ∀ ps ⊆ selected x, ∀ n ∈ emit ps, n < 256 from
    this _ (List.Subset.refl _)
  intro ps subset
  induction ps with
  | nil => simp [emit]
  | cons a ps ih =>
    intro n mem
    rw [emit] at mem
    have ha := subset List.mem_cons_self
    rcases List.mem_append.mp mem with h|h
    · exact Codec.field_bytes _ _ (Wire.valid_parts (encoded ok ha)) n h
    rcases List.mem_append.mp h with h|h
    · exact selected_byte ok body ha h
    exact ih (fun _ t => subset (List.mem_cons_of_mem _ t)) n h


def blob (x : Tx) := TxMap.bytes (bytes x)

def WellFormed (decodeInner : List Part → List (Option Nat)) (reader : Reader) (x : Tx) :=
  Valid decodeInner x ∧ Framed reader x ∧ ∀ p ∈ x.payload, ∀ n ∈ p.2, n < 256

theorem blob_iff (ok : WellFormed decodeInner reader x) (good : WellFormed decodeInner reader y) :
    blob x = blob y ↔ payloadMatches x y = true := by
  rw [←bytes_iff ok.1 good.1 ok.2.1 good.2.1]
  refine ⟨fun h => ?_,congrArg TxMap.bytes⟩
  rw [←TxMap.bytes_exact (bounded ok.1 ok.2.2),←TxMap.bytes_exact (bounded good.1 good.2.2)]
  exact congrArg (List.map Fin.val) h

/-- Direct native Payment using a Ticket. Amount, Fee and Destination
    are the remaining signing fields for this restricted shape. -/
def payment (p : PaymentPacket.Packet) (ticket : Nat) : Tx :=
  {kind := some 0, account := p.src, sequence := 0, ticket := some ticket,
    pubKey := some p.key, txnSignature := some p.sig,
    payload := [(393217,NativeWire.amount p.amount),(393224,NativeWire.amount p.fee),
      (524291,NativeWire.account (some p.dst))]}

def paymentReader (c : Nat) (bs : List Nat) :=
  let n := if c = 524291 then 21 else 8
  some (bs.take n,bs.drop n)

theorem read_fixed {xs ys : List Nat} (len : xs.length = n) :
    ((xs ++ ys).take n,(xs ++ ys).drop n) = (xs,ys) := by
  rw [←len,List.take_left,List.drop_left]

theorem payment_record (xs ys : List Nat)
    (len : xs.length = if k = 524291 then 21 else 8) :
    paymentReader k (xs ++ ys) = some (xs,ys) := by
  unfold paymentReader
  exact congrArg some (read_fixed (ys := ys) len)

theorem payment_fit {p : PaymentPacket.Packet} {ticket : Nat}
    (h : p.src < 2^160) (ht : ticket < 2^32) :
    Fits (slots (payment p ticket)) := by
  · intro c n hit
    simp [slots,payment] at hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · decide
    · decide
    · exact ht
    · decide
    exact h

theorem payment_shape (p : PaymentPacket.Packet) (ticket : Nat) :
    Valid (fun _ => []) (payment p ticket) ↔ Fits (slots (payment p ticket)) := by
  refine ⟨fun h => h.1,fun fit => ⟨fit,?_,?_,rfl⟩⟩
  · simp [Strict,payment]
  · intro a hit
    simp [payment] at hit
    rcases hit with rfl|rfl|rfl <;> simp only [included] <;> decide

theorem payment_framed (p : PaymentPacket.Packet) (ticket : Nat) :
    Framed paymentReader (payment p ticket) := by
  · intro a hit tail
    simp [payment] at hit
    rcases hit with rfl|rfl|rfl
    · apply payment_record; simp [NativeWire.amount]
    · apply payment_record; simp [NativeWire.amount]
    apply payment_record; simp [NativeWire.account,Codec.vl]

theorem payment_bytes (p : PaymentPacket.Packet) (ticket : Nat) :
    ∀ a ∈ (payment p ticket).payload, ∀ b ∈ a.2, b < 256 := by
  intro a hit b mem
  simp [payment] at hit
  rcases hit with rfl|rfl|rfl
  · exact NativeWire.putBE_bytes 8 (NativeWire.nativeWord p.amount) b mem
  · exact NativeWire.putBE_bytes 8 (NativeWire.nativeWord p.fee) b mem
  simp only [NativeWire.account,List.mem_append] at mem
  rcases mem with front|later
  · simp [Codec.vl] at front; omega
  exact NativeWire.putBE_bytes 20 p.dst b later

theorem payment_ok {p : PaymentPacket.Packet} {ticket : Nat}
    (h : p.src < 2^160) (ht : ticket < 2^32) :
    WellFormed (fun _ => []) paymentReader (payment p ticket) :=
  ⟨(payment_shape _ _).mpr (payment_fit h ht),payment_framed _ _,payment_bytes _ _⟩


theorem bound_shape (x : Tx) :
    hasSignatureField (binding x) = false ∧ hasEmptySigningPubKey (binding x) = true :=
  ⟨rfl,rfl⟩

theorem bound_ok (ok : WellFormed decodeInner reader x) : WellFormed decodeInner reader (binding x) :=
  ok

theorem neutral (x : Tx) : binding (binding x) = binding x := rfl

theorem same_bytes (ok : WellFormed decodeInner reader x) :
    bytes (binding x) = bytes x := by
  have good := bound_ok ok
  apply (bytes_iff good.1 ok.1 good.2.1 ok.2.1).mpr
  rw [payloadMatches,decide_eq_true_eq,neutral]

end XRPL.ProposalPayload
