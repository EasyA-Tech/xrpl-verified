import StoredPolicy

/-! Decoded FeeSettings projection of Ledger::setup. The wire codec below
    covers the blank and two complete, zero-flag, unthreaded profiles. -/
namespace XRPL.FeeSettings
open SHAMap

abbrev U32 := Fin (2^32)
abbrev U64 := Fin (2^64)

structure Schedule where
  base : Int
  reserve : Int
  increment : Int
  gasLimit : U32
  bytecodeSizeLimit : U32
  gasPrice : U32

inductive Amount where
  | xrp (drops : Int)
  | nonNative

structure Fields where
  baseFee : Option U64 := none
  referenceFeeUnits : Option U32 := none
  reserveBase : Option U32 := none
  reserveIncrement : Option U32 := none
  baseFeeDrops : Option Amount := none
  reserveBaseDrops : Option Amount := none
  reserveIncrementDrops : Option Amount := none
  gasLimit : Option U32 := none
  bytecodeSizeLimit : Option U32 := none
  gasPrice : Option U32 := none

/-- Signed 64-bit XRPAmount assignment of a decoded unsigned BaseFee. -/
def signed (n : U64) : Int :=
  if n.val < 2^63 then ↑n.val else (n.val : Int) - 2^64

def old (r : Fields) :=
  r.baseFee.isSome || r.reserveBase.isSome || r.reserveIncrement.isSome

def modern (r : Fields) :=
  r.baseFeeDrops.isSome || r.reserveBaseDrops.isSome || r.reserveIncrementDrops.isSome

def extension (r : Fields) :=
  r.gasLimit.isSome || r.bytecodeSizeLimit.isSome || r.gasPrice.isSome

def native : Option Amount → Bool
  | some .nonNative => false
  | _ => true

def assign (prior : Int) : Option Amount → Int
  | some (.xrp value) => value
  | _ => prior

def gas (smart : Bool) (prior : Schedule) (r : Fields) : Schedule :=
  if smart then {prior with
    gasLimit := r.gasLimit.getD 1000000
    bytecodeSizeLimit := r.bytecodeSizeLimit.getD 100000
    gasPrice := r.gasPrice.getD 1000000}
  else prior

def load (smart : Bool) (prior : Schedule) (r : Fields) : Schedule :=
  gas smart {prior with
    base := assign ((r.baseFee.map signed).getD prior.base) r.baseFeeDrops
    reserve := assign ((r.reserveBase.map (fun n => (n.val : Int))).getD prior.reserve)
      r.reserveBaseDrops
    increment := assign ((r.reserveIncrement.map (fun n => (n.val : Int))).getD prior.increment)
      r.reserveIncrementDrops} r

/-- Return the resulting schedule exactly on success of the local fee checks. -/
def setup (xrpFees smartEscrow : Bool) (prior : Schedule) (raw : Option Fields) :
    Option Schedule :=
  match raw with
  | none => some prior
  | some r =>
    if (!native r.baseFeeDrops || !native r.reserveBaseDrops || !native r.reserveIncrementDrops ||
        (old r && modern r) || (!xrpFees && modern r) || (!smartEscrow && extension r))
    then none else some (load smartEscrow prior r)

def policyFees (s : Schedule) : Option StoredPolicy.Fees :=
  if 0 ≤ s.reserve ∧ 0 ≤ s.increment then some ⟨s.reserve.toNat,s.increment.toNat⟩ else none

def key (h : Hash) : Key := h [0,0x65]

variable {x sm : Bool} {p q : Schedule} {r : Fields}

theorem signed_range (n : U64) : -(2^63) ≤ signed n ∧ signed n < 2^63 := by
  have bound := n.isLt
  unfold signed
  split <;> omega

theorem setup_iff : setup x sm p (some r) = some q ↔
    native r.baseFeeDrops = true ∧ native r.reserveBaseDrops = true ∧
    native r.reserveIncrementDrops = true ∧
    (modern r = true → old r = false ∧ x = true) ∧
    (extension r = true → sm = true) ∧ q = load sm p r := by
  simp only [setup]
  split
  · rename_i bad
    simp only [reduceCtorEq,false_iff]
    rintro ⟨a,b,c,yes,ext,_⟩
    cases n : modern r <;> cases e : extension r <;> simp_all
  · rename_i good
    rw [Option.some.injEq,eq_comm]
    cases n : modern r <;> cases e : extension r <;> simp_all

theorem absent (x sm : Bool) (p : Schedule) : setup x sm p none = some p := rfl

theorem reference_ignored (x sm : Bool) (p : Schedule) (r : Fields) (units : Option U32) :
    setup x sm p (some {r with referenceFeeUnits := units}) = setup x sm p (some r) := rfl

theorem mixed (oldSeen : old r = true) (newSeen : modern r = true) :
    setup x sm p (some r) = none := by simp [setup,oldSeen,newSeen]

theorem disabled_xrp (newSeen : modern r = true) : setup false sm p (some r) = none := by
  simp [setup,newSeen]

theorem disabled_smart (ext : extension r = true) : setup x false p (some r) = none := by
  simp [setup,ext]

theorem bad_type (invalid : r.baseFeeDrops = some .nonNative ∨
    r.reserveBaseDrops = some .nonNative ∨ r.reserveIncrementDrops = some .nonNative) :
    setup x sm p (some r) = none := by
  rcases invalid with bad|bad|bad <;> simp [setup,bad,native]

theorem reserves (ok : setup x sm p (some r) = some q) :
    q.reserve = assign ((r.reserveBase.map (fun n => (n.val : Int))).getD p.reserve)
      r.reserveBaseDrops ∧
    q.increment = assign ((r.reserveIncrement.map (fun n => (n.val : Int))).getD p.increment)
      r.reserveIncrementDrops := by
  rw [(setup_iff.mp ok).2.2.2.2.2]
  cases sm <;> exact ⟨rfl,rfl⟩

theorem gas_defaults (ok : setup x true p (some r) = some q) :
    q.gasLimit = r.gasLimit.getD 1000000 ∧
    q.bytecodeSizeLimit = r.bytecodeSizeLimit.getD 100000 ∧
    q.gasPrice = r.gasPrice.getD 1000000 := by
  rw [(setup_iff.mp ok).2.2.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem policy_iff (s : Schedule) (f : StoredPolicy.Fees) :
    policyFees s = some f ↔ s.reserve = (f.baseReserve : Int) ∧
      s.increment = (f.ownerIncrement : Int) := by
  cases f
  unfold policyFees
  split <;> simp <;> omega

theorem account_reserve {f : StoredPolicy.Fees} (ok : policyFees q = some f)
    (a : RootCodec.Row) :
    StoredPolicy.reserve f a = q.reserve + q.increment * (a.owners : Int) := by
  obtain ⟨base,inc⟩ := (policy_iff q f).mp ok
  rw [StoredPolicy.reserve_formula,base,inc,Int.mul_one]

inductive Row where
  | blank
  | legacy (base reserve increment : Nat)
  | drops (base reserve increment : Nat)
  deriving DecidableEq

def Valid : Row → Prop
  | .blank => True
  | .legacy b a i => b < 2^64 ∧ a < 2^32 ∧ i < 2^32
  | .drops b a i => b ≤ 10^17 ∧ a ≤ 10^17 ∧ i ≤ 10^17

instance (w : Row) : Decidable (Valid w) := by cases w <;> unfold Valid <;> infer_instance

def u32 (n : Nat) : U32 := ⟨n % 2^32,by omega⟩
def u64 (n : Nat) : U64 := ⟨n % 2^64,by omega⟩

def fields : Row → Fields
  | .blank => {}
  | .legacy b a i =>
    {baseFee := some (u64 b),referenceFeeUnits := some 10,
     reserveBase := some (u32 a),reserveIncrement := some (u32 i)}
  | .drops b a i =>
    {baseFeeDrops := some (.xrp b),reserveBaseDrops := some (.xrp a),
     reserveIncrementDrops := some (.xrp i)}

def common : Blob := [0x11,0,0x73,0x22,0,0,0,0]

open RootCodec (word readWord read_word skip)

def encode : Row → Blob
  | .blank => common
  | .legacy b a i =>
    common ++ [0x20,30,0,0,0,10,0x20,31] ++ (word 4 a).toList ++
      [0x20,32] ++ (word 4 i).toList ++ [0x35] ++ (word 8 b).toList
  | .drops b a i =>
    common ++ [0x60,22] ++ (word 8 (2^62+b)).toList ++
      [0x60,23] ++ (word 8 (2^62+a)).toList ++ [0x60,24] ++ (word 8 (2^62+i)).toList

def candidate (bs : Blob) : Row :=
  if bs.length = 8 then .blank
  else if bs.length = 35 then .legacy (readWord 8 (bs.drop 27))
    (readWord 4 (bs.drop 16)) (readWord 4 (bs.drop 22))
  else .drops (readWord 8 (bs.drop 10) - 2^62) (readWord 8 (bs.drop 20) - 2^62)
    (readWord 8 (bs.drop 30) - 2^62)

def decode (bs : Blob) : Option Row :=
  let w := candidate bs
  if decide (Valid w) && encode w == bs then some w else none

theorem headers :
    Codec.field 1 1 = [0x11] ∧ Codec.field 2 2 = [0x22] ∧
    Codec.field 2 30 = [0x20,30] ∧ Codec.field 2 31 = [0x20,31] ∧
    Codec.field 2 32 = [0x20,32] ∧ Codec.field 3 5 = [0x35] ∧
    Codec.field 6 22 = [0x60,22] ∧ Codec.field 6 23 = [0x60,23] ∧
    Codec.field 6 24 = [0x60,24] := by decide

theorem lengths (b a i : Nat) :
    (encode .blank).length = 8 ∧ (encode (.legacy b a i)).length = 35 ∧
    (encode (.drops b a i)).length = 38 := by simp [encode,common]

theorem native_bytes {n : Nat} (bound : n ≤ 10^17) :
    NativeWire.legal true n ∧
    (word 8 (2^62+n)).toList = TxMap.bytes (NativeWire.amount n) ∧
    NativeWire.unpack (2^62+n) = some (n : Int) := by
  have ok : NativeWire.legal true n := by simp [NativeWire.legal]; omega
  have w : NativeWire.nativeWord n = 2^62+n := by simp [NativeWire.nativeWord]; omega
  exact ⟨ok,by rw [RootCodec.word_bytes,NativeWire.amount,w],
    (NativeWire.unpack_iff ..).mpr ⟨NativeWire.legal_fits ok,w.symm⟩⟩

theorem candidate_encode {w : Row} (v : Valid w) : candidate (encode w) = w := by
  cases w with
  | blank => rfl
  | legacy b a i =>
    have hb : b < 256^8 := v.1
    have ha : a < 256^4 := v.2.1
    have hi : i < 256^4 := v.2.2
    have base := read_word _ _ hb []
    rw [List.append_nil] at base
    rw [candidate,(lengths b a i).2.1,if_neg (by decide),if_pos rfl]
    simp (disch := simp) only [encode,common,List.append_assoc,skip,List.length_cons,
      List.length_nil,Vector.length_toList,Nat.reduceSub,Nat.reduceAdd,List.drop_zero,
      base,read_word _ _ ha,read_word _ _ hi,if_false,if_true]
  | drops b a i =>
    unfold Valid at v
    have hb : 2^62+b < 256^8 := by omega
    have ha : 2^62+a < 256^8 := by omega
    have hi : 2^62+i < 256^8 := by omega
    have inc := read_word _ _ hi []
    rw [List.append_nil] at inc
    rw [candidate,(lengths b a i).2.2,if_neg (by decide),if_neg (by decide)]
    simp (disch := simp) only [encode,common,List.append_assoc,skip,List.length_cons,
      List.length_nil,Vector.length_toList,Nat.reduceSub,Nat.reduceAdd,List.drop_zero,
      inc,read_word _ _ hb,read_word _ _ ha,if_false,if_true,Nat.add_sub_cancel_left]

theorem decode_encode {w : Row} (ok : Valid w) : decode (encode w) = some w := by
  simp [decode,candidate_encode ok,ok]

theorem decode_iff {w : Row} {bs : Blob} :
    decode bs = some w ↔ Valid w ∧ bs = encode w := by
  refine ⟨?_,by rintro ⟨v,rfl⟩; exact decode_encode v⟩
  simp only [decode]
  split
  · rename_i condition
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at condition
    intro eq
    cases eq
    exact ⟨condition.1,condition.2.symm⟩
  · simp

theorem injective {a b : Row} (ha : Valid a) (hb : Valid b) (eq : encode a = encode b) :
    a = b := by
  have e := congrArg decode eq
  rwa [decode_encode ha,decode_encode hb,Option.some.injEq] at e

def complete (p : Schedule) (sm : Bool) (b : Int) (a i : Nat) : Schedule :=
  gas sm {p with base := b,reserve := a,increment := i} {}

theorem blank (x sm : Bool) (p : Schedule) :
    setup x sm p (some (fields .blank)) = some (gas sm p {}) := by
  cases x <;> cases sm <;> rfl

theorem legacy {b a i : Nat} (v : Valid (.legacy b a i)) (x sm : Bool) (p : Schedule) :
    setup x sm p (some (fields (.legacy b a i))) =
      some (complete p sm (if b < 2^63 then ↑b else (b : Int)-2^64) a i) := by
  have ok : setup x sm p (some (fields (.legacy b a i))) =
      some (load sm p (fields (.legacy b a i))) := by cases x <;> cases sm <;> rfl
  rw [ok]
  have hb : b < 2^64 := v.1
  have ha : a < 2^32 := v.2.1
  have hi : i < 2^32 := v.2.2
  cases sm <;> simp [complete,gas,load,fields,assign,signed,u64,u32,
    Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hi]

theorem drops (b a i : Nat) (x sm : Bool) (p : Schedule) :
    setup x sm p (some (fields (.drops b a i))) =
      if x then some (complete p sm b a i) else none := by
  cases x <;> cases sm <;> rfl

theorem policy_complete (p : Schedule) (sm : Bool) (b : Int) (a i : Nat) :
    policyFees (complete p sm b a i) = some ⟨a,i⟩ := by
  apply (policy_iff ..).mpr
  cases sm <;> exact ⟨rfl,rfl⟩

theorem equivalent {b a i : Nat} (v : Valid (.legacy b a i)) (fit : b < 2^63)
    (sm : Bool) (p : Schedule) :
    setup true sm p (some (fields (.legacy b a i))) =
      setup true sm p (some (fields (.drops b a i))) := by
  rw [legacy v,drops,if_pos fit,if_pos rfl]

def extract (x sm : Bool) (p : Schedule) (bs : Blob) : Option StoredPolicy.Fees := do
  let w ← decode bs
  let s ← setup x sm p (some (fields w))
  policyFees s

theorem legacy_fees {b a i : Nat} (v : Valid (.legacy b a i)) (x sm : Bool) (p : Schedule) :
    extract x sm p (encode (.legacy b a i)) = some ⟨a,i⟩ := by
  simp only [extract,decode_encode v,Option.bind_eq_bind,Option.some_bind,legacy v,policy_complete]

theorem drops_fees {b a i : Nat} (v : Valid (.drops b a i)) (x sm : Bool) (p : Schedule) :
    extract x sm p (encode (.drops b a i)) = if x then some ⟨a,i⟩ else none := by
  cases x <;> simp [extract,decode_encode v,drops,policy_complete]

theorem extract_iff {bs : Blob} {f : StoredPolicy.Fees} :
    extract x sm p bs = some f ↔ ∃ w s, Valid w ∧ bs = encode w ∧
      setup x sm p (some (fields w)) = some s ∧
      s.reserve = (f.baseReserve : Int) ∧ s.increment = (f.ownerIncrement : Int) := by
  simp only [extract,Option.bind_eq_bind,Option.bind_eq_some,decode_iff,policy_iff]
  constructor
  · rintro ⟨w,⟨valid,eq⟩,s,ok,fees⟩
    exact ⟨w,s,valid,eq,ok,fees⟩
  rintro ⟨w,s,valid,eq,ok,fees⟩
  exact ⟨w,⟨valid,eq⟩,s,ok,fees⟩

/-- A missing entry keeps the inherited schedule. A present out-of-profile
    payload fails this wire reader rather than inheriting silently. -/
noncomputable def read (h : Hash) (t : Tree) (x sm : Bool) (p : Schedule) :
    Option StoredPolicy.Fees :=
  match lookup (key h) 0 t with
  | none => policyFees p
  | some bs => extract x sm p bs

theorem read_drops {h : Hash} {t : Tree} {b a i : Nat} (v : Valid (.drops b a i))
    (entry : lookup (key h) 0 t = some (encode (.drops b a i))) (sm : Bool) (p : Schedule) :
    read h t true sm p = some ⟨a,i⟩ := by
  rw [read,entry]
  exact drops_fees v true sm p

theorem read_legacy {h : Hash} {t : Tree} {b a i : Nat} (v : Valid (.legacy b a i))
    (entry : lookup (key h) 0 t = some (encode (.legacy b a i))) (x sm : Bool) (p : Schedule) :
    read h t x sm p = some ⟨a,i⟩ := by
  rw [read,entry]
  exact legacy_fees v x sm p

theorem read_reserve {h : Hash} {t : Tree} {f : StoredPolicy.Fees} {bs : Blob}
    (entry : lookup (key h) 0 t = some bs)
    (ok : read h t x sm p = some f) :
    ∃ w s, Valid w ∧ bs = encode w ∧ setup x sm p (some (fields w)) = some s ∧
      ∀ a : RootCodec.Row, StoredPolicy.reserve f a = s.reserve + s.increment * (a.owners : Int) := by
  simp only [read,entry] at ok
  obtain ⟨w,s,v,eq,step,counts⟩ := extract_iff.mp ok
  exact ⟨w,s,v,eq,step,account_reserve ((policy_iff s f).mpr counts)⟩

theorem sparse (p : Schedule) (base : Int) :
    setup true false p (some {baseFeeDrops := some (.xrp base)}) =
      some {p with base := base} := rfl

theorem blank_fees (x sm : Bool) (p : Schedule) :
    extract x sm p (encode .blank) = policyFees p := by
  rw [extract,decode_encode (w := .blank) trivial,Option.bind_eq_bind,Option.some_bind,
    blank,Option.bind_eq_bind,Option.some_bind]
  cases sm <;> rfl

theorem wire_equivalent {b a i : Nat} (v : Valid (.legacy b a i)) (bound : b ≤ 10^17)
    (sm : Bool) (p : Schedule) :
    Valid (.drops b a i) ∧ encode (.legacy b a i) ≠ encode (.drops b a i) ∧
    setup true sm p (some (fields (.legacy b a i))) =
      setup true sm p (some (fields (.drops b a i))) ∧
    extract true sm p (encode (.legacy b a i)) = extract true sm p (encode (.drops b a i)) := by
  have width : a < 2^32 ∧ i < 2^32 := v.2
  have vd : Valid (.drops b a i) := ⟨bound,by omega,by omega⟩
  refine ⟨vd,fun eq => ?_,equivalent v (by omega) sm p,?_⟩
  · have impossible := injective v vd eq
    contradiction
  rw [legacy_fees v,drops_fees vd,if_pos rfl]

theorem release_legacy (b a i : Nat) :
    (encode (.legacy b a i)).map Fin.val =
      Codec.field 1 1 ++ NativeWire.putBE 2 0x73 ++ Codec.field 2 2 ++ NativeWire.putBE 4 0 ++
      Codec.field 2 30 ++ NativeWire.putBE 4 10 ++ Codec.field 2 31 ++ NativeWire.putBE 4 a ++
      Codec.field 2 32 ++ NativeWire.putBE 4 i ++ Codec.field 3 5 ++ NativeWire.putBE 8 b := by
  simp only [encode,common,List.map_append,RootCodec.word_bytes,
    TxMap.bytes_exact (NativeWire.putBE_bytes _ _),List.append_assoc]
  rfl

theorem release_drops {b a i : Nat} (v : Valid (.drops b a i)) :
    (encode (.drops b a i)).map Fin.val =
      Codec.field 1 1 ++ NativeWire.putBE 2 0x73 ++ Codec.field 2 2 ++ NativeWire.putBE 4 0 ++
      Codec.field 6 22 ++ NativeWire.amount b ++ Codec.field 6 23 ++ NativeWire.amount a ++
      Codec.field 6 24 ++ NativeWire.amount i := by
  have eq (n : Nat) (bound : n ≤ 10^17) :
      (word 8 (2^62+n)).toList.map Fin.val = NativeWire.amount n := by
    rw [(native_bytes bound).2.1]
    exact TxMap.bytes_exact (NativeWire.putBE_bytes _ _)
  simp only [encode,common,List.map_append,eq _ v.1,eq _ v.2.1,eq _ v.2.2,List.append_assoc]
  rfl

#print axioms setup_iff
#print axioms native_bytes
#print axioms decode_iff
#print axioms equivalent
#print axioms read_reserve
#print axioms wire_equivalent
#print axioms release_drops

end XRPL.FeeSettings
