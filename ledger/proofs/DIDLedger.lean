import DID
import Activation
import SHAHalf

/-! DID type activation, optional binary field segment, and a logical
    account-indexed DID store. Directory and account effects live in DID. -/
namespace XRPL.DIDLedger
open DID Activation AmendmentTable

def kind : Action → Nat
  | .put _ => 49
  | .delete => 50

def configure (rules : Rules) (c : Config) : Config :=
  {c with
    fixEmpty := enabled rules fixEmptyDID.id
    fixDirectory := enabled rules fixDirectoryLimit.id
    supportSponsor := enabled rules featureSponsor.id}

theorem gate_did (a : Action) : gate (kind a) = some featureDID.id := by
  cases a <;> simp only [kind] <;> decide

theorem admission (rules : Rules) (a : Action) :
    typeGate rules (kind a) = some true ↔ Active rules featureDID.id :=
  gated (gate_did a) (by decide)

theorem switches (rules : Rules) (c : Config) :
    ((configure rules c).fixEmpty = true ↔ Active rules fixEmptyDID.id) ∧
    ((configure rules c).fixDirectory = true ↔ Active rules fixDirectoryLimit.id) ∧
    ((configure rules c).supportSponsor = true ↔ Active rules featureSponsor.id) :=
  ⟨enabled_iff,enabled_iff,enabled_iff⟩

/-- After the type gate, all other common stages are assumed successful. -/
def attempt (rules : Rules) (c : Config) (s : State) (a : Action) : Attempt :=
  if typeGate rules (kind a) = some true then run (configure rules c) s a
  else ⟨-273,s⟩

theorem admitted_iff (rules : Rules) (c : Config) (s : State) (a : Action) :
    (attempt rules c s a).code = 0 ↔
    Active rules featureDID.id ∧ (run (configure rules c) s a).code = 0 := by
  unfold attempt
  rw [← admission rules a]
  split <;> simp_all

def input (owner : Nat) : SHAMap.Blob := 0 :: 0x49 :: SHAHalf.octets 20 owner
def key (owner : Nat) : SHAMap.Key := SHAHalf.hash (input owner)

theorem key_layout (account : Nat) :
    (input account).map Fin.val = [0,73] ++ NativeWire.putBE 20 account ∧
    (input account).length = 22 ∧
    List.ofFn (key account) = (SHAHalf.full (input account)).take 32 := by
  refine ⟨?_,?_,SHAHalf.hash_prefix _⟩
  · simp [input,SHAHalf.octets_values]
    decide
  · simp [input,SHAHalf.octets_length]

theorem input_injective {a b : Nat} (ha : a < 2^160) (hb : b < 2^160)
    (eq : input a = input b) : a = b := by
  apply SHAHalf.account_input_injective ha hb
  simpa [SHAHalf.accountInput] using (show SHAHalf.octets 20 a = SHAHalf.octets 20 b by
    simpa [input] using eq)

theorem separate_account (a b : Nat) : input a ≠ SHAHalf.accountInput b := by
  simp [input,SHAHalf.accountInput]

abbrev Store := SHAMap.Key → Option Row

def replace (st : Store) (s : State) (a : Attempt) : Store :=
  fun k => if a.code = 0 ∧ List.ofFn k = List.ofFn (key s.owner) then a.staged.row else st k

theorem lookup (st : Store) (s : State) (a : Attempt) (old : st (key s.owner) = s.row) :
    replace st s a (key s.owner) = (retain s a).row := by
  by_cases success : a.code = 0 <;> simp [replace,retain,old,success]

theorem failed (st : Store) (s : State) (a : Attempt) (err : a.code ≠ 0) :
    replace st s a = st := by
  funext k
  simp [replace,err]

theorem equal_bytes {n : Nat} (a b : Fin n → Fin 256) (same : List.ofFn a = List.ofFn b) :
    a = b := by
  funext i
  have eq := congrArg (fun l : List (Fin 256) => l[i.val]?) same
  simpa [List.getElem?_ofFn,i.isLt] using eq

theorem frame (st : Store) (s : State) (a : Attempt) (k : SHAMap.Key) (other : k ≠ key s.owner) :
    replace st s a k = st k := by
  apply if_neg
  intro h
  exact other (equal_bytes _ _ h.2)

theorem distinct_owner (st : Store) (s : State) (a : Attempt) (b : Nat)
    (valid : s.owner < 2^160) (bound : b < 2^160) (other : b ≠ s.owner)
    (binding : key b = key s.owner → input b = input s.owner) :
    replace st s a (key b) = st (key b) :=
  frame _ _ _ _ (fun eq => other (input_injective bound valid (binding eq)))

/-- URI, DIDDocument and Data are the three VL fields in binary order.
    Account (0x81) immediately follows this optional segment. -/
def encodeOne (tag : List Nat) : Field → List Nat
  | none => []
  | some bs => tag ++ Codec.vl bs.length ++ bs.map UInt8.toNat

def segment (x : Fields) :=
  encodeOne [0x75] x.uri ++ encodeOne [0x70,26] x.document ++ encodeOne [0x70,27] x.data

def readOne (tag bytes : List Nat) : Option (Field × List Nat) :=
  if bytes.take tag.length = tag then do
    let (n,tail) ← Codec.readVL (bytes.drop tag.length)
    if n > 256 ∨ n > tail.length then none
    else if (tail.take n).all (fun b => decide (b < 256)) then
      some (some ((tail.take n).map UInt8.ofNat),tail.drop n)
    else none
  else some (none,bytes)

def decodeSegment (xs : List Nat) : Option (Fields × List Nat) := do
  let (uri,a) ← readOne [0x75] xs
  let (doc,b) ← readOne [0x70,26] a
  let (data,tail) ← readOne [0x70,27] b
  some (⟨uri,doc,data⟩,tail)

theorem value_read (tag tail : List Nat) (x : Field) (fit : bounded x)
    (boundary : tail.take tag.length ≠ tag) :
    readOne tag (encodeOne tag x ++ tail) = some (x,tail) := by
  cases x with
  | none => simp [encodeOne,readOne,boundary]
  | some bs =>
    have size := fit _ rfl
    have bound : bs.length ≤ 918744 := by omega
    have t : (bs.map UInt8.toNat ++ tail).take bs.length = bs.map UInt8.toNat := by
      simp
    have d : (bs.map UInt8.toNat ++ tail).drop bs.length = tail := by
      simp
    have fits : bs.length ≤ (bs.map UInt8.toNat ++ tail).length := by simp
    have octets : (bs.map UInt8.toNat).all (fun b => decide (b < 256)) = true := by
      rw [List.all_eq_true]
      intro b member
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
      exact decide_eq_true x.toNat_lt
    simp only [encodeOne,readOne,List.append_assoc,List.take_left,List.drop_left,if_true,
      Codec.vl_roundtrip _ bound,Option.bind_some, Nat.not_lt_of_ge size, Nat.not_lt_of_ge fits,
      or_self,if_false,t,d,octets]
    simp [List.map_map,Function.comp_def,size]
    exact fun x _ => x.toNat_lt

theorem segment_roundtrip (x : Fields) (h : fits x) (tail : List Nat) :
    decodeSegment (segment x ++ 0x81 :: tail) = some (x,0x81 :: tail) := by
  unfold segment decodeSegment
  simp only [List.append_assoc]
  have u : (encodeOne [112,26] x.document ++ (encodeOne [112,27] x.data ++ 129::tail)).take 1 ≠
      [117] := by
    cases x.document <;> cases x.data <;> simp [encodeOne]
  have v : (encodeOne [112,27] x.data ++ 129::tail).take 2 ≠ [112,26] := by
    cases x.data <;> simp [encodeOne]
  have w : (129::tail).take 2 ≠ [112,27] := by simp
  rw [value_read [117] _ _ h.1 u]
  simp [value_read [112,26] _ _ h.2.1 v,value_read [112,27] _ _ h.2.2 w]

theorem segment_injective {x y : Fields} (hx : fits x) (hy : fits y)
    (same : segment x = segment y) : x = y := by
  have d := segment_roundtrip x hx []
  rw [same,segment_roundtrip y hy] at d
  exact (Prod.mk.inj (Option.some.inj d)).1.symm

theorem field_ids :
    Codec.field 7 5 = [0x75] ∧ Codec.field 7 26 = [0x70,26] ∧
    Codec.field 7 27 = [0x70,27] ∧ Codec.field 8 1 = [0x81] := by decide

theorem retained_row {rules : Rules} {c : Config} {a : Action} {s : State} {n : Nat}
    {st : Store} {r : Row} (old : st (key s.owner) = s.row)
    (coherence : coherent n s) (room : n < maxCount) (present : live s)
    (fix : Active rules fixEmptyDID.id)
    (read : replace st s (attempt rules c s a) (key s.owner) = some r) (tail : List Nat) :
    let finalState := retain s (attempt rules c s a)
    finalState.owners = n + 1 ∧ finalState.member = some r.page ∧
      r.owner = finalState.owner ∧ absent r.fields = false ∧
      decodeSegment (segment r.fields ++ 0x81::tail) = some (r.fields,0x81::tail) := by
  have h : coherent n (retain s (attempt rules c s a)) ∧
      live (retain s (attempt rules c s a)) := by
    unfold attempt
    split
    · exact preserved coherence room present ((switches rules c).1.mpr fix)
    · simpa [retain] using (And.intro coherence present)
  rw [lookup _ _ _ old] at read
  obtain ⟨coh,existsField⟩ := h
  simp only [coherent,read] at coh
  obtain ⟨link,owner,count,f⟩ := coh
  exact ⟨count,link,owner,existsField _ read,
    segment_roundtrip r.fields ⟨f.1.1,f.2.1.1,f.2.2.1⟩ tail⟩

end XRPL.DIDLedger
