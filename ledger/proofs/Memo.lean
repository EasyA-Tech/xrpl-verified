import Nested
import Wire

/-! Local validation of the Memos array of a decoded transaction.
    Payloads supply the optional bytes recovered from each blob's text.
    See ../Memo.md. -/
namespace XRPL.Memo
open Template
open Nested (Node top children)

def memos := 983049
def memo := 917514
def typeCode := 458764
def dataCode := 458765
def formatCode := 458766

abbrev Payload := Field → Option (List Nat)

def symbols : List Nat :=
  "0123456789-._~:/?#[]@!$&'()*+,;=%ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toList.map Char.toNat

def punctuation : List Nat :=
  [45,46,95,126,58,47,63,35,91,93,64,33,36,38,39,40,41,42,43,44,59,61,37]

def Allowed (b : Nat) : Prop :=
  (48 ≤ b ∧ b ≤ 57) ∨ b ∈ punctuation ∨ (65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122)

def allowed (b : Nat) := symbols.contains b

def Name (c : Nat) : Prop := c = typeCode ∨ c = dataCode ∨ c = formatCode

def name (c : Nat) := c == typeCode || c == dataCode || c == formatCode

def GoodField (p : Payload) (x : Node) : Prop :=
  ∃ f bs, x = .scalar f ∧ Name f.code ∧ p f = some bs ∧
    (∀ b ∈ bs, b < 256) ∧ (f.code ≠ dataCode → ∀ b ∈ bs, Allowed b)

def GoodObject (p : Payload) (x : Node) : Prop :=
  ∃ f cs, x = .object f cs ∧ f.code = memo ∧ ∀ y ∈ cs, GoodField p y

def bytes (p : Payload) (x : Node) : List Nat := (p (top x)).getD []

def fieldBytes (p : Payload) (x : Node) :=
  Wire.header (top x).code ++ Codec.vl (bytes p x).length ++ bytes p x

def sorted (cs : List Node) := cs.mergeSort (fun a b => (top a).code ≤ (top b).code)

def objectBytes (p : Payload) (x : Node) :=
  Wire.header (top x).code ++ (sorted (children x)).flatMap (fieldBytes p) ++ Codec.field 14 1

/-- STArray::add by itself. No enclosing field header or array terminator. -/
def serialized (p : Payload) (cs : List Node) := cs.flatMap (objectBytes p)

def GoodArray (p : Payload) (x : Node) : Prop :=
  ∃ f cs, x = .array f cs ∧ f.code = memos ∧ (serialized p cs).length ≤ 1024 ∧
    ∀ y ∈ cs, GoodObject p y

def fieldCost (p : Payload) (x : Node) :=
  1 + (Codec.vl (bytes p x).length).length + (bytes p x).length

def objectCost (p : Payload) (x : Node) := 2 + ((children x).map (fieldCost p)).sum

def cost (p : Payload) (cs : List Node) := (cs.map (objectCost p)).sum

def checkField (p : Payload) : Node → Bool
  | .scalar f =>
    match p f with
    | none => false
    | some bs => name f.code && bs.all (· < 256) && (f.code == dataCode || bs.all allowed)
  | _ => false

def checkObject (p : Payload) : Node → Bool
  | .object f cs => f.code == memo && cs.all (checkField p)
  | _ => false

def checkArray (p : Payload) : Node → Bool
  | .array f cs => f.code == memos && decide (cost p cs ≤ 1024) && cs.all (checkObject p)
  | _ => false

def check (xs : List Node) (payload : Payload) : Bool :=
  xs.all fun n => if (top n).code == memos then checkArray payload n else true

variable {p : Payload} {x y z : Node} {cs xs ys : List Node} {f : Field} {b c : Nat}

theorem headers :
    Wire.header memos = [0xf9] ∧ Wire.header memo = [0xea] ∧
    Wire.header typeCode = [0x7c] ∧ Wire.header dataCode = [0x7d] ∧
    Wire.header formatCode = [0x7e] ∧ Codec.field 14 1 = [0xe1] ∧
    Codec.field 15 1 = [0xf1] := by decide

theorem alphabet : symbols = List.range' 48 10 ++ punctuation ++ List.range' 65 26 ++
    List.range' 97 26 := by decide

theorem alphabet_size : symbols.length = 85 ∧ symbols.Nodup ∧ ∀ b ∈ symbols, b < 128 := by
  have valid : symbols.all (· < 128) = true := by decide
  exact ⟨by decide,Registry.distinct_keys (by decide),
    fun _ h => of_decide_eq_true (List.all_eq_true.mp valid _ h)⟩

theorem allowed_iff : allowed b = true ↔ Allowed b := by
  have interval (s n : Nat) : b ∈ List.range' s (n+1) ↔ s ≤ b ∧ b ≤ s+n := by
    rw [List.mem_range']
    simp only [Nat.one_mul]
    exact ⟨by rintro ⟨i,h,eq⟩; omega,fun h => ⟨b-s,by omega,by omega⟩⟩
  rw [allowed,List.contains_iff_mem,alphabet]
  simp only [List.mem_append,interval 48 9,interval 65 25,interval 97 25,or_assoc]
  rfl

theorem name_iff : name c = true ↔ Name c := by simp [name,Name,or_assoc]

theorem field_iff : checkField p x = true ↔ GoodField p x := by
  cases x with
  | scalar f =>
    cases got : p f with
    | none => simp [checkField,GoodField,got]
    | some data =>
      by_cases isData : f.code = dataCode <;>
        simp [checkField,GoodField,got,name_iff,List.all_eq_true,allowed_iff,isData,and_assoc]
  | _ => simp [checkField,GoodField]

theorem object_iff : checkObject p x = true ↔ GoodObject p x := by
  cases x <;> simp [checkObject,GoodObject,List.all_eq_true,field_iff]

  rename_i f cs
  exact ⟨fun h => ⟨f,cs,⟨rfl,rfl⟩,h⟩, by rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h⟩

theorem field_header (valid : Name c) : (Wire.header c).length = 1 := by
  rcases valid with rfl|rfl|rfl <;> decide

theorem field_size (good : GoodField p x) : (fieldBytes p x).length = fieldCost p x := by
  obtain ⟨f,bs,rfl,valid,_⟩ := good
  simp only [fieldBytes,List.length_append,top,field_header valid,fieldCost]

theorem sum_perm {α : Type} {as bs : List α} (perm : as.Perm bs) (n : α → Nat) :
    (as.map n).sum = (bs.map n).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem object_size (good : GoodObject p x) :
    (objectBytes p x).length = objectCost p x := by
  obtain ⟨f,cs,rfl,hf,valid⟩ := good
  have same : (sorted cs).map (fun y => (fieldBytes p y).length) =
      (sorted cs).map (fieldCost p) := by
    apply List.map_congr_left
    intro y mem
    exact field_size (valid y (List.mem_mergeSort.mp mem))
  have perm : (sorted cs).Perm cs := List.mergeSort_perm ..
  simp only [objectBytes,top,hf,headers.2.1,headers.2.2.2.2.2.1,children,
    List.length_append,List.length_cons,List.length_nil,List.length_flatMap,same,
    sum_perm perm (fieldCost p),objectCost]
  omega

theorem serialized_size (valid : ∀ y ∈ cs, GoodObject p y) :
    (serialized p cs).length = cost p cs := by
  rw [serialized,List.length_flatMap,cost]
  exact congrArg List.sum (List.map_congr_left (fun y mem => object_size (valid y mem)))

theorem array_iff : checkArray p x = true ↔ GoodArray p x := by
  cases x with
  | array f cs =>
    simp only [checkArray,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,object_iff]
    constructor
    · rintro ⟨⟨hf,len⟩,valid⟩
      exact ⟨f,cs,rfl,hf,by rw [serialized_size valid]; exact len,valid⟩
    rintro ⟨_,_,eq,hf,len,valid⟩
    cases eq
    exact ⟨⟨hf,by rw [← serialized_size valid]; exact len⟩,valid⟩
  | _ => simp [checkArray,GoodArray]

theorem check_iff : check xs p = true ↔
    ∀ n ∈ xs, (top n).code = memos → GoodArray p n := by
  rw [check,List.all_eq_true]
  constructor
  · intro good n mem yes
    simpa [yes,array_iff] using good n mem
  intro good n mem
  by_cases eq : (top n).code = memos
  · simpa [eq,array_iff] using good n mem eq
  simp [eq]

theorem absent (miss : ∀ n ∈ xs, (top n).code ≠ memos) (payload : Payload) :
    check xs payload = true :=
  check_iff.mpr (fun n mem eq => (miss n mem eq).elim)

theorem permutation (perm : xs.Perm ys) (payload : Payload) : check xs payload = check ys payload := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,perm.mem_iff]

theorem wrapped (valid : GoodArray p x) :
    (Wire.header memos ++ serialized p (children x) ++ Codec.field 15 1).length ≤ 1026 := by
  obtain ⟨_,_,rfl,_,size,_⟩ := valid
  simp only [headers.1,headers.2.2.2.2.2.2,List.length_append,List.length_cons,List.length_nil,children]
  omega

theorem summand {α : Type} {as : List α} {a : α} (mem : a ∈ as) (n : α → Nat) :
    n a ≤ (as.map n).sum := by
  induction as with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|tail
    · omega
    have := ih tail
    omega

theorem object_count (valid : GoodArray p x) : (children x).length ≤ 512 := by
  obtain ⟨_,cs,rfl,_,size,ok⟩ := valid
  rw [serialized_size ok] at size
  have lower (ys : List Node) : 2 * ys.length ≤ cost p ys := by
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons y ys ih =>
      simp only [cost,List.map_cons,List.sum_cons,objectCost,List.length_cons] at ih ⊢
      omega
  have := lower cs
  rw [children]
  omega

theorem one_field_limit (n : Nat) :
    2 + (1 + (Codec.vl n).length + n) ≤ 1024 ↔ n ≤ 1019 := by
  unfold Codec.vl
  (repeat' split) <;> simp <;> omega

theorem payload_size (valid : GoodArray p x)
    (entry : y ∈ children x) (item : z ∈ children y) : (bytes p z).length ≤ 1019 := by
  obtain ⟨_,cs,rfl,_,size,ok⟩ := valid
  rw [children] at entry
  rw [serialized_size ok] at size
  have outer := summand entry (objectCost p)
  have inner := summand item (fieldCost p)
  apply (one_field_limit _).mp
  unfold cost at size
  rw [objectCost] at outer
  rw [fieldCost] at inner
  omega

theorem field_valid (valid : GoodArray p x)
    (entry : y ∈ children x) (item : z ∈ children y) : GoodField p z := by
  obtain ⟨_,_,rfl,_,_,ok⟩ := valid
  obtain ⟨_,_,rfl,_,fields⟩ := ok y entry
  exact fields z item

theorem name_encodable (valid : Name c) : Catalog.encodable c = true := by
  rcases valid with rfl|rfl|rfl <;> decide

def parseField (xs : List Nat) : Option (Nat × List Nat × List Nat) := do
  let (code,rest) ← Wire.readHeader xs
  let (n,tail) ← Codec.readVL rest
  if n ≤ tail.length then some (code,tail.take n,tail.drop n) else none

theorem field_roundtrip (valid : GoodArray p x) (entry : y ∈ children x)
    (item : z ∈ children y) (tail : List Nat) :
    parseField (fieldBytes p z ++ tail) = some ((top z).code,bytes p z,tail) := by
  have limit := payload_size valid entry item
  have fit : Catalog.encodable (top z).code = true := by
    obtain ⟨_,_,rfl,ok,_⟩ := field_valid valid entry item
    exact name_encodable ok
  rw [parseField,fieldBytes,List.append_assoc,List.append_assoc,Wire.header_roundtrip fit]
  simp only [Option.bind_eq_bind,Option.some_bind,Codec.vl_roundtrip _ (show
    (bytes p z).length ≤ 918744 by omega)]
  simp

theorem single_limit (item : GoodField p z) (hf : f.code = memo) :
    (serialized p [.object f [z]]).length ≤ 1024 ↔ (bytes p z).length ≤ 1019 := by
  have valid : GoodObject p (.object f [z]) := ⟨f,[z],rfl,hf,by simpa using item⟩
  simpa [serialized,object_size valid,objectCost,children,fieldCost] using
    (one_field_limit (bytes p z).length)

theorem data_unrestricted (hf : f.code = dataCode) (payload : p f = some bs)
    (octets : ∀ b ∈ bs, b < 256) : GoodField p (.scalar f) :=
  ⟨f,bs,rfl,Or.inr (Or.inl hf),payload,octets,fun h => (h hf).elim⟩

theorem single_data (a b f : Field) (ha : a.code = memos) (hb : b.code = memo)
    (hf : f.code = dataCode) (payload : p f = some bs)
    (octets : ∀ d ∈ bs, d < 256) :
    check [.array a [.object b [.scalar f]]] p = true ↔ bs.length ≤ 1019 := by
  have valid := data_unrestricted hf payload octets
  have one := single_limit valid hb
  simp only [bytes,top,payload,Option.getD_some] at one
  rw [check_iff]
  constructor
  · intro ok
    obtain ⟨_,_,same,_,size,_⟩ := ok _ List.mem_cons_self ha
    cases same
    exact one.mp size
  intro len n mem _
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨_,_,rfl,ha,one.mpr len,?_⟩
  intro y entry
  obtain rfl := List.mem_singleton.mp entry
  exact ⟨b,[.scalar f],rfl,hb,by simpa using valid⟩

theorem field_visit (good : GoodField p x) : Nested.visit x = true := by
  obtain ⟨f,_,rfl,legal,_⟩ := good
  rw [Nested.visit_iff,Nested.Local]
  refine ⟨?_,fun _ mem => (List.not_mem_nil mem).elim⟩
  rcases legal with h|h|h <;> rw [h] <;> decide

theorem object_visit (good : GoodObject p x)
    (nd : (((children x).map top).map Field.code).Nodup) : Nested.visit x = true := by
  obtain ⟨f,cs,rfl,eq,all⟩ := good
  rw [Nested.visit_iff,Nested.Local,eq]
  refine ⟨⟨by decide,nd,?_⟩,fun y hy => field_visit (all y hy)⟩
  intro schema mem
  have absent : memo ∉ InnerTable.definitions.map Prod.fst := by decide
  exact (absent (List.mem_map_of_mem mem)).elim

theorem array_visit (good : GoodArray p x)
    (nd : ∀ y ∈ children x, (((children y).map top).map Field.code).Nodup) :
    Nested.visit x = true := by
  obtain ⟨f,cs,rfl,eq,_,all⟩ := good
  rw [Nested.visit_iff,Nested.Local,eq]
  refine ⟨⟨by decide,?_⟩,fun y hy => object_visit (all y hy) (nd y hy)⟩
  intro child mem
  obtain ⟨g,body,rfl,tag,_⟩ := all child mem
  refine ⟨g,body,rfl,?_⟩
  intro target link
  have exactTag : InnerTable.elements.all
      (fun pair => pair.1 != memos || pair.2 == memo) = true := by decide
  have same := List.all_eq_true.mp exactTag _ link
  have agreed : target = memo := by simpa using same
  exact tag.trans agreed.symm

theorem optional_memos {format : Registry.Format} (mem : format ∈ FormatCheck.table true) :
    ∃ s ∈ format.fields, s.code = memos ∧ s.style = .optional := by
  have all : Registry.transactions.all
      (fun f => f.fields.any (fun s => decide (s.code = memos ∧ s.style = .optional))) = true :=
    by decide
  simpa only [List.any_eq_true,decide_eq_true_eq] using List.all_eq_true.mp all format mem

theorem one_array {kind : Nat} {slots : List Slot}
    (valid : Nested.check true kind xs = some slots) :
    (xs.filter (fun n => (top n).code == memos)).length ≤ 1 := by
  obtain ⟨_,format,mem,eq,ok,layout⟩ := Nested.check_iff.mp valid
  have hit := FormatCheck.accepts_iff.mpr ⟨format,mem,eq,ok,layout⟩
  obtain ⟨_,_,_,_,_,bound⟩ := FormatCheck.required_once hit
  have lim := bound memos (by decide)
  simpa only [rows,List.filter_map,List.length_map,Function.comp_def] using lim

theorem check_single {kind : Nat} {slots : List Slot} (valid : Nested.check true kind xs = some slots)
    (present : x ∈ xs) (code : (top x).code = memos) : check xs p = true ↔ GoodArray p x := by
  rw [check_iff]
  refine ⟨fun all => all x present code,?_⟩
  intro good y hy tag
  have h : x ∈ xs.filter (fun n => (top n).code == memos) :=
    List.mem_filter.mpr ⟨present,beq_iff_eq.mpr code⟩
  have j : y ∈ xs.filter (fun n => (top n).code == memos) :=
    List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr tag⟩
  have size := one_array valid
  have pos := List.length_pos_of_mem h
  obtain ⟨z,only⟩ := List.length_eq_one_iff.mp (Nat.le_antisymm size pos)
  rw [only,List.mem_singleton] at h j
  rw [j,← h]
  exact good

def hexDigit (n : Nat) := if n < 10 then 48 + n else 55 + n

def asHex : List Nat → List Nat
  | [] => []
  | b :: rest => hexDigit (b/16) :: hexDigit (b%16) :: asHex rest

def digit (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

def pairs : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest => do
    let a ← digit hi
    let b ← digit lo
    let tail ← pairs rest
    some (((a <<< 4) ||| b) :: tail)

def unhex (xs : List Nat) : Option (List Nat) :=
  if xs.length % 2 == 1 then
    match xs with
    | [] => none
    | x :: tail => do
      let b ← digit x
      let bs ← pairs tail
      some (b :: bs)
  else pairs xs

theorem hex_length (bs : List Nat) : (asHex bs).length = bs.length * 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [asHex,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem digit_roundtrip (bound : b < 16) : digit (hexDigit b) = some b := by
  unfold digit hexDigit
  (repeat' split) <;> simp <;> omega

set_option maxRecDepth 5000 in
theorem nibble_join (bound : b < 256) : ((b / 16) <<< 4 ||| (b % 16)) = b := by
  have all : (List.range 256).all (fun x => ((x / 16) <<< 4 ||| (x % 16)) == x) = true := by decide
  exact eq_of_beq (List.all_eq_true.mp all _ (List.mem_range.mpr bound))

theorem pairs_roundtrip {bs : List Nat} (octets : ∀ d ∈ bs, d < 256) :
    pairs (asHex bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have bound := octets b List.mem_cons_self
    have tail := ih (fun d hd => octets d (List.mem_cons_of_mem _ hd))
    rw [asHex,pairs,digit_roundtrip (show b/16 < 16 by omega)]
    simp only [Option.bind_eq_bind,Option.some_bind,digit_roundtrip (Nat.mod_lt b (by decide : 16 > 0)),
      tail,nibble_join bound]

theorem hex_roundtrip {bs : List Nat} (octets : ∀ d ∈ bs, d < 256) :
    unhex (asHex bs) = some bs := by
  have even : (asHex bs).length % 2 = 0 := by rw [hex_length]; omega
  simp [unhex,even,pairs_roundtrip octets]

theorem check_blobs (raw : Field → List Nat) (octets : ∀ f, ∀ d ∈ raw f, d < 256) :
    check xs (fun f => unhex (asHex (raw f))) = check xs (fun f => some (raw f)) := by
  exact congrArg (check xs) (funext fun f => hex_roundtrip (octets f))

theorem sample_alphabet :
    allowed 37 = true ∧ allowed 126 = true ∧ allowed 32 = false ∧
    allowed 92 = false ∧ allowed 128 = false ∧ allowed 255 = false := by decide

theorem sample_fields :
    checkField (fun _ => some [0,32,128,255]) (.scalar ⟨dataCode,false,0⟩) = true ∧
    checkField (fun _ => some [0,32,128,255]) (.scalar ⟨typeCode,false,0⟩) = false ∧
    checkField (fun _ => some [116,101,120,116,47,112,108,97,105,110])
      (.scalar ⟨formatCode,false,0⟩) = true ∧
    checkField (fun _ => none) (.scalar ⟨dataCode,false,0⟩) = false := by decide

theorem empty_cases (payload : Payload) :
    check [] payload = true ∧
    check [.array ⟨memos,false,0⟩ []] payload = true ∧
    check [.array ⟨memos,false,0⟩ [.object ⟨memo,false,0⟩ []]] payload = true :=
  ⟨rfl,rfl,rfl⟩

end XRPL.Memo

#print axioms XRPL.Memo.check_iff
#print axioms XRPL.Memo.payload_size
#print axioms XRPL.Memo.single_data
#print axioms XRPL.Memo.field_roundtrip
#print axioms XRPL.Memo.hex_roundtrip
