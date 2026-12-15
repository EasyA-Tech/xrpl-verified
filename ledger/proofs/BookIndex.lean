import TreeUpdate

/-! Domain and issue-aware book preimages, plus the big-endian quality
    getter and replacement operation on full 32-byte directory keys. -/
namespace XRPL.BookIndex
open SHAMap (Key Blob Hash)
open RootCodec (word readWord)

abbrev Rate := BitVec 64

def first24 (k : Key) := (List.ofFn k).take 24

def quality (k : Key) : Rate :=
  BitVec.ofNat 64 (readWord 8 ((List.ofFn k).drop 24))

def keyOf (bs : Blob) (len : bs.length = 32) : Key :=
  fun i => bs[i.val]'(by rw [len]; exact i.isLt)

def replace (k : Key) (q : Rate) : Key :=
  keyOf (first24 k ++ (word 8 q.toNat).toList) (by simp [first24])

theorem keyOf_bytes (bs : Blob) (len : bs.length = 32) :
    List.ofFn (keyOf bs len) = bs := by
  apply List.ext_getElem (by simp [len])
  intro i lo hi
  rw [List.getElem_ofFn]
  rfl

theorem replace_bytes (k : Key) (q : Rate) :
    List.ofFn (replace k q) = first24 k ++ (word 8 q.toNat).toList :=
  keyOf_bytes _ _

theorem keep_prefix (k : Key) (q : Rate) : first24 (replace k q) = first24 k := by
  have len : 24 = (first24 k).length := by simp [first24]
  unfold first24
  rw [replace_bytes,len,List.take_left]
  exact (congrArg (fun n => (List.ofFn k).take n) len)

theorem quality_replace (k : Key) (q : Rate) : quality (replace k q) = q := by
  have len : 24 = (first24 k).length := by simp [first24]
  have read : readWord 8 (word 8 q.toNat).toList = q.toNat := by
    simpa using RootCodec.read_word 8 q.toNat q.isLt []
  rw [quality,replace_bytes,len,List.drop_left,read]
  simp

theorem replace_iff {x y : Key} {a b : Rate} :
    replace x a = replace y b ↔ first24 x = first24 y ∧ a = b := by
  constructor
  · intro h
    exact ⟨by simpa only [keep_prefix] using congrArg first24 h,
      by simpa only [quality_replace] using congrArg quality h⟩
  rintro ⟨h,rfl⟩
  apply SHAMap.ofFn_unique
  rw [replace_bytes,replace_bytes,h]

theorem overwrite (k : Key) (p q : Rate) : replace (replace k p) q = replace k q :=
  replace_iff.mpr ⟨keep_prefix k p,rfl⟩

theorem word_exists (n : Nat) (bs : Blob) (size : bs.length = n) :
    ∃ v, v < 256^n ∧ bs = (word n v).toList := by
  induction n generalizing bs with
  | zero =>
    have z := List.length_eq_zero_iff.mp size
    exact ⟨0,by decide,by simp [z,RootCodec.word_bytes,NativeWire.putBE,TxMap.bytes]⟩
  | succ n ih =>
    obtain ⟨x,bound,pre⟩ := ih (bs.take n) (by simp [size])
    have len : (bs.drop n).length = 1 := by simp [size]; omega
    obtain ⟨b,tail⟩ := List.length_eq_one_iff.mp len
    refine ⟨x*256+b.val,by rw [Nat.pow_succ]; omega,?_⟩
    have eq := List.take_append_drop n bs
    rw [pre,tail] at eq
    rw [← eq,RootCodec.word_bytes,RootCodec.word_bytes,NativeWire.putBE]
    rw [show (x*256+b.val)/256 = x by omega,show (x*256+b.val)%256 = b.val by omega]
    simp [TxMap.bytes]
    exact Fin.ext (Nat.mod_eq_of_lt b.isLt).symm

theorem quality_bytes (k : Key) :
    (word 8 (quality k).toNat).toList = (List.ofFn k).drop 24 := by
  obtain ⟨v,h,eq⟩ := word_exists 8 ((List.ofFn k).drop 24) (by simp)
  have read : readWord 8 (word 8 v).toList = v := by
    simpa using RootCodec.read_word 8 v h []
  rw [quality,eq,read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem replace_original (k : Key) : replace k (quality k) = k := by
  apply SHAMap.ofFn_unique
  rw [replace_bytes,quality_bytes,first24,List.take_append_drop]

theorem unique_key {x y : Key} : x = y ↔ first24 x = first24 y ∧ quality x = quality y := by
  simpa only [replace_original] using
    (replace_iff (x := x) (y := y) (a := quality x) (b := quality y))

abbrev UnitID := Fin 20 → Fin 256
abbrev TokenID := Fin 24 → Fin 256

inductive Asset where
  | issue (currency issuer : UnitID)
  | mpt (id : TokenID)

def payload : Asset → Asset → Blob
  | .issue c a, .issue d b => List.ofFn c ++ List.ofFn d ++ List.ofFn a ++ List.ofFn b
  | .issue c a, .mpt y => 1 :: (List.ofFn c ++ List.ofFn y ++ List.ofFn a)
  | .mpt x, .issue d b => 2 :: (List.ofFn x ++ List.ofFn d ++ List.ofFn b)
  | .mpt x, .mpt y => 3 :: (List.ofFn x ++ List.ofFn y)

def ending : Option Key → Blob
  | none => []
  | some k => List.ofFn k

def input (a b : Asset) (domain : Option Key) : Blob :=
  0 :: 66 :: (payload a b ++ ending domain)

def base (h : Hash) (a b : Asset) (domain : Option Key) :=
  replace (h (input a b domain)) 0

def directory (h : Hash) (a b : Asset) (domain : Option Key) (rate : Rate) :=
  replace (base h a b domain) rate

theorem directory_quality (h : Hash) (a b : Asset) (domain : Option Key) (rate : Rate) :
    quality (directory h a b domain rate) = rate := quality_replace _ _

theorem base_quality (h : Hash) (a b : Asset) (domain : Option Key) :
    quality (base h a b domain) = 0 := quality_replace _ _

theorem payload_sizes (a b : Asset) :
    (payload a b).length = 80 ∨ (payload a b).length = 65 ∨ (payload a b).length = 49 := by
  cases a <;> cases b <;> simp [payload]

theorem ending_sizes (d : Option Key) : (ending d).length = 0 ∨ (ending d).length = 32 := by
  cases d <;> simp [ending]

theorem fn_eq {n : Nat} {x y : Fin n → Fin 256} :
    List.ofFn x = List.ofFn y ↔ x = y :=
  ⟨SHAMap.ofFn_unique,congrArg List.ofFn⟩

theorem chunk_eq {n : Nat} {x y : Fin n → Fin 256} {u v : Blob} :
    List.ofFn x ++ u = List.ofFn y ++ v ↔ x = y ∧ u = v := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := List.append_inj h (by simp)
    exact ⟨SHAMap.ofFn_unique a,b⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem payload_injective {a b c d : Asset} (eq : payload a b = payload c d) :
    a = c ∧ b = d := by
  have len := congrArg List.length eq
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [payload] at len <;>
    simp only [payload,List.append_assoc,List.cons.injEq,chunk_eq,fn_eq] at eq <;>
    simp only [Asset.issue.injEq,Asset.mpt.injEq,and_assoc,and_left_comm,and_comm,true_and,
      and_true] at eq ⊢ <;> first | exact eq | omega

theorem ending_injective {d e : Option Key} (eq : ending d = ending e) : d = e := by
  have len := congrArg List.length eq
  cases d <;> cases e <;> simp [ending] at len ⊢
  exact SHAMap.ofFn_unique eq

theorem input_injective {a b c d : Asset} {x y : Option Key} (eq : input a b x = input c d y) :
    a = c ∧ b = d ∧ x = y := by
  simp only [input,List.cons.injEq,true_and] at eq
  have lens := congrArg List.length eq
  rw [List.length_append,List.length_append] at lens
  have s := payload_sizes a b
  have t := payload_sizes c d
  have m := ending_sizes x
  have n := ending_sizes y
  obtain ⟨e,f⟩ := List.append_inj eq (by omega)
  obtain ⟨g,h⟩ := payload_injective e
  exact ⟨g,h,ending_injective f⟩

theorem directory_iff {h : Hash} {a b c d : Asset} {x y : Option Key} {p q : Rate} :
    directory h a b x p = directory h c d y q ↔
    first24 (h (input a b x)) = first24 (h (input c d y)) ∧ p = q := by
  simp only [directory,base,overwrite,replace_iff]

end XRPL.BookIndex
