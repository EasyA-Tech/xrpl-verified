import OfferCancel
import OracleWire

/-! The terminal optional AdditionalBooks array of Book objects.
    Its presence is distinct from a present empty array. -/
namespace XRPL.OfferAdditional
open OfferCancel (Book)
open OracleWire (Bytes word readWord read_word expect expect_hit)
open PaymentPacket (Reader bindR)
open NativeWire (putBE putBE_bytes)

abbrev Fits (b : Book) := b.page < 256^8 ∧ b.directory < 256^32
abbrev Valid (books : Option (List Book)) := ∀ b ∈ books.getD [], Fits b

def item (b : Book) : Bytes :=
  word [0xe0,36,0x33] 8 b.page ++ word [0x50,16] 32 b.directory ++ [0xe1]

def readItem : Reader Book :=
  bindR (readWord [0xe0,36,0x33] 8) fun page =>
  bindR (readWord [0x50,16] 32) fun dir =>
  expect [0xe1] fun t => some (⟨dir,page⟩,t)

def content : List Book → Bytes
  | [] => [0xf1]
  | b::bs => item b ++ content bs

def readContent : Nat → Reader (List Book)
  | 0 => expect [0xf1] fun t => some ([],t)
  | n+1 => fun bs =>
    if bs.head? = some 0xf1 then some ([],bs.tail)
    else (bindR readItem fun b =>
      bindR (readContent n) fun more t => some (b::more,t)) bs

def encode : Option (List Book) → Bytes
  | none => []
  | some bs => [0xfd] ++ content bs

def reader : Reader (Option (List Book)) := fun bs =>
  if bs.isEmpty then some (none,[])
  else (expect [0xfd] (readContent bs.length) bs).map (fun v => (some v.1,v.2))

theorem headers :
    Codec.field 15 13 = [0xfd] ∧ Codec.field 14 36 ++ Codec.field 3 3 = [0xe0,36,0x33] ∧
    Codec.field 5 16 = [0x50,16] ∧ Codec.field 14 1 = [0xe1] ∧
    Codec.field 15 1 = [0xf1] := by decide

theorem item_ok {b : Book} (ok : Fits b) (t : Bytes) :
    readItem (item b ++ t) = some (b,t) := by
  simp only [readItem,item,List.append_assoc,bindR,read_word ok.1,read_word ok.2,expect_hit]

theorem content_ok {n : Nat} {xs : List Book} (h : xs.length ≤ n)
    (ok : ∀ b ∈ xs, Fits b) (t : Bytes) :
    readContent n (content xs ++ t) = some (xs,t) := by
  induction xs generalizing n with
  | nil =>
    cases n
    · rw [content,readContent,expect_hit]
    · rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      have good := List.forall_mem_cons.mp ok
      have later : (item b ++ (content bs ++ t)).head? ≠ some 0xf1 := by
        change some 0xe0 ≠ some 0xf1
        decide
      rw [content,List.append_assoc,readContent]
      simp only [if_neg later,bindR,item_ok good.1,ih (n := n) (by omega) good.2]

theorem content_size (xs : List Book) : (content xs).length = 46 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [content,item,word,List.length_append,List.length_cons,List.length_nil,
      NativeWire.putBE_length,ih]
    omega

theorem size (books : Option (List Book)) :
    (encode books).length = if books.isSome then 46 * (books.getD []).length + 2 else 0 := by
  cases books <;> simp [encode,content_size]

theorem roundtrip {bs : Option (List Book)} (ok : Valid bs) :
    reader (encode bs) = some (bs,[]) := by
  cases bs with
  | none => rfl
  | some xs =>
    have bound : xs.length ≤ (encode (some xs)).length := by
      simp [encode,content_size]
      omega
    have read := content_ok bound ok []
    rw [List.append_nil] at read
    rw [reader,if_neg (by simp [encode] : (encode (some xs)).isEmpty ≠ true)]
    rw [encode,expect_hit]
    exact congrArg (Option.map (fun v => (some v.1,v.2))) read

theorem item_bytes (b : Book) : ∀ v ∈ item b, v < 256 := by
  simp only [item,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,putBE_bytes _ _,by decide,putBE_bytes _ _,by decide⟩

theorem bytes (bs : Option (List Book)) : ∀ v ∈ encode bs, v < 256 := by
  cases bs with
  | none => simp [encode]
  | some xs =>
    rw [encode,List.forall_mem_append]
    refine ⟨by decide,?_⟩
    induction xs with
    | nil => decide
    | cons b bs ih =>
      rw [content,List.forall_mem_append]
      exact ⟨item_bytes b,ih⟩

theorem sponsor_after (bs : Option (List Book)) :
    (encode bs).take [0x80,27,20].length ≠ [0x80,27,20] := by
  intro h
  have eq := congrArg List.head? h
  cases bs with
  | none =>
    change none = some 0x80 at eq
    contradiction
  | some xs =>
    change some 0xfd = some 0x80 at eq
    contradiction

end XRPL.OfferAdditional
