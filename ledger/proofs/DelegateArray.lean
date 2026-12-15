import CredRecord

/-! Canonical Permissions STArray and bounded, suffix-preserving reader. -/
namespace XRPL.DelegateArray
open OracleWire (Bytes word readWord read_word expect expect_hit)
open PaymentPacket (Reader bindR)

def item (v : Nat) := word [0xef,0x20,52] 4 v ++ [0xe1]

def readItem : Reader Nat :=
  bindR (readWord [0xef,0x20,52] 4) fun v => expect [0xe1] (fun t => some (v,t))

theorem item_ok {v : Nat} (bounded : v < 256^4) (t : Bytes) :
    readItem (item v ++ t) = some (v,t) := by
  simp only [item,readItem,List.append_assoc,bindR,read_word bounded,expect_hit]

def content : List Nat → Bytes
  | [] => [0xf1]
  | v :: xs => item v ++ content xs

def series (xs : List Nat) := [0xf0,29] ++ content xs

def readContent : Nat → Reader (List Nat)
  | 0 => expect [0xf1] (fun t => some ([],t))
  | n+1 => fun bs =>
    if bs.head? = some 0xf1 then some ([],bs.drop 1)
    else bindR readItem (fun v => bindR (readContent n) (fun xs t => some (v::xs,t))) bs

def readSeries := expect [0xf0,29] (readContent 10)

abbrev Good (xs : List Nat) := xs.length ≤ 10 ∧ ∀ v ∈ xs, v < 256^4

theorem content_ok {n : Nat} {xs : List Nat} (hn : xs.length ≤ n)
    (bounded : ∀ v ∈ xs, v < 256^4) (t : Bytes) :
    readContent n (content xs ++ t) = some (xs,t) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [readContent,content,expect]
  | cons v xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.length_cons,Nat.succ_le_succ_iff] at hn
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp bounded
      have header : (item v ++ (content xs ++ t)).head? ≠ some 0xf1 := by
        change some 0xef ≠ some 0xf1
        decide
      simp only [content,List.append_assoc,readContent,if_neg header,bindR,item_ok first,ih hn rest]

theorem series_ok {xs : List Nat} (h : Good xs) (t : Bytes) :
    readSeries (series xs ++ t) = some (xs,t) := by
  rw [series,List.append_assoc,readSeries,expect_hit,content_ok h.1 h.2]

theorem series_prefix {xs ys : List Nat} {s t : Bytes} (hx : Good xs) (hy : Good ys)
    (same : series xs ++ s = series ys ++ t) : xs = ys ∧ s = t := by
  have h := series_ok hx s
  rw [same,series_ok hy] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem item_length (v : Nat) : (item v).length = 8 := by
  simp [item,word,NativeWire.putBE_length]

theorem content_length (xs : List Nat) : (content xs).length = 8*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [content,List.length_append,List.length_cons,item_length,ih]
    omega

theorem series_length (xs : List Nat) : (series xs).length = 3+8*xs.length := by
  simp only [series,List.length_append,List.length_cons,List.length_nil,content_length]
  omega

theorem series_bytes (xs : List Nat) : ∀ b ∈ series xs, b < 256 := by
  have h : ∀ b ∈ content xs, b < 256 := by
    induction xs with
    | nil => decide
    | cons v xs ih =>
      simp only [content,item,word,List.append_assoc,List.forall_mem_append]
      exact ⟨by decide,NativeWire.putBE_bytes _ _,by decide,ih⟩
  rw [series,List.forall_mem_append]
  exact ⟨by decide,h⟩

theorem headers :
    Codec.field 15 29 = [0xf0,29] ∧ Codec.field 14 15 ++ Codec.field 2 52 = [0xef,0x20,52] ∧
    Codec.field 14 1 = [0xe1] ∧ Codec.field 15 1 = [0xf1] := by decide

def decode := OracleWire.complete readSeries series Good

theorem decode_iff {bs : Bytes} {xs : List Nat} :
    decode bs = some xs ↔ Good xs ∧ bs = series xs :=
  OracleWire.complete_iff series_ok bs xs


end XRPL.DelegateArray
