import OracleWire
import DirectoryChain

/-! sfIndexes is an ordered VECTOR256 with a byte-count VL prefix. -/
namespace XRPL.DirectoryIndexes
open NativeWire (putBE getBE putBE_bytes getBE_roundtrip)
open OracleWire (Bytes expect expect_hit)
open PaymentPacket (Reader bindR)

abbrev Valid (xs : List Nat) := xs.length ≤ 32 ∧ ∀ x ∈ xs, x < 256^32

def payload : List Nat → Bytes
  | [] => []
  | x::xs => putBE 32 x ++ payload xs

def readWords : Nat → Reader (List Nat)
  | 0 => fun bs => some ([],bs)
  | n+1 => bindR (getBE 32) fun x =>
    bindR (readWords n) fun xs t => some (x::xs,t)

def encode (xs : List Nat) : Bytes :=
  [0x01,19] ++ (Codec.vl (32 * xs.length) ++ payload xs)

def reader : Reader (List Nat) :=
  expect [0x01,19] (bindR Codec.readVL fun n =>
    if n ≤ 1024 ∧ n % 32 = 0 then readWords (n / 32) else fun _ => none)

theorem header : Codec.field 19 1 = [0x01,19] := by decide

theorem size_payload (xs : List Nat) : (payload xs).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [payload,List.length_append,NativeWire.putBE_length,ih,List.length_cons]
    omega

theorem words {xs : List Nat} (v : ∀ x ∈ xs, x < 256^32) (t : Bytes) :
    readWords xs.length (payload xs ++ t) = some (xs,t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,b⟩ := List.forall_mem_cons.mp v
    simp only [readWords,payload,List.length_cons,List.append_assoc,bindR,
      getBE_roundtrip _ _ h,ih b]

theorem roundtrip {xs : List Nat} (v : Valid xs) (t : Bytes) :
    reader (encode xs ++ t) = some (xs,t) := by
  have h : 32 * xs.length ≤ 1024 := by have := v.1; omega
  have m : 32 * xs.length % 32 = 0 := by omega
  have d : 32 * xs.length / 32 = xs.length := by omega
  simp only [encode,reader,List.append_assoc,expect_hit,bindR,
    Codec.vl_roundtrip (32 * xs.length) (by omega),if_pos (And.intro h m),d,words v.2]

def decode := OracleWire.complete reader encode Valid

theorem decode_iff {xs : List Nat} {bs : Bytes} :
    decode bs = some xs ↔ Valid xs ∧ bs = encode xs :=
  OracleWire.complete_iff roundtrip bs xs

theorem unique {xs ys : List Nat} {t u : Bytes} (a : Valid xs) (b : Valid ys)
    (same : encode xs ++ t = encode ys ++ u) : xs = ys ∧ t = u := by
  have h := roundtrip a t
  rw [same,roundtrip b] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem bytes (xs : List Nat) : ∀ b ∈ encode xs, b < 256 := by
  rw [encode,List.forall_mem_append,List.forall_mem_append]
  refine ⟨by decide,?_,?_⟩
  · by_cases h : 32 * xs.length ≤ 918744
    · exact (Codec.vl_wellformed _ h).1
    have low : ¬ 32 * xs.length ≤ 192 := by omega
    have mid : ¬ 32 * xs.length ≤ 12480 := by omega
    simp [Codec.vl,h,low,mid]
  · induction xs with
    | nil => simp [payload]
    | cons x xs ih =>
      rw [payload,List.forall_mem_append]
      exact ⟨putBE_bytes _ _,ih⟩

theorem size {xs : List Nat} (v : Valid xs) :
    (encode xs).length = 32 * xs.length + (if xs.length ≤ 6 then 3 else 4) := by
  have := v.1
  simp only [encode,List.length_append,List.length_cons,List.length_nil,size_payload,Codec.vl]
  split
  · rw [if_pos (by omega : xs.length ≤ 6)]
    simp
    omega
  · rw [if_pos (by omega : 32 * xs.length ≤ 12480),if_neg (by omega : ¬xs.length ≤ 6)]
    simp
    omega

theorem capacity {s : DirectoryChain.State} (ok : DirectoryChain.Valid s) (i : Nat)
    (width : ∀ x ∈ s.indexes i, x < 256^32) :
    Valid (s.indexes i) ∧ (encode (s.indexes i)).length ≤ 1028 := by
  have h : Valid (s.indexes i) := ⟨(ok.capacity i).2,width⟩
  refine ⟨h,?_⟩
  rw [size h]
  have := h.1
  split <;> omega

theorem lookup {xs : List Nat} (v : Valid xs) (n : Nat) :
    (decode (encode xs)).map (·[n]?) = some xs[n]? := by
  rw [decode_iff.mpr ⟨v,rfl⟩]
  rfl

end XRPL.DirectoryIndexes
