import CredRecord
import CredDomain

/-! AcceptedCredentials with its enclosing STArray and inner STObjects. -/
namespace XRPL.CredArray
open OracleWire (Bytes word readWord read_word expect expect_hit)
open DomainCredentials (Credential Rules)
open PaymentPacket (Reader bindR)
open OracleRecord (metadata readMeta read_meta)

abbrev good (c : Credential) := 0 < c.2.length ∧ c.2.length ≤ 64

def item (c : Credential) :=
  [0xe0,33] ++ metadata 31 (c.2.map Fin.val) ++ word [0x84,20] 20 c.1.val ++ [0xe1]

def pack (n : Nat) : Fin (2^160) := ⟨n%2^160, Nat.mod_lt _ (by decide)⟩
def byte (n : Nat) : Fin 256 := ⟨n%256, Nat.mod_lt _ (by decide)⟩

def readItem : Reader Credential :=
  expect [0xe0,33] <| bindR (readMeta 31) fun xs =>
  bindR (readWord [0x84,20] 20) fun issuer =>
  expect [0xe1] (fun t => some ((pack issuer, xs.map byte),t))

theorem pack_val (a : Fin (2^160)) : pack a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem bytes_back (xs : List (Fin 256)) : (xs.map Fin.val).map byte = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have h : byte b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    simp only [List.map_cons, h, ih]

theorem type_ok {c : Credential} (v : good c) : CredRecord.TypeOK (c.2.map Fin.val) := by
  rw [CredRecord.TypeOK,List.length_map]
  refine ⟨v.1,v.2,?_⟩
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  exact x.isLt

theorem item_ok {c : Credential} (v : good c) (t : Bytes) :
    readItem (item c ++ t) = some (c,t) := by
  simp only [item,List.append_assoc,readItem,expect_hit,bindR,
    read_meta (CredRecord.type_vl (type_ok v)),read_word (show c.1.val < 256^20 from c.1.isLt),
    pack_val,bytes_back]

def content : List Credential → Bytes
  | [] => [0xf1]
  | e :: xs => item e ++ content xs

def series (xs : List Credential) := [0xf0,28] ++ content xs

def readContent : Nat → Reader (List Credential)
  | 0 => expect [0xf1] (fun t => some ([],t))
  | n+1 => fun bs =>
    if bs.head? = some 0xf1 then some ([],bs.drop 1)
    else bindR readItem (fun e => bindR (readContent n) (fun xs t => some (e::xs,t))) bs

def readSeries := expect [0xf0,28] (readContent 10)

abbrev Good (xs : List Credential) := xs.length ≤ 10 ∧ ∀ e ∈ xs, good e

theorem content_ok {n : Nat} {xs : List Credential} (hn : xs.length ≤ n)
    (hg : ∀ e ∈ xs, good e) (t : Bytes) :
    readContent n (content xs ++ t) = some (xs,t) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [readContent,content,expect]
  | cons e xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.length_cons, Nat.succ_le_succ_iff] at hn
      have hi := ih hn (fun e h => hg e (List.mem_cons_of_mem _ h))
      have noEnd : (item e ++ (content xs ++ t)).head? ≠ some 0xf1 := by
        change some 0xe0 ≠ some 0xf1
        decide
      simp only [content,List.append_assoc,readContent,if_neg noEnd]
      simp only [bindR,item_ok (hg e (by simp)),hi]

theorem series_ok {xs : List Credential} (h : Good xs) (t : Bytes) :
    readSeries (series xs ++ t) = some (xs,t) := by
  rw [series,List.append_assoc,readSeries,expect_hit,content_ok h.1 h.2]

theorem series_prefix {xs ys : List Credential} {s t : Bytes} (hx : Good xs) (hy : Good ys)
    (same : series xs ++ s = series ys ++ t) : xs = ys ∧ s = t := by
  have a := series_ok hx s
  rw [same,series_ok hy] at a
  exact Prod.mk.inj (Option.some.inj a.symm)

theorem series_injective {xs ys : List Credential} (hx : Good xs) (hy : Good ys)
    (same : series xs = series ys) : xs = ys :=
  (series_prefix hx hy (congrArg (· ++ []) same)).1

theorem item_size {e : Credential} (v : good e) : (item e).length = 28 + e.2.length := by
  simp only [item,word,List.length_append,List.length_cons,List.length_nil,
    CredRecord.kind_size (type_ok v),List.length_map,NativeWire.putBE_length]
  omega

theorem content_bounds {xs : Rules} (h : ∀ e ∈ xs, good e) :
    1 + 29*xs.length ≤ (content xs).length ∧ (content xs).length ≤ 1 + 92*xs.length := by
  induction xs with
  | nil => simp [content]
  | cons e xs ih =>
    have v := h e (by simp)
    have := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [content,List.length_append,List.length_cons,item_size v]
    unfold good at v
    omega

theorem series_bounds {xs : Rules} (h : Good xs) :
    3 + 29*xs.length ≤ (series xs).length ∧ (series xs).length ≤ 923 := by
  have := content_bounds h.2
  have := h.1
  simp only [series,List.length_append,List.length_cons,List.length_nil]
  omega

theorem headers :
    Codec.field 15 28 = [0xf0,28] ∧ Codec.field 14 33 = [0xe0,33] ∧
    Codec.field 14 1 = [0xe1] ∧ Codec.field 15 1 = [0xf1] := by decide

def decode := OracleWire.complete readSeries series Good

theorem decode_iff (bs : Bytes) (xs : Rules) :
    decode bs = some xs ↔ Good xs ∧ bs = series xs :=
  OracleWire.complete_iff series_ok bs xs

theorem item_bytes {e : Credential} (v : good e) : ∀ b ∈ item e, b < 256 := by
  simp only [item,word,List.append_assoc,List.forall_mem_append]
  exact ⟨by decide,OracleRecord.meta_bytes (by decide) (CredRecord.type_vl (type_ok v)),
    by decide, NativeWire.putBE_bytes _ _, by decide⟩

theorem series_bytes {xs : Rules} (v : Good xs) : ∀ b ∈ series xs, b < 256 := by
  have h (xs : Rules) (ok : ∀ e ∈ xs, good e) : ∀ b ∈ content xs, b < 256 := by
    induction xs with
    | nil => simp [content]
    | cons e xs ih =>
      rw [content,List.forall_mem_append]
      exact ⟨item_bytes (ok e (by simp)),ih (fun e he => ok e (List.mem_cons_of_mem _ he))⟩
  rw [series,List.forall_mem_append]
  exact ⟨by decide,h xs v.2⟩

end XRPL.CredArray
