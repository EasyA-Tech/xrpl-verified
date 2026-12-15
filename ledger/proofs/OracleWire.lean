import OracleCheck
import PaymentPacket

/-! PriceData objects and the complete PriceDataSeries field. The natural
    numbers in a byte list are bounded on the domain of the encoder. -/
namespace XRPL.OracleWire

open OracleSeries (Entry)
open NativeWire (putBE getBE getBE_roundtrip)
open PaymentPacket (Reader bindR)
abbrev Bytes := List Nat

def expect {α : Type} (tag : Bytes) (p : Reader α) : Reader α :=
  fun bs => if bs.take tag.length = tag then p (bs.drop tag.length) else none

theorem expect_hit {α : Type} (tag : Bytes) (p : Reader α) (bs : Bytes) :
    expect tag p (tag ++ bs) = p bs := by simp [expect]

def optional {α : Type} (first : Nat) (p : Reader α) : Reader (Option α) :=
  fun bs => if bs.head? = some first then
    (p bs).map (fun r => (some r.1, r.2)) else some (none,bs)

def word (tag : Bytes) (n v : Nat) := tag ++ putBE n v
def readWord (tag : Bytes) (n : Nat) := expect tag (getBE n)

theorem read_word {tag : Bytes} {n v : Nat} (h : v < 256^n) (tail : Bytes) :
    readWord tag n (word tag n v ++ tail) = some (v,tail) := by
  rw [word,List.append_assoc,readWord,expect_hit,getBE_roundtrip _ _ h]

def price : Option Nat → Bytes
  | none => []
  | some p => word [0x30,23] 8 p

def scale : Option Nat → Bytes
  | none => []
  | some s => word [0x04,16] 1 s

def base (v : Nat) := word [0x01,26] 20 v
def quote (v : Nat) := word [0x02,26] 20 v

def item (e : Entry) : Bytes :=
  [0xe0,32] ++ price e.price ++ scale e.scale ++ base e.base ++ quote e.quote ++ [0xe1]

def readPrice := optional 0x30 (readWord [0x30,23] 8)
def readScale := optional 0x04 (readWord [0x04,16] 1)

def readItem : Reader Entry :=
  expect [0xe0,32] <|
  bindR readPrice fun p =>
  bindR readScale fun s =>
  bindR (readWord [0x01,26] 20) fun b =>
  bindR (readWord [0x02,26] 20) fun q =>
  expect [0xe1] (fun tail => some (⟨b,q,p,s⟩, tail))

abbrev goodPrice (p : Option Nat) := p.getD 0 < 256^8
abbrev goodScale (s : Option Nat) := s.getD 1 ≠ 0 ∧ s.getD 1 < 256
abbrev good (e : Entry) := e.base < 256^20 ∧ e.quote < 256^20 ∧
    goodPrice e.price ∧ goodScale e.scale

theorem price_ok {p : Option Nat} (hp : goodPrice p) (s : Option Nat)
    (b : Nat) (t : Bytes) :
    readPrice (price p ++ scale s ++ base b ++ t) = some (p,scale s ++ base b ++ t) := by
  cases p with
  | none => cases s <;> rfl
  | some p =>
    have h : p < 256^8 := hp
    rw [List.append_assoc,List.append_assoc,price,readPrice,optional,if_pos (by rfl),
      read_word h,List.append_assoc]
    rfl

theorem scale_ok {s : Option Nat} (hs : goodScale s) (b : Nat) (t : Bytes) :
    readScale (scale s ++ (base b ++ t)) = some (s,base b ++ t) := by
  cases s with
  | none => rfl
  | some s =>
    have h : s < 256^1 := hs.2
    rw [scale,readScale,optional,if_pos (by rfl),read_word h]
    rfl

theorem item_ok {e : Entry} (he : good e) (t : Bytes) :
    readItem (item e ++ t) = some (e,t) := by
  obtain ⟨hb,hq,hp,hs⟩ := he
  have hp' := price_ok hp e.scale e.base
  simp only [List.append_assoc] at hp'
  simp only [item,List.append_assoc,readItem,expect_hit,bindR,hp',scale_ok hs]
  rw [base,read_word hb]
  simp only [quote,read_word hq,expect_hit]

def content : List Entry → Bytes
  | [] => [0xf1]
  | e :: xs => item e ++ content xs

def series (xs : List Entry) := [0xf0,24] ++ content xs

def readContent : Nat → Reader (List Entry)
  | 0 => expect [0xf1] (fun t => some ([],t))
  | n+1 => fun bs =>
    if bs.head? = some 0xf1 then some ([],bs.drop 1)
    else bindR readItem (fun e => bindR (readContent n) (fun xs t => some (e::xs,t))) bs

def readSeries := expect [0xf0,24] (readContent 10)

abbrev Good (xs : List Entry) := xs.length ≤ 10 ∧ ∀ e ∈ xs, good e

theorem content_ok {n : Nat} {xs : List Entry} (hn : xs.length ≤ n)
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

theorem series_ok {xs : List Entry} (h : Good xs) (t : Bytes) :
    readSeries (series xs ++ t) = some (xs,t) := by
  rw [series,List.append_assoc,readSeries,expect_hit,content_ok h.1 h.2]

theorem series_prefix {xs ys : List Entry} {s t : Bytes} (hx : Good xs) (hy : Good ys)
    (same : series xs ++ s = series ys ++ t) : xs = ys ∧ s = t := by
  have a := series_ok hx s
  rw [same,series_ok hy] at a
  exact Prod.mk.inj (Option.some.inj a.symm)

theorem series_injective {xs ys : List Entry} (hx : Good xs) (hy : Good ys)
    (same : series xs = series ys) : xs = ys :=
  (series_prefix hx hy (congrArg (· ++ []) same)).1

theorem item_bounds (e : Entry) : 47 ≤ (item e).length ∧ (item e).length ≤ 60 := by
  obtain ⟨b,q,p,s⟩ := e
  cases p <;> cases s <;> simp [item,price,scale,base,quote,word]

theorem content_bounds (xs : List Entry) :
    1 + 47*xs.length ≤ (content xs).length ∧ (content xs).length ≤ 1 + 60*xs.length := by
  induction xs with
  | nil => simp [content]
  | cons e xs ih =>
    have := item_bounds e
    rw [content,List.length_append,List.length_cons]
    omega

theorem series_bounds {xs : List Entry} (h : Good xs) :
    3 + 47*xs.length ≤ (series xs).length ∧ (series xs).length ≤ 603 := by
  have := content_bounds xs
  have := h.1
  simp only [series,List.length_append,List.length_cons,List.length_nil]
  omega

theorem headers :
    Codec.field 15 24 = [0xf0,24] ∧ Codec.field 14 32 = [0xe0,32] ∧
    Codec.field 3 23 = [0x30,23] ∧ Codec.field 16 4 = [4,16] ∧
    Codec.field 26 1 = [1,26] ∧ Codec.field 26 2 = [2,26] ∧
    Codec.field 14 1 = [0xe1] ∧ Codec.field 15 1 = [0xf1] := by decide

theorem item_fields (e : Entry) :
    item e = Codec.field 14 32 ++
      (e.price.map (fun p => Codec.field 3 23 ++ putBE 8 p)).getD [] ++
      (e.scale.map (fun s => Codec.field 16 4 ++ putBE 1 s)).getD [] ++
      Codec.field 26 1 ++ putBE 20 e.base ++ Codec.field 26 2 ++ putBE 20 e.quote ++
      Codec.field 14 1 := by
  obtain ⟨b,q,p,s⟩ := e
  cases p <;> cases s <;> simp only [item,price,scale,base,quote,word,List.append_assoc] <;> rfl

def complete {α : Type} (p : Reader α) (write : α → Bytes)
    (valid : α → Prop) [DecidablePred valid] (bs : Bytes) : Option α :=
  match p bs with
  | some (x,[]) => if valid x ∧ bs = write x then some x else none
  | _ => none

theorem complete_iff {α : Type} {p : Reader α} {write : α → Bytes}
    {valid : α → Prop} [DecidablePred valid]
    (read : ∀ {x}, valid x → ∀ t, p (write x ++ t) = some (x,t)) (bs : Bytes) (x : α) :
    complete p write valid bs = some x ↔ valid x ∧ bs = write x := by
  constructor
  · intro h
    unfold complete at h
    split at h
    · split at h
      · rename_i ok
        obtain rfl := Option.some.inj h
        exact ok
      · contradiction
    · contradiction
  · rintro ⟨v,rfl⟩
    have hit := read v []
    rw [List.append_nil] at hit
    simp [complete,hit,v]

def decode := complete readSeries series Good

theorem decode_iff (bs : Bytes) (xs : List Entry) :
    decode bs = some xs ↔ Good xs ∧ bs = series xs :=
  complete_iff series_ok bs xs

theorem item_bytes (e : Entry) : ∀ b ∈ item e, b < 256 := by
  obtain ⟨a,b,p,s⟩ := e
  cases p <;> cases s <;>
    simp only [item,price,scale,base,quote,word,List.forall_mem_append] <;> simp <;>
    repeat' first | constructor | exact NativeWire.putBE_bytes _ _

theorem series_bytes (xs : List Entry) : ∀ b ∈ series xs, b < 256 := by
  have h : ∀ b ∈ content xs, b < 256 := by
    induction xs with
    | nil => simp [content]
    | cons e xs ih => rw [content,List.forall_mem_append]; exact ⟨item_bytes e,ih⟩
  rw [series,List.forall_mem_append]
  exact ⟨by decide,h⟩

end XRPL.OracleWire
