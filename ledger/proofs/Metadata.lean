import TxMap
import Routing

/-! Transaction metadata for the ordinary native Payment projection.
    The array element bytes are externally supplied in ledger-index order.
    The top-level envelope omits DeliveredAmount and ParentBatchID. -/
namespace XRPL.Metadata
open SHAMap NativeWire

def encode (index code : Nat) (nodes : SHAMap.Blob) : SHAMap.Blob :=
  0x20 :: 0x1c :: (TxMap.bytes (putBE 4 index) ++
    (0xf8 :: (nodes ++ [0xf1,0x03,0x10,⟨code % 256, Nat.mod_lt _ (by decide)⟩])))

theorem length_encode (i x : Nat) (a : SHAMap.Blob) :
    (encode i x a).length = a.length + 11 := by
  simp [encode,TxMap.bytes]
  omega

theorem size_iff (i x : Nat) (a : SHAMap.Blob) :
    (encode i x a).length ≤ 918744 ↔ a.length ≤ 918733 := by
  rw [length_encode]
  omega

theorem layout (i x : Nat) (a : Blob) (hx : x < 256) :
    (encode i x a).map Fin.val =
      0x20 :: 0x1c :: (putBE 4 i ++ (0xf8 :: (a.map Fin.val ++ [0xf1,0x03,0x10,x]))) := by
  simp only [encode,List.map_cons,List.map_append,List.map_nil,
    TxMap.bytes_exact (putBE_bytes 4 i),Nat.mod_eq_of_lt hx]
  rfl

theorem bytes_values (a : Blob) : TxMap.bytes (a.map Fin.val) = a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    change (⟨b.val%256,_⟩ : Fin 256) :: TxMap.bytes (bs.map Fin.val) = b :: bs
    rw [ih]
    exact congrArg (fun x => x :: bs) (Fin.ext (Nat.mod_eq_of_lt b.isLt))

/-- Parse only the outer envelope at a known metadata boundary. Looking
    from the end allows arbitrary opaque node bytes, even marker bytes. -/
def decode (data : Blob) : Option (Nat × Nat × Blob) := do
  let 0x20 :: 0x1c :: body := data.map Fin.val | none
  let (index, tail) ← getBE 4 body
  let 0xf8 :: entries := tail | none
  let code :: 0x10 :: 0x03 :: 0xf1 :: back := entries.reverse | none
  if code < 256 then some (index,code,TxMap.bytes back.reverse) else none

theorem roundtrip (i x : Nat) (a : Blob) (hi : i < 2^32) (hx : x < 256) :
    decode (encode i x a) = some (i,x,a) := by
  have bound : i < 256^4 := hi
  simp [decode,layout i x a hx,getBE_roundtrip _ _ bound,bytes_values,hx]

theorem injective {i j x y : Nat} {a b : SHAMap.Blob}
    (hi : i < 2^32) (hj : j < 2^32) (hx : x < 256) (hy : y < 256)
    (eq : encode i x a = encode j y b) : i = j ∧ x = y ∧ a = b := by
  have same := congrArg decode eq
  simpa only [roundtrip _ _ _ hi hx,roundtrip _ _ _ hj hy,Option.some.injEq,
    Prod.mk.injEq] using same

theorem release_fields (i x : Nat) (a : Blob) (hx : x < 256) :
    (encode i x a).map Fin.val =
      Codec.field 2 28 ++ putBE 4 i ++ Codec.field 15 8 ++ a.map Fin.val ++
      Codec.field 15 1 ++ Codec.field 16 3 ++ [x] := by
  rw [layout _ _ _ hx]
  simp only [List.append_assoc]
  rfl

theorem decode_iff (data : Blob) (i x : Nat) (a : Blob) :
    decode data = some (i,x,a) ↔ i < 2^32 ∧ x < 256 ∧ data = encode i x a := by
  refine ⟨?_,by rintro ⟨hi,hx,rfl⟩; exact roundtrip _ _ _ hi hx⟩
  intro h
  unfold decode at h
  split at h
  · rename_i body head
    simp only [Option.bind_eq_bind,Option.bind_eq_some] at h
    obtain ⟨⟨index,tail⟩,word,h⟩ := h
    obtain ⟨hi,bodyEq⟩ := (getBE_iff ..).mp word
    split at h
    · rename_i entries tags
      split at h
      · rename_i code back contents
        split at h
        · rename_i hx
          obtain ⟨rfl,rfl,rfl⟩ := by simpa using h
          have order := congrArg List.reverse contents
          simp only [List.reverse_reverse,List.reverse_cons,List.append_assoc,List.cons_append,
            List.nil_append] at order
          change tail = 0xf8 :: entries at tags
          rw [bodyEq,tags,order] at head
          have converted := congrArg TxMap.bytes head
          rw [bytes_values] at converted
          refine ⟨hi,hx,converted.trans ?_⟩
          simp only [TxMap.bytes,encode,List.map_cons,List.map_append,List.map_nil]
          rfl
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- The five successful or fee-claim results in the routing projection. -/
def supported (x : Nat) : Prop :=
  x = 0 ∨ x = 104 ∨ x = 139 ∨ x = 145 ∨ x = 147

theorem supported_bounds {x : Nat} (h : supported x) :
    x < 256 ∧ x ≠ 255 ∧ (x = 0 ∨ (100 < x ∧ x ≤ 255)) := by
  unfold supported at h
  omega

theorem exact_size (data : Blob) (i x : Nat) (a : Blob) :
    decode data = some (i,x,a) ∧ data.length ≤ 918744 ↔
      i < 2^32 ∧ x < 256 ∧ a.length ≤ 918733 ∧ data = encode i x a := by
  rw [decode_iff]
  constructor
  · rintro ⟨⟨hi,hx,rfl⟩,size⟩
    exact ⟨hi,hx,(size_iff ..).mp size,rfl⟩
  · rintro ⟨hi,hx,size,rfl⟩
    exact ⟨⟨hi,hx,rfl⟩,(size_iff ..).mpr size⟩

theorem boundary (i x : Nat) (a : Blob) (atMax : a.length = 918733) (b : Fin 256) :
    (encode i x a).length = 918744 ∧ (encode i x (a ++ [b])).length = 918745 := by
  simp [length_encode,atMax]

open Routing

theorem routed_code (l : Local) (f : Flags) (ok : (select l f).applied = true) :
    supported (contractCode l f).toNat ∧
    ((contractCode l f).toNat : Int) = contractCode l f := by
  rw [← (contract l f).1]
  generalize select l f = d at *
  cases d <;> cases l <;>
    simp [Decision.applied,Decision.kind,Decision.code,Local.code,supported] at ok ⊢

/-- An exclusion has no metadata in the transaction tree. The node-length
    check is independent of the routing observations. -/
def envelope (i : Nat) (l : Local) (f : Flags) (nodes : Blob) : Option Blob :=
  if (select l f).applied = true ∧ i < 2^32 ∧ nodes.length ≤ 918733 then
    some (encode i (contractCode l f).toNat nodes)
  else none

theorem envelope_iff (i : Nat) (l : Local) (f : Flags) (a data : Blob) :
    envelope i l f a = some data ↔
      fits l f = true ∧ data.length ≤ 918744 ∧
        ∃ x, supported x ∧ (x : Int) = contractCode l f ∧ decode data = some (i,x,a) := by
  rw [← (contract l f).2.1]
  unfold envelope
  constructor
  · intro found
    split at found
    · rename_i h
      obtain ⟨apply,hi,size⟩ := h
      obtain ⟨ok,eq⟩ := routed_code l f apply
      obtain rfl := Option.some.inj found
      exact ⟨apply,(size_iff ..).mpr size,_,ok,eq,roundtrip _ _ _ hi (supported_bounds ok).1⟩
    · contradiction
  · rintro ⟨apply,size,x,_,eq,read⟩
    obtain ⟨hi,_,len,rfl⟩ := (exact_size ..).mp ⟨read,size⟩
    rw [if_pos ⟨apply,hi,len⟩,← eq]
    rfl

theorem envelope_injective {i j : Nat} {l k : Local} {f g : Flags}
    {a b data : Blob} (left : envelope i l f a = some data)
    (right : envelope j k g b = some data) :
    i = j ∧ contractCode l f = contractCode k g ∧ a = b := by
  obtain ⟨_,_,x,_,hx,rx⟩ := (envelope_iff ..).mp left
  obtain ⟨_,_,y,_,hy,ry⟩ := (envelope_iff ..).mp right
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rx.symm.trans ry)) |>.imp_right Prod.mk.inj
  exact ⟨rfl,hx.symm.trans hy,rfl⟩

theorem payload_binding {r q : Settlement.Receipt} {m n : TxMap.Meta}
    {i j x y : Nat} {a b : Blob}
    (vr : PaymentPacket.Valid (Settlement.packet r))
    (vq : PaymentPacket.Valid (Settlement.packet q))
    (hi : i < 2^32) (hj : j < 2^32) (hx : x < 256) (hy : y < 256)
    (ha : a.length ≤ 918733) (hb : b.length ≤ 918733)
    (mr : m r = encode i x a) (nq : n q = encode j y b)
    (same : TxMap.payload m r = TxMap.payload n q) :
    Settlement.wire r = Settlement.wire q ∧ i = j ∧ x = y ∧ a = b := by
  have hm : (m r).length ≤ 918744 := by rw [mr]; exact (size_iff ..).mpr ha
  have hn : (n q).length ≤ 918744 := by rw [nq]; exact (size_iff ..).mpr hb
  obtain ⟨wire,eq⟩ := TxMap.payload_binding vr vq hm hn same
  exact ⟨wire,injective hi hj hx hy (mr.symm.trans (eq.trans nq))⟩

/-- Replace the two size observations by measurements of the candidate
    arrays. Both arrays must be supplied in the supported metadata format. -/
def measure (f : Flags) (a b : Blob) : Flags :=
  {f with firstLarge := decide (918733 < a.length), lastLarge := decide (918733 < b.length)}

def selectedNodes (a b : Blob) : Blob := if 918733 < a.length then b else a

theorem measure_exact (f : Flags) (a b : Blob) (i x y : Nat) :
    ((measure f a b).firstLarge = true ↔ 918744 < (encode i x a).length) ∧
    ((measure f a b).lastLarge = true ↔ 918744 < (encode i y b).length) := by
  simp only [measure,length_encode,decide_eq_true_eq]
  omega

theorem selected_fits (l : Local) (f : Flags) (a b : Blob)
    (applied : fits l (measure f a b) = true) : (selectedNodes a b).length ≤ 918733 := by
  unfold selectedNodes
  split
  · rename_i huge
    simp [fits,second,measure,huge] at applied
    exact applied.2
  · omega

theorem measured_output (l : Local) (f : Flags) (a b : Blob) (i : Nat) (hi : i < 2^32) :
    let g := measure f a b
    let nodes := selectedNodes a b
    envelope i l g nodes =
      if fits l g then some (encode i (contractCode l g).toNat nodes) else none := by
  dsimp only
  unfold envelope
  rw [(contract ..).2.1]
  cases eq : fits l (measure f a b) with
  | false => simp
  | true => simp [hi,selected_fits _ _ _ _ eq]

theorem two_oversize (l : Local) (f : Flags) (a b : Blob)
    (firstBig : 918733 < a.length) (lastBig : 918733 < b.length)
    (tried : second l (measure f a b) = true) :
    select l (measure f a b) = .exclude (-181) 2 := by
  have one : (measure f a b).firstLarge = true := decide_eq_true firstBig
  have two : (measure f a b).lastLarge = true := decide_eq_true lastBig
  have attempts := tried
  simp only [second,Bool.and_eq_true] at attempts
  obtain ⟨⟨h₁,_⟩,ok⟩ := attempts
  obtain ⟨code,_,_,num,_⟩ := contract l (measure f a b)
  rw [h₁,tried] at num
  simp only [first,Bool.and_eq_true,Bool.not_eq_true'] at h₁
  simp [contractCode,h₁.1.1,h₁.1.2,ok,one,two] at code
  cases hd : select l (measure f a b) <;>
    rw [hd] at num code <;>
    simp [Decision.attempts,Decision.code] at num code ⊢ <;> omega

#print axioms release_fields
#print axioms injective
#print axioms decode_iff
#print axioms exact_size
#print axioms routed_code
#print axioms envelope_iff
#print axioms envelope_injective
#print axioms payload_binding
#print axioms measure_exact
#print axioms measured_output
#print axioms two_oversize

end XRPL.Metadata
