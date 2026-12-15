import OfferCreate
import OracleWire

/-! Positive amounts on retained offers, before adding a field header. -/
namespace XRPL.OfferAmount
open OfferCreate (Asset Amount)
open OracleWire (Bytes)
open PaymentPacket (Reader bindR)
open NativeWire (putBE getBE putBE_bytes getBE_roundtrip)

def Valid (a : Amount) : Prop :=
  a.negative = false ∧ 0 < a.mantissa ∧
    match a.asset with
    | .issue c i =>
      if c = 0 then i = 0 ∧ a.exponent = 0 ∧ a.mantissa ≤ 10^17
      else c < 256^20 ∧ 0 < i ∧ i < 256^20 ∧ 10^15 ≤ a.mantissa ∧ a.mantissa < 10^16 ∧
        -96 ≤ a.exponent ∧ a.exponent ≤ 80
    | .mpt s i => s < 256^4 ∧ 0 < i ∧ i < 256^20 ∧ a.mantissa < 2^63 ∧ a.exponent = 0

instance (a : Amount) : Decidable (Valid a) := by
  unfold Valid
  cases a.asset with
  | issue c i => by_cases h : c = 0 <;> simp only [h,if_true,if_false] <;> infer_instance
  | mpt => infer_instance

theorem positive {a : Amount} (h : Valid a) : a.positive = true := by
  simp [Amount.positive,h.1,Nat.ne_of_gt h.2.1]

def iou (m : Nat) (e : Int) : Nat := (e + 865).toNat * 2^54 + m

def encode (a : Amount) : Bytes :=
  match a.asset with
  | .issue c i =>
    if c = 0 then putBE 8 (2^62 + a.mantissa)
    else putBE 8 (iou a.mantissa a.exponent) ++ putBE 20 c ++ putBE 20 i
  | .mpt s i => [0x60] ++ putBE 8 a.mantissa ++ putBE 4 s ++ putBE 20 i

def reader : Reader Amount := fun bs =>
  if bs.head? = some 0x60 then
    (bindR (getBE 8) fun m =>
      bindR (getBE 4) fun s =>
      bindR (getBE 20) fun i t => some (⟨.mpt s i,m,false,0⟩,t)) bs.tail
  else (bindR (getBE 8) fun w =>
    if w < 2^63 then fun t => some (⟨.issue 0 0,w - 2^62,false,0⟩,t)
    else bindR (getBE 20) fun c =>
      bindR (getBE 20) fun i t =>
        some (⟨.issue c i,w % 2^54,false,(w / 2^54 : Nat) - (865 : Int)⟩,t)) bs

theorem highByte (w : Nat) (t : Bytes) :
    (putBE 8 w ++ t).head? = some (w / 2^56 % 256) := by
  simp only [putBE,Nat.div_div_eq_div_mul,List.append_assoc,List.nil_append,List.cons_append,
    List.head?_cons]

theorem packed {m : Nat} {e : Int} (mhi : m < 10^16) (lo : -96 ≤ e) (hi : e ≤ 80) :
    2^63 ≤ iou m e ∧ iou m e < 256^8 ∧ iou m e % 2^54 = m ∧
    (iou m e / 2^54 : Nat) - (865 : Int) = e := by
  unfold iou
  omega

theorem read_mpt {s i m : Nat} (hs : s < 256^4) (hi : i < 256^20) (hm : m < 2^63)
    (t : Bytes) : reader (encode ⟨.mpt s i,m,false,0⟩ ++ t) =
      some (⟨.mpt s i,m,false,0⟩,t) := by
    have b : m < 256^8 := by omega
    simp only [reader,encode,List.append_assoc,List.cons_append,List.nil_append,
      List.head?_cons,if_true,List.tail_cons,bindR,getBE_roundtrip _ _ b,
      getBE_roundtrip _ _ hs,getBE_roundtrip _ _ hi]

theorem read_xrp {m : Nat} (hm : m ≤ 10^17) (t : Bytes) :
    reader (encode ⟨.issue 0 0,m,false,0⟩ ++ t) = some (⟨.issue 0 0,m,false,0⟩,t) := by
      have b : 2^62 + m < 256^8 := by omega
      have x : 2^62 + m < 2^63 := by omega
      have h : (2^62 + m) / 2^56 % 256 ≠ 0x60 := by omega
      simp only [reader,encode,if_true,highByte,Option.some.injEq,h,if_false,bindR,
        getBE_roundtrip _ _ b,if_pos x,Nat.add_sub_cancel_left]

theorem unpack_iou {w c i : Nat} (bc : c < 256^20)
    (bi : i < 256^20) (x : 2^63 ≤ w) (b : w < 256^8) (t : Bytes) :
    reader (putBE 8 w ++ (putBE 20 c ++ (putBE 20 i ++ t))) =
      some (⟨.issue c i,w % 2^54,false,(w / 2^54 : Nat) - (865 : Int)⟩,t) := by
  have h : w / 2^56 % 256 ≠ 0x60 := by omega
  rw [reader,highByte,if_neg (fun bad => h (Option.some.inj bad))]
  simp only [bindR,getBE_roundtrip _ _ b,if_neg (Nat.not_lt.mpr x),getBE_roundtrip _ _ bc,
    getBE_roundtrip _ _ bi]

theorem read_iou {c i m : Nat} {e : Int} (hc : c ≠ 0) (bc : c < 256^20)
    (bi : i < 256^20) (bm : m < 10^16) (lo : -96 ≤ e) (hi : e ≤ 80) (t : Bytes) :
    reader (encode ⟨.issue c i,m,false,e⟩ ++ t) = some (⟨.issue c i,m,false,e⟩,t) := by
      obtain ⟨x,b,hm,he⟩ := packed bm lo hi
      simp only [encode,hc,if_false,List.append_assoc,unpack_iou bc bi x b,hm,he]

theorem roundtrip {a : Amount} (ok : Valid a) (t : Bytes) :
    reader (encode a ++ t) = some (a,t) := by
  obtain ⟨asset,m,neg,e⟩ := a
  obtain ⟨rfl,_,valid⟩ := ok
  cases asset with
  | mpt s i =>
    change s < 256^4 ∧ 0 < i ∧ i < 256^20 ∧ m < 2^63 ∧ e = 0 at valid
    obtain ⟨hs,_,hi,hm,rfl⟩ := valid
    exact read_mpt hs hi hm t
  | issue c i =>
    by_cases hc : c = 0
    · subst c
      change i = 0 ∧ e = 0 ∧ m ≤ 10^17 at valid
      obtain ⟨rfl,rfl,hm⟩ := valid
      exact read_xrp hm t
    · simp only [hc,if_false] at valid
      obtain ⟨bc,_,bi,_,bm,lo,hi⟩ := valid
      exact read_iou hc bc bi bm lo hi t

def decode := OracleWire.complete reader encode Valid

theorem decode_iff {bs : Bytes} {a : Amount} :
    decode bs = some a ↔ Valid a ∧ bs = encode a :=
  OracleWire.complete_iff roundtrip bs a

theorem prefix_unique {a b : Amount} {t u : Bytes} (ha : Valid a) (hb : Valid b)
    (same : encode a ++ t = encode b ++ u) : a = b ∧ t = u := by
  have h := roundtrip ha t
  rw [same,roundtrip hb] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem bytes (a : Amount) : ∀ b ∈ encode a, b < 256 := by
  unfold encode
  split
  · split
    · exact putBE_bytes _ _
    · simp only [List.append_assoc,List.forall_mem_append]
      exact ⟨putBE_bytes _ _,putBE_bytes _ _,putBE_bytes _ _⟩
  · simp only [List.append_assoc,List.forall_mem_append]
    exact ⟨by decide,putBE_bytes _ _,putBE_bytes _ _,putBE_bytes _ _⟩

theorem width (a : Amount) : (encode a).length =
    if a.asset.native then 8 else if a.asset.token then 33 else 48 := by
  cases ha : a.asset <;> simp [encode,ha,Asset.native,Asset.token]
  split <;> simp_all

theorem bounds (a : Amount) : 8 ≤ (encode a).length ∧ (encode a).length ≤ 48 := by
  rw [width]
  split <;> first | decide | split <;> decide

end XRPL.OfferAmount
