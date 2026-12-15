import OfferCreate
import BookIndex
import CredDomainKeys
import NFTLayout

/-! Convert numeric offer fields to book hash inputs and directory
    indexes, preserving taker order and optional domain membership. -/
namespace XRPL.OfferBookKey
open OfferCreate (Asset)
open RootCodec (word)
open CredDomainKeys (unsigned ownerBytes)
open SHAMap (Blob Digest)

def token (sequence issuer : Nat) : BookIndex.TokenID :=
  (word 4 sequence ++ word 20 issuer).get

def asset : Asset → BookIndex.Asset
  | .issue c a => .issue (ownerBytes c) (ownerBytes a)
  | .mpt n a => .mpt (token n a)

def scope (domain : Option Nat) : Option SHAMap.Key :=
  domain.map (fun d => (word 32 d).get)

def input (pays gets : Asset) (domain : Option Nat) : Blob :=
  BookIndex.input (asset pays) (asset gets) (scope domain)

def base (pays gets : Asset) (domain : Option Nat) : Nat :=
  unsigned (BookIndex.base SHAHalf.hash (asset pays) (asset gets) (scope domain))

def digest (pays gets : Asset) (domain : Option Nat) (quality : Nat) : Digest :=
  BookIndex.directory SHAHalf.hash (asset pays) (asset gets) (scope domain) (BitVec.ofNat 64 quality)

def directory (pays gets : Asset) (domain : Option Nat) (quality : Nat) : Nat :=
  unsigned (digest pays gets domain quality)

def openRate (r : Activation.Rules) (original residual : Nat) :=
  if Activation.enabled r AmendmentTable.fixCleanup3_2_0.id then original else residual

def primary (x : OfferCreate.Packet) (original : Nat) :=
  directory x.pays.asset x.gets.asset x.domain original

def secondary (r : Activation.Rules) (x : OfferCreate.Packet) (original residual : Nat) :=
  directory x.pays.asset x.gets.asset none (openRate r original residual)

theorem token_bytes (n a : Nat) : List.ofFn (token n a) =
    (word 4 n).toList ++ (word 20 a).toList := by
  exact (CredDomainKeys.array_view (word 4 n ++ word 20 a)).trans Vector.toList_append

theorem bounded (pays gets : Asset) (domain : Option Nat) (quality : Nat) :
    directory pays gets domain quality < 2^256 := CredDomainKeys.bounded _

def Sized : Asset → Prop
  | .issue currency issuer => currency < 2^160 ∧ issuer < 2^160
  | .mpt sequence issuer => sequence < 2^32 ∧ issuer < 2^160

def Bounded (domain : Option Nat) := ∀ n, domain = some n → n < 2^256

def ending : Option Nat → Blob
  | none => []
  | some d => (word 32 d).toList

def body : Asset → Asset → Blob
  | .issue c a,.issue d b =>
    (word 20 c).toList ++ (word 20 d).toList ++ (word 20 a).toList ++ (word 20 b).toList
  | .issue c a,.mpt n b =>
    1 :: ((word 20 c).toList ++ (word 4 n).toList ++ (word 20 b).toList ++ (word 20 a).toList)
  | .mpt n a,.issue c b =>
    2 :: ((word 4 n).toList ++ (word 20 a).toList ++ (word 20 c).toList ++ (word 20 b).toList)
  | .mpt n a,.mpt m b =>
    3 :: ((word 4 n).toList ++ (word 20 a).toList ++ (word 4 m).toList ++ (word 20 b).toList)

variable {p g p' g' : Asset} {x y : Option Nat} {q q' : Nat}

theorem ending_bytes (x : Option Nat) : BookIndex.ending (scope x) = ending x := by
  cases x with
  | none => rfl
  | some n => exact CredDomainKeys.array_view (word 32 n)

theorem body_bytes (p g : Asset) : BookIndex.payload (asset p) (asset g) = body p g := by
  cases p <;> cases g <;> simp only [asset,BookIndex.payload,body,CredDomainKeys.owner_bytes,
    token_bytes,List.append_assoc]

theorem input_bytes (p g : Asset) (x : Option Nat) :
    input p g x = 0 :: 66 :: (body p g ++ ending x) := by
  rw [input,BookIndex.input,body_bytes,ending_bytes]

theorem sizes (p g : Asset) (x : Option Nat) :
    (input p g x).length = 2 +
      (if p.token && g.token then 49 else if p.token || g.token then 65 else 80) +
      (if x.isSome then 32 else 0) := by
  cases p <;> cases g <;> cases x <;> simp [input_bytes,body,ending,Asset.token]

theorem token_injective {n m a b : Nat} (hn : n < 2^32) (hm : m < 2^32)
    (ha : a < 2^160) (hb : b < 2^160) (eq : token n a = token m b) :
    n = m ∧ a = b := by
  have bytes := congrArg List.ofFn eq
  rw [token_bytes,token_bytes] at bytes
  obtain ⟨l,r⟩ := List.append_inj bytes (by simp)
  have left := RootCodec.read_word 4 n hn []
  have right := RootCodec.read_word 20 a ha []
  rw [l,RootCodec.read_word 4 m hm] at left
  rw [r,RootCodec.read_word 20 b hb] at right
  exact ⟨left.symm,right.symm⟩

theorem asset_injective (hp : Sized p) (hg : Sized g) (eq : asset p = asset g) : p = g := by
  cases p <;> cases g <;> simp only [Sized,asset,BookIndex.Asset.issue.injEq,
    BookIndex.Asset.mpt.injEq,Asset.issue.injEq,Asset.mpt.injEq] at hp hg eq ⊢
  · exact ⟨CredDomainKeys.owner_exact hp.1 hg.1 eq.1,CredDomainKeys.owner_exact hp.2 hg.2 eq.2⟩
  · contradiction
  · contradiction
  exact token_injective hp.1 hg.1 hp.2 hg.2 eq

theorem scope_injective (hx : Bounded x) (hy : Bounded y) (eq : scope x = scope y) : x = y := by
  cases x <;> cases y <;> simp only [scope,Option.map_some,Option.map_none,Option.some.injEq] at eq ⊢
  · contradiction
  · contradiction
  rename_i m n
  have same := congrArg BookIndex.ending eq
  have raw : ending (some m) = ending (some n) := by
    rw [← ending_bytes,← ending_bytes]
    exact same
  simp only [ending] at raw
  have left := RootCodec.read_word 32 _ (hx _ rfl) []
  rw [raw,RootCodec.read_word 32 _ (hy _ rfl)] at left
  exact left.symm

theorem injective (hp : Sized p) (hg : Sized g) (hx : Bounded x)
    (hp' : Sized p') (hg' : Sized g') (hy : Bounded y)
    (eq : input p g x = input p' g' y) : p = p' ∧ g = g' ∧ x = y := by
  obtain ⟨pays,gets,dom⟩ := BookIndex.input_injective eq
  exact ⟨asset_injective hp hp' pays,asset_injective hg hg' gets,scope_injective hx hy dom⟩

theorem reverse (hp : Sized p) (hg : Sized g) (hx : Bounded x) (apart : p ≠ g) :
    input p g x ≠ input g p x :=
  fun eq => apart (injective hp hg hx hg hp hx eq).1

theorem domain_input (p g : Asset) (n : Nat) : input p g (some n) ≠ input p g none := by
  intro eq
  have len := congrArg List.length eq
  simp [sizes] at len

theorem bytes (p g : Asset) (x : Option Nat) (q : Nat) :
    List.ofFn (digest p g x q) = BookIndex.first24 (SHAHalf.hash (input p g x)) ++
      (word 8 (q % 2^64)).toList := by
  simp only [digest,BookIndex.directory,BookIndex.base,BookIndex.overwrite,
    BookIndex.replace_bytes,BitVec.toNat_ofNat,input]

theorem number_word {n m : Nat} (fit : m < 256^n) :
    Finality.number (word n m).toList = m := by
  rw [← PayEncoding.digest_num,RootCodec.word_bytes,TxMap.bytes_exact (NativeWire.putBE_bytes n m)]
  exact PayEncoding.uint fit

def high (p g : Asset) (x : Option Nat) :=
  Finality.number (BookIndex.first24 (SHAHalf.hash (input p g x)))

theorem value (p g : Asset) (x : Option Nat) (q : Nat) :
    directory p g x q = high p g x * 2^64 + q % 2^64 := by
  rw [directory,unsigned,bytes,NFTLayout.number_append,number_word
    (show q % 2^64 < 256^8 from Nat.mod_lt q (by decide))]
  simp only [Vector.length_toList,high]

theorem base_eq (p g : Asset) (x : Option Nat) : base p g x = high p g x * 2^64 := by
  have zero : directory p g x 0 = base p g x := by
    simp only [directory,digest,BookIndex.directory,BookIndex.base,BookIndex.overwrite,base,
      BitVec.ofNat_eq_ofNat]
  rw [← zero,value,Nat.zero_mod,Nat.add_zero]

theorem quality (hq : q < 2^64) :
    directory p g x q = base p g x + q ∧
    directory p g x q % 2^64 = q ∧ directory p g x q / 2^64 = high p g x := by
  rw [value,base_eq,Nat.mod_eq_of_lt hq]
  omega

theorem ordered (a : q < 2^64) (b : q' < 2^64) :
    directory p g x q < directory p g x q' ↔ q < q' := by
  rw [(quality a).1,(quality b).1]
  omega

theorem directory_iff (a : q < 2^64) (b : q' < 2^64) :
    directory p g x q = directory p' g' y q' ↔
    high p g x = high p' g' y ∧ q = q' := by
  rw [value,value,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
  omega

theorem open_rate {r : Activation.Rules} {tx : OfferCreate.Packet}
    (original residual : Nat) (ok : original < 2^64) (post : residual < 2^64) :
    primary tx original % 2^64 = original ∧
    secondary r tx original residual % 2^64 =
      (if Activation.enabled r AmendmentTable.fixCleanup3_2_0.id then original else residual) := by
  refine ⟨(quality ok).2.1,?_⟩
  unfold secondary openRate
  cases h : Activation.enabled r AmendmentTable.fixCleanup3_2_0.id <;>
    simp only [Bool.false_eq_true,if_false,if_true]
  · exact (quality post).2.1
  exact (quality ok).2.1

end XRPL.OfferBookKey
