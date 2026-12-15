import PaymentWord

/-! Interpret all five native wrapper contracts on the successful
    payment profile. Arithmetic comparisons are signed, not unsigned. -/
namespace XRPL.NativeResult
open PaymentTerms PaymentWord SHAMap RootEffects
open PaymentPacket (Packet)
open RootCodec (Row)
open StoredPolicy (Fees reserve)
open SHAHalf (hash)

abbrev W := BitVec 64
def word (a : Int) : W := BitVec.ofInt 64 a

def context (t : Tree) (p : Packet) (y : Row) : W :=
  (deposit (access t p y) 0 0).setWidth 32 ++
  (pack fun i => match i with
    | 0 | 1 => true
    | 16 => y.flags.testBit 16
    | _ => false).setWidth 32

abbrev Fn := W → W → W → W → W → W → W → W → W

def call (t : Tree) (f : Fees) (p : Packet) (x y : Row) (fn : Fn) :=
  fn (word x.balance) (word (x.balance - p.fee)) (word y.balance)
    (word p.amount) (word (reserve f x)) (word p.fee) (word f.baseReserve) (context t p y)

def need (f : Fees) (p : Packet) (y : Row) :=
  decide ((f.baseReserve : Int) < y.balance ∨ (f.baseReserve : Int) < p.amount)

structure Agrees (t : Tree) (f : Fees) (p : Packet) (x y : Row)
    (id : Digest) (height : Nat) : Prop where
  result : call t f p x y native_code = 0
  source : (call t f p x y native_src).toInt = (sent x p id height).balance
  dest : (call t f p x y native_dst).toInt = (received y p id height).balance
  password : call t f p x y native_password =
    (if (received y p id height).flags.testBit 16 then 1 else 0)
  authorization : call t f p x y native_auth = (if need f p y then 1 else 0)

variable {p : Packet} {x y : Row} {f : Fees} {t : Tree} {a b : Int}
  {parent : Finality.Header} {bs : List Nat} {c : StoredPayment.Crypto}

theorem low (t : Tree) (p : Packet) (y : Row) :
    (context t p y).getLsbD 0 = true ∧ (context t p y).getLsbD 1 = true ∧
    (context t p y).getLsbD 2 = false ∧ (context t p y).getLsbD 16 = y.flags.testBit 16 := by
  unfold context
  repeat rw [BitVec.getLsbD_append]
  simp [-BitVec.getLsbD_eq_getElem]

theorem high (ok : deposit (access t p y) 0 0 = 0) :
    ((context t p y).extractLsb 63 32).signExtend 64 = 0 := by
  rw [context,ok,BitVec.extractLsb,BitVec.extractLsb'_append_eq_of_le (by decide)]
  rfl

theorem exact_word (lo : -(2^63) ≤ a) (hi : a < 2^63) : (word a).toInt = a :=
  BitVec.toInt_ofInt_eq_self (by decide) lo hi

theorem less (ha : 0 ≤ a ∧ a < 2^63) (hb : 0 ≤ b ∧ b < 2^63) :
    (word a).slt (word b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt,exact_word (by omega) ha.2,exact_word (by omega) hb.2,
    decide_eq_true_eq]

theorem add (a b : Int) : word a + word b = word (a+b) :=
  (BitVec.ofInt_add ..).symm

theorem sub (a b : Int) : word a - word b = word (a-b) := by
  rw [Int.sub_eq_add_neg,← add,word,word,word,BitVec.ofInt_neg,← BitVec.sub_neg,BitVec.neg_neg]

theorem budget (v : PaymentPacket.Valid p) (vx : RootCodec.Valid x)
    (enough : p.amount + max (reserve f x) p.fee ≤ x.balance) :
    let cost := word p.amount +
      (if (word (reserve f x)).slt (word p.fee) then word p.fee else word (reserve f x))
    (word x.balance).slt cost = false ∧ cost.sle (word x.balance) = true := by
  have am : 0 < p.amount ∧ p.amount ≤ 100000000000000000 := v.amount
  have fee : 0 ≤ p.fee ∧ p.fee ≤ 100000000000000000 := v.fee
  have pos : 0 ≤ reserve f x := Int.ofNat_zero_le ..
  have bal := vx.balance
  dsimp only
  rw [less (by omega) (by omega)]
  simp only [decide_eq_true_eq]
  split <;> rw [add,Bool.eq_false_iff,Ne,BitVec.slt_iff_toInt_lt,BitVec.sle_iff_toInt_le,
    exact_word (a := x.balance) (by omega) (by omega)] <;>
      unfold word <;> rw [BitVec.toInt_ofInt_eq_self] <;> omega

theorem needed (v : PaymentPacket.Valid p) (vx : RootCodec.Valid x) (vy : RootCodec.Valid y)
    (enough : p.amount + max (reserve f x) p.fee ≤ x.balance) :
    ((word f.baseReserve).slt (word y.balance) || (word f.baseReserve).slt (word p.amount)) =
      need f p y := by
  have am : 0 < p.amount ∧ p.amount ≤ 100000000000000000 := v.amount
  have le : (f.baseReserve : Int) ≤ reserve f x := Int.ofNat_le.mpr (Nat.le_add_right ..)
  have bal := vx.balance
  have dst := vy.balance
  rw [less (by omega) (by omega),less (by omega) (by omega)]
  simp [need]

theorem results (v : PaymentPacket.Valid p) (vx : RootCodec.Valid x) (vy : RootCodec.Valid y)
    (enough : p.amount + max (reserve f x) p.fee ≤ x.balance)
    (allowed : StoredPolicy.deposit f hash t p y) (id : Digest) (height : Nat) :
    Agrees t f p x y id height := by
  obtain ⟨payer,existsSrc,ordinary,spent⟩ := low t p y
  obtain ⟨lt,le⟩ := budget v vx enough
  have req := needed v vx vy enough
  have release : need f p y = false ∨
      ((context t p y).extractLsb 63 32).signExtend 64 = 0 := by
    rcases allowed with ⟨left,right⟩|approved
    · left
      simp [need,Int.not_lt.mpr left,Int.not_lt.mpr right]
    exact Or.inr (high ((authorization v).mpr approved))
  have am : 0 < p.amount ∧ p.amount ≤ 100000000000000000 := v.amount
  have fee : 0 ≤ p.fee ∧ p.fee ≤ 100000000000000000 := v.fee
  have src := vx.balance
  have dst := vy.balance
  have aft : (word (x.balance - p.fee) - word p.amount).toInt = (sent x p id height).balance := by
    rw [sub]
    exact exact_word (by omega) (by omega)
  have plus : (word y.balance + word p.amount).toInt = (received y p id height).balance := by
    rw [add]
    exact exact_word (by omega) (by omega)
  have clear : (received y p id height).flags.testBit 16 = false :=
    (clear_bits y.flags 16 (by decide)).trans (if_pos rfl)
  rcases release with accessOk|accessOk <;> constructor <;>
    simp only [call,native_code,native_src,native_dst,native_password,native_auth,
      payer,existsSrc,ordinary,Bool.true_and,Bool.not_true,Bool.not_false,Bool.and_true,
      Bool.false_eq_true,if_false,lt,le,req,accessOk,beq_self_eq_true,Bool.or_true,
      Bool.true_or,Bool.and_false,Bool.false_and,if_true,clear,aft,plus,ite_self,show (0 : W) = 0#64 from rfl] <;> rfl

theorem accepted (ok : StoredPayment.Accepted c f parent t bs p x y)
    (id : Digest) (height : Nat) : Agrees t f p x y id height := by
  obtain ⟨_,_,_,_,_,_,allow,funds⟩ := ok.admitted
  exact results ok.valid (RootView.read_iff.mp ok.src).1 (RootView.read_iff.mp ok.dst).1
    ((StoredPolicy.funded ..).mpr funds) allow id height

end XRPL.NativeResult
