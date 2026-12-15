import InvariantView
import CommonFlight

/-! Typed amount observations for NoBadOffers and NoZeroEscrow.
    Integral STAmounts are supplied after successful canonical conversion.
    Ledger UINT64 fields deliberately range over all 64-bit patterns. -/
namespace XRPL.InvariantAmounts
open InvariantCleanup (Event source target)
open InvariantView (Context Attempt)
open SHAMap (Key)

abbrev Word := BitVec 64
abbrev Currency := BitVec 160
abbrev maximum : Nat := 0x7fffffffffffffff
def badCurrency : Currency := 0x5852500000000000

/-- IOU decimal exponent is retained, though comparisons with zero use
    only the sign and mantissa. A canonical integer MPT has exponent zero. -/
inductive Token where
  | iou (currency : Currency) (negative : Bool) (mantissa : Word) (exponent : Int)
  | mpt (negative : Bool) (mantissa : BitVec 63)
  deriving Repr, DecidableEq

inductive Amount where
  | xrp (drops : Int)
  | token (value : Token)
  deriving Repr, DecidableEq

structure Offer where
  pays : Amount := .xrp 0
  gets : Amount := .xrp 0
  deriving Repr, DecidableEq

/-- A key's extra observations. Only fields selected by the old or new
    entry tag are consulted. The defaults allow irrelevant fields to be omitted. -/
structure Fields where
  oldOffer : Offer := {}
  newOffer : Offer := {}
  oldToken : Token := .mpt false 0
  newToken : Token := .mpt false 0
  outstanding : Word := 0
  mptAmount : Option Word := none
  locked : Option Word := none
  deriving Repr, DecidableEq

abbrev Row := Event × Fields

def rows (x : Context) (t : Attempt) (read : Key → Fields) : List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (⟨kc.2,t.lookups kc.1⟩,read kc.1)

theorem rows_eq (x : Context) (t : Attempt) (read : Key → Fields) :
    (rows x t read).map Prod.fst = InvariantView.records x t := by
  rw [rows,List.map_map]; rfl

theorem edits_eq (x : Context) (t : Attempt) (read : Key → Fields) :
    (rows x t read).map (fun v => v.1.edit) = InvariantView.changes x t := by
  rw [← InvariantView.records_eq,← rows_eq x t read,List.map_map]; rfl

theorem length_eq (x : Context) (t : Attempt) (read : Key → Fields) :
    (rows x t read).length = (InvariantView.changes x t).length := by
  rw [← edits_eq x t read,List.length_map]

theorem member_iff (x : Context) (t : Attempt) (read : Key → Fields)
    (ok : StateTable.run x.base t.ops = some t.table) (v : Row) :
    v ∈ rows x t read ↔ ∃ k c,
      StateCell.visit (x.base k) (t.table.item k) = some c ∧
      v = (⟨c,t.lookups k⟩,read k) := by
  rw [rows,List.mem_map]
  constructor
  · rintro ⟨⟨k,c⟩,mem,rfl⟩
    exact ⟨k,c,(StateTable.event_iff (StateTable.covers ok [])).mp mem,rfl⟩
  · rintro ⟨k,c,hit,rfl⟩
    exact ⟨(k,c),(StateTable.event_iff (StateTable.covers ok [])).mpr hit,rfl⟩

def magnitude (neg : Bool) (n : Nat) : Int := if neg then -n else n
def signum (neg : Bool) (n : Nat) : Int := if n = 0 then 0 else if neg then -1 else 1

def coefficient : Token → Int
  | .iou _ b m _ => magnitude b m.toNat
  | .mpt b m => magnitude b m.toNat

def sign : Token → Int
  | .iou _ b m _ => signum b m.toNat
  | .mpt b m => signum b m.toNat

def signed : Amount → Int
  | .xrp n => n
  | .token t => coefficient t

def native : Amount → Bool
  | .xrp _ => true
  | .token _ => false

def negative : Amount → Bool
  | .xrp n => decide (n < 0)
  | .token t => decide (sign t < 0)

theorem signum_iff (b : Bool) (n : Nat) :
    (signum b n < 0 ↔ magnitude b n < 0) ∧
    (0 < signum b n ↔ 0 < magnitude b n) ∧
    (signum b n = 0 ↔ n = 0) := by
  cases b <;> simp [signum,magnitude] <;> split <;> omega

theorem sign_iff (t : Token) :
    (sign t < 0 ↔ coefficient t < 0) ∧ (0 < sign t ↔ 0 < coefficient t) := by
  cases t with
  | iou _ b n _ | mpt b n =>
    exact ⟨(signum_iff b n.toNat).1,(signum_iff b n.toNat).2.1⟩

theorem negative_iff (a : Amount) : negative a = true ↔ signed a < 0 := by
  cases a <;> simp [negative,signed, (sign_iff _).1]

theorem nonnegative_iff (a : Amount) : negative a = false ↔ 0 ≤ signed a := by
  rw [← Bool.not_eq_true,negative_iff,Int.not_lt]

theorem positive_iff (t : Token) :
    0 < coefficient t ↔ match t with
      | .iou _ b m _ => b = false ∧ 0 < m.toNat
      | .mpt b m => b = false ∧ 0 < m.toNat := by
  cases t with
  | iou _ b n _ | mpt b n =>
    cases b <;> simp [coefficient,magnitude]

theorem mpt_bound (n : BitVec 63) : n.toNat ≤ maximum := by
  have := n.isLt
  unfold maximum
  omega

/-- Widen a canonical MPT mantissa, interpret it at signed 64-bit width,
    and apply the sign. -/
def mptValue (negative : Bool) (n : BitVec 63) :=
  let w := n.zeroExtend 64
  if negative then (-w).toInt else w.toInt

theorem mpt_signed (b : Bool) (n : BitVec 63) :
    mptValue b n = coefficient (.mpt b n) := by
  have eq : (n.zeroExtend 64).toNat = n.toNat := by
    simp [BitVec.zeroExtend,Nat.mod_eq_of_lt (show n.toNat < 2^64 by have := n.isLt; omega)]
  have lo : (n.zeroExtend 64).toInt = n.toNat := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [eq]; have := n.isLt; omega),eq]
  have msb : (n.zeroExtend 64).msb = false := by
    apply Bool.eq_false_iff.mpr
    intro high
    have := BitVec.toInt_neg_of_msb_true high
    omega
  cases b <;> simp [mptValue,coefficient,magnitude,BitVec.toInt_neg_eq_of_msb msb,lo]

theorem mpt_in_range (b : Bool) (n : BitVec 63) :
    -(maximum : Int) ≤ mptValue b n ∧ mptValue b n ≤ maximum := by
  have := mpt_bound n
  rw [mpt_signed]
  cases b <;> simp [coefficient,magnitude] <;> omega

/-- The parameter of checkAmount is signed. The upper comparison against
    kMaxMpTokenAmount then converts it back to uint64_t by C++'s usual
    arithmetic conversions. The second comparison is signed. -/
def checkAmount (w : Word) : Bool :=
  let n := w.toInt
  decide (maximum < (BitVec.ofInt 64 n).toNat) || decide (n < 0)

theorem unsigned_roundtrip (w : Word) : BitVec.ofInt 64 w.toInt = w :=
  BitVec.ofInt_toInt

theorem signed_cast (w : Word) :
    w.toInt = if w.toNat ≤ maximum then (w.toNat : Int) else (w.toNat : Int) - 2^64 := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold maximum
  split <;> split <;> omega

theorem signed_nonnegative (w : Word) :
    0 ≤ w.toInt ↔ w.toNat ≤ maximum := by
  have := w.isLt
  rw [signed_cast]
  split <;> omega

theorem checked_iff (w : Word) : checkAmount w = false ↔ w.toNat ≤ maximum := by
  simp [checkAmount,unsigned_roundtrip, signed_nonnegative,Int.not_lt]

theorem checked_msb (w : Word) : checkAmount w = w.msb := by
  apply Bool.eq_iff_iff.mpr
  rw [← Bool.not_eq_false,checked_iff,BitVec.msb_eq_true_iff_two_mul_ge]
  unfold maximum
  omega

theorem checked_exact {w : Word} (ok : checkAmount w = false) :
    w.toInt = w.toNat ∧ 0 ≤ w.toInt ∧ w.toInt ≤ maximum := by
  have h := (checked_iff w).mp ok
  rw [signed_cast,if_pos h]
  omega

theorem from_sint {n : Int} (fit : InvariantWords.fits n) :
    checkAmount (InvariantWords.word n) = false ↔ 0 ≤ n := by
  rw [checked_iff,← signed_nonnegative,InvariantWords.exact_word fit]

theorem common_mpt (b : Bool) (n : BitVec 63) :
    0 < coefficient (.mpt b n) ↔
      CommonFlight.amountOK (.mpt b 0 n.toNat) = true ∧ n.toNat ≠ 0 := by
  rw [positive_iff,CommonFlight.amount_iff]
  have := n.isLt
  cases b <;> simp <;> omega

def badOffer (o : Offer) : Bool :=
  if negative o.pays then true
  else if negative o.gets then true
  else native o.pays && native o.gets

def Fair (o : Offer) : Prop :=
  0 ≤ signed o.pays ∧ 0 ≤ signed o.gets ∧
  (native o.pays = false ∨ native o.gets = false)

def OfferOK (v : Row) : Prop :=
  (source v.1 = some 111 → Fair v.2.oldOffer) ∧
  (target v.1 = 111 → Fair v.2.newOffer)

def visitOffer (prev : Bool) (v : Row) : Bool :=
  let old := if source v.1 == some 111 then prev || badOffer v.2.oldOffer else prev
  if target v.1 == 111 then old || badOffer v.2.newOffer else old

def offers (rs : List Row) : Bool := !(rs.foldl visitOffer false)

theorem fair_iff (o : Offer) : badOffer o = false ↔ Fair o := by
  simp only [Fair,← nonnegative_iff,badOffer]
  cases negative o.pays <;> cases negative o.gets <;>
    cases native o.pays <;> cases native o.gets <;> decide

theorem nonnegative_zero (t : Token) (zero : coefficient t = 0) :
    badOffer ⟨.token t,.xrp 0⟩ = false ∧ badOffer ⟨.xrp 0,.token t⟩ = false := by
  simp [fair_iff,Fair,signed,native,zero]

theorem xrp_pair (a b : Int) : badOffer ⟨.xrp a,.xrp b⟩ = true := by
  rw [← Bool.not_eq_false,fair_iff]
  simp [Fair,native]

theorem offer_step (prev : Bool) (v : Row) :
    visitOffer prev v = false ↔ prev = false ∧ OfferOK v := by
  by_cases old : source v.1 = some 111 <;> by_cases new : target v.1 = 111 <;>
    simp [visitOffer,OfferOK,old,new,fair_iff,and_assoc]

theorem offer_fold (prev : Bool) (rs : List Row) :
    rs.foldl visitOffer prev = false ↔ prev = false ∧ ∀ v ∈ rs, OfferOK v := by
  induction rs generalizing prev with
  | nil => simp
  | cons v vs ih => simp [ih,offer_step,and_assoc]

theorem offers_iff {rs : List Row} :
    offers rs = true ↔ ∀ x ∈ rs, OfferOK x := by simp [offers,offer_fold]

theorem offers_append (xs ys : List Row) : offers (xs ++ ys) = (offers xs && offers ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [offers_iff,List.forall_mem_append,Bool.and_eq_true]

theorem offers_perm {xs ys : List Row} (p : xs.Perm ys) : offers xs = offers ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [offers_iff,p.mem_iff]

theorem offers_witness {rs : List Row} :
    offers rs = false ↔ ∃ v ∈ rs,
      (source v.1 = some 111 ∧ badOffer v.2.oldOffer = true) ∨
      (target v.1 = 111 ∧ badOffer v.2.newOffer = true) := by
  rw [← Bool.not_eq_true,offers_iff]
  simp only [Classical.not_forall,not_imp,OfferOK,← fair_iff]
  apply exists_congr
  intro v
  by_cases old : source v.1 = some 111 <;> by_cases new : target v.1 = 111 <;>
    cases p : badOffer v.2.oldOffer <;> simp [old,new,p]

theorem offers_on_keys (x : Context) (t : Attempt) (read : Key → Fields)
    (ok : StateTable.run x.base t.ops = some t.table) :
    offers (rows x t read) = true ↔ ∀ k c,
      StateCell.visit (x.base k) (t.table.item k) = some c →
      OfferOK (⟨c,t.lookups k⟩,read k) := by
  rw [offers_iff]
  constructor
  · intro all k c hit
    exact all _ ((member_iff x t read ok _).mpr ⟨k,c,hit,rfl⟩)
  · intro all v mem
    obtain ⟨k,c,hit,rfl⟩ := (member_iff x t read ok v).mp mem
    exact all k c hit

end XRPL.InvariantAmounts
