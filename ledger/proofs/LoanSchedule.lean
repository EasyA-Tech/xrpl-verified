import FieldPolicy
import FreezeLines

/-! Date arithmetic and flag projections used by ValidLoan. -/
namespace XRPL.LoanSchedule
open FixedTable (sfStartDate sfPaymentInterval sfRedemptionDate sfVaultKind sfLoanScale)
open FieldPolicy (read flags over defaulted)
open AmountWalk (Tree)

abbrev U32 := BitVec 32
abbrev U64 := BitVec 64
abbrev Index := BitVec 256

def sfNextPaymentDueDate : Nat := 2*65536 + 58
def sfPaymentRemaining : Nat := 2*65536 + 59

def uint (t : Tree) (code : Nat) : U32 := BitVec.ofNat 32 ((read t code).getD 0)
def index (t : Tree) (code : Nat) : Index := BitVec.ofNat 256 ((read t code).getD 0)
def start (t : Tree) := uint t sfStartDate
def interval (t : Tree) := uint t sfPaymentInterval
def remaining (t : Tree) := uint t sfPaymentRemaining
def due (t : Tree) := uint t sfNextPaymentDueDate
def redemption (t : Tree) := uint t sfRedemptionDate
def scale (t : Tree) := (uint t sfLoanScale).toInt
def closed (t : Tree) := BitVec.ofNat 8 ((read t sfVaultKind).getD 0) == 1
def overpayment (t : Tree) := over t != 0
def impaired (t : Tree) := (flags t &&& 0x00020000#32) != 0

theorem flag_bits (t : Tree) :
    defaulted t = (flags t).getLsbD 16 ∧ impaired t = (flags t).getLsbD 17 ∧
    overpayment t = (flags t).getLsbD 18 :=
  ⟨FreezeLines.masked_bit (flags t) 16 (by decide),
   FreezeLines.masked_bit (flags t) 17 (by decide),
   FreezeLines.masked_bit (flags t) 18 (by decide)⟩

theorem missing_due {t : Tree} (h : read t sfNextPaymentDueDate = none) : due t = 0 := by
  simp [due,uint,h]

theorem missing_remaining {t : Tree} (h : read t sfPaymentRemaining = none) :
    remaining t = 0 := by simp [remaining,uint,h]

theorem kind_iff {t : Tree} (width : ∀ n ∈ read t sfVaultKind, n < 256) :
    closed t = true ↔ read t sfVaultKind = some 1 := by
  unfold closed
  cases h : read t sfVaultKind with
  | none => decide
  | some n =>
    have small : n < 2^8 := width n h
    have eq : BitVec.ofNat 8 n = 1 ↔ n = 1 := by
      constructor
      · intro hn
        have val := congrArg BitVec.toNat hn
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at val
        exact val
      · rintro rfl; rfl
    simp only [Option.getD_some,beq_iff_eq,eq,Option.some.injEq]

def widen (v : U32) : U64 := BitVec.ofNat 64 v.toNat

def finalTime (s i n : U32) : U64 := widen s + widen i * widen n + 60
def maturity (t : Tree) := (start t).toNat + (interval t).toNat * (remaining t).toNat
def inTime (t v : Tree) := decide (finalTime (start t) (interval t) (remaining t) ≤
  widen (redemption v))

theorem widen_nat (v : U32) : (widen v).toNat = v.toNat := by
  rw [widen,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := v.isLt
  omega

theorem finish_lt (s i n : U32) : s.toNat + i.toNat * n.toNat + 60 < 2^64 := by
  have a := s.isLt
  have b := i.isLt
  have c := n.isLt
  have prod := Nat.mul_le_mul (show i.toNat ≤ 2^32-1 by omega)
    (show n.toNat ≤ 2^32-1 by omega)
  omega

theorem finish_exact (s i n : U32) :
    (finalTime s i n).toNat = s.toNat + i.toNat * n.toNat + 60 := by
  have h := finish_lt s i n
  have p : i.toNat * n.toNat < 2^64 := by omega
  have u : s.toNat + i.toNat * n.toNat < 2^64 := by omega
  rw [finalTime,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,
    widen_nat,widen_nat,widen_nat,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt u,
    show (60 : U64).toNat = 60 by decide,Nat.mod_eq_of_lt h]

theorem timing {t v : Tree} :
    inTime t v = true ↔ maturity t + 60 ≤ (redemption v).toNat := by
  rw [inTime,decide_eq_true_eq,BitVec.le_def,finish_exact,widen_nat]
  rfl

theorem redemption_bound {t v : Tree} (h : inTime t v = true) :
    (start t).toNat + 60 ≤ (redemption v).toNat ∧ maturity t < (redemption v).toNat := by
  have ht := timing.mp h
  unfold maturity at *
  omega

theorem maturity_mono {a b : Tree}
    (sameStart : start a = start b) (sameInterval : interval a = interval b)
    (decr : (remaining b).toNat ≤ (remaining a).toNat) : maturity b ≤ maturity a := by
  unfold maturity
  rw [sameStart,sameInterval]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ decr) _

def advances (before after span : U32) :=
  if after ≤ before then false
  else if span == 0 then false
  else (after - before) % span == 0

def Progress (before after span : U32) : Prop :=
  0 < span.toNat ∧ ∃ n : Nat, 0 < n ∧ after.toNat = before.toNat + span.toNat * n

variable {a b span : U32}

theorem advances_iff : advances a b span = true ↔ Progress a b span := by
  have zero (w : U32) : w = 0 ↔ w.toNat = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases le : b ≤ a
  · have cmp := BitVec.le_def.mp le
    rw [advances,if_pos le]
    constructor
    · intro no; cases no
    · rintro ⟨pos,n,hn,eq⟩
      have := Nat.mul_pos pos hn
      omega
  have cmp : a.toNat < b.toNat := Nat.lt_of_not_ge (mt BitVec.le_def.mpr le)
  have rev := BitVec.le_def.mpr (Nat.le_of_lt cmp)
  by_cases z : span = 0
  · subst span
    simp [advances,le,Progress]
  have pos : 0 < span.toNat := Nat.pos_of_ne_zero (mt (zero _).mpr z)
  rw [advances,if_neg le,if_neg (mt beq_iff_eq.mp z),beq_iff_eq,zero,BitVec.toNat_umod,
    BitVec.toNat_sub_of_le rev]
  constructor
  · intro divisible
    obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero divisible
    have nz : 0 < n := by
      by_cases h : n = 0
      · rw [h,Nat.mul_zero] at hn; omega
      · omega
    exact ⟨pos,n,nz,by omega⟩
  · rintro ⟨_,n,_,hn⟩
    exact Nat.mod_eq_zero_of_dvd ⟨n,by omega⟩

theorem due_growth (h : Progress a b span) :
    a.toNat + span.toNat ≤ b.toNat ∧ a.toNat < b.toNat := by
  obtain ⟨p,n,hn,eq⟩ := h
  have sl := Nat.mul_le_mul_left span.toNat (show 1 ≤ n from hn)
  rw [Nat.mul_one] at sl
  omega

theorem multiple_unique {m n : Nat} (h : Progress a b span)
    (hm : b.toNat = a.toNat + span.toNat*m) (hn : b.toNat = a.toNat + span.toNat*n) :
    m = n := by
  have pos := h.1
  by_cases small : m < n
  · have := Nat.mul_lt_mul_of_pos_left small pos; omega
  by_cases big : n < m
  · have := Nat.mul_lt_mul_of_pos_left big pos; omega
  omega

end XRPL.LoanSchedule
