import PoolPostPayment

namespace XRPL.PoolPostWords
open PoolPostRows
open MptEndpoint (ceiling)

def nativeLimit : Nat := 10^17

def Bounded (r : Rows) : Prop :=
  r.payer.row.balance + r.pool.row.balance ≤ nativeLimit ∧
  (reserves r).b + r.receiver ≤ r.tokens.outstanding ∧
  r.tokens.outstanding ≤ r.tokens.maximum.getD ceiling ∧
  r.tokens.maximum.getD ceiling ≤ ceiling

variable {r v : Rows} {x y : Nat}

theorem preserve (h : Bounded r) (eq : Conserved r v) : Bounded v := by
  unfold Bounded
  rw [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
  exact h

def word (x : Nat) := BitVec.ofNat 64 x

def represents (w : BitVec 64) (n : Nat) := w.toNat = n ∧ w.toInt = (n:Int)

theorem represent {w : BitVec 64} {n : Nat} (h : n ≤ ceiling) (same : w.toNat = n) :
    represents w n := by
  unfold ceiling at h
  refine ⟨same,?_⟩
  rw [BitVec.toInt_eq_toNat_cond,same,if_pos (by omega)]

theorem addition {a b n : Nat} (eq : a+b = n) (h : n ≤ ceiling) :
    represents (word a + word b) n := by
  apply represent h
  unfold ceiling at h
  rw [BitVec.toNat_add,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^64 by omega),Nat.mod_eq_of_lt (show b < 2^64 by omega),
    eq,Nat.mod_eq_of_lt (by omega)]

theorem subtraction {a b n : Nat} (eq : n+b = a) (h : a ≤ ceiling) :
    represents (word a - word b) n := by
  have lim : n ≤ ceiling := by omega
  apply represent lim
  unfold ceiling at h
  rw [BitVec.toNat_sub,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^64 by omega),Nat.mod_eq_of_lt (show b < 2^64 by omega),
    show 2^64-b+a = 2^64+n by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

def Words (r v : Rows) (x y : Nat) : Prop :=
  represents (word r.payer.row.balance - word x) v.payer.row.balance ∧
  represents (word r.pool.row.balance + word x) v.pool.row.balance ∧
  represents (word (reserves r).b - word y) (reserves v).b ∧
  represents (word r.receiver + word y) v.receiver ∧
  represents (word r.tokens.outstanding - word y) (r.tokens.outstanding-y) ∧
  represents (word (r.tokens.outstanding-y) + word y) v.tokens.outstanding

theorem amounts (h : Bounded r) (eq : Exact r v x y) :
    x ≤ nativeLimit ∧ y ≤ ceiling ∧ v.pool.row.balance ≤ nativeLimit ∧
    v.receiver ≤ ceiling ∧ y ≤ r.tokens.outstanding := by
  unfold Bounded at h
  unfold Exact at eq
  omega

theorem words (h : Bounded r) (eq : Exact r v x y) : Words r v x y := by
  obtain ⟨_,_,pool,receiver,bound⟩ := amounts h eq
  obtain ⟨debit,credit,give,take,out,_⟩ := eq
  unfold Bounded at h
  have size : nativeLimit ≤ ceiling := by decide
  exact ⟨subtraction debit (by omega),addition credit.symm (by omega),
    subtraction give (by omega),addition take.symm receiver,
    subtraction (Nat.sub_add_cancel bound) (by omega),
    addition ((Nat.sub_add_cancel bound).trans out.symm) (by omega)⟩

end XRPL.PoolPostWords
