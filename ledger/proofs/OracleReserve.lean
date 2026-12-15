import OracleCheck
import Arithmetic
import Activation

/-! OracleSet reserve adjustments, sponsor counts and checked fee arithmetic. -/
namespace XRPL.OracleReserve
open OracleCheck
open Arithmetic (max32)

structure Counts where
  owner : Nat
  sponsored : Nat := 0
  sponsoring : Nat := 0
  hasSponsor : Bool := false
  sponsoringAccounts : Nat := 0
  deriving DecidableEq, Repr

structure Fees where
  base : Int
  increment : Int
  deriving DecidableEq, Repr

def Counts.Valid (c : Counts) : Prop :=
  c.owner ≤ max32 ∧ c.sponsored ≤ c.owner ∧
  c.sponsoring ≤ max32 ∧ c.sponsoringAccounts ≤ max32

def Fees.Safe (f : Fees) : Prop :=
  0 ≤ f.base ∧ 0 ≤ f.increment ∧ f.base + f.increment ≤ 2147483648

def adjusted (c : Counts) (d : Int) : Int :=
  min 2147483647 (max (-2147483648) (d - c.sponsored + c.sponsoring))

def owners (sponsor : Bool) (c : Counts) (d : Int) : Nat :=
  if sponsor then (Arithmetic.confineOwnerCount c.owner (adjusted c d)).toNat
  else (((c.owner : Int) + d) % 4294967296).toNat

def accounts (sponsor : Bool) (c : Counts) : Nat :=
  if sponsor then min max32 ((if c.hasSponsor then 0 else 1) + c.sponsoringAccounts)
  else 1

def required (sponsor : Bool) (c : Counts) (f : Fees) (d : Int) : Int :=
  Arithmetic.reserve f.base f.increment (owners sponsor c d) (accounts sponsor c)

def checked (sponsor : Bool) (c : Counts) (f : Fees) (d : Int) : Option Int :=
  Arithmetic.checkedReserve f.base f.increment (owners sponsor c d) (accounts sponsor c)

def charge (r : Activation.Rules) (c : Counts) (f : Fees) : Int → Int :=
  required (Activation.enabled r AmendmentTable.featureSponsor.id) c f

def narrow (newCount oldCount : Nat) : Int :=
  ((BitVec.ofNat 32 newCount - BitVec.ofNat 32 oldCount).setWidth 8).toInt

def wordDelta (x : Packet) (old : Option Row) : Int :=
  narrow (OracleSeries.reserve (series x old).count)
    (match old with
     | none => 0
     | some row => OracleSeries.reserve row.data.length)

variable {x : Packet} {old : Option Row} {row : Row}
  {sponsor : Bool} {c : Counts} {f : Fees} {d : Int}

theorem narrow_exact {n m : Nat} (h : 1 ≤ n ∧ n ≤ 2) (j : m ≤ 2) :
    narrow n m = (n : Int) - m := by
  have hn : n = 1 ∨ n = 2 := by omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hn with rfl|rfl <;> rcases hm with rfl|rfl|rfl <;> decide

theorem word_exact (x : Packet) (old : Option Row) : wordDelta x old = delta x old := by
  have n := OracleSeries.reserve_bound (series x old).count
  cases old with
  | none => exact narrow_exact n (by decide : 0 ≤ 2)
  | some r => exact narrow_exact n (OracleSeries.reserve_bound r.data.length).2

theorem create_range (x : Packet) : 1 ≤ delta x none ∧ delta x none ≤ 2 := by
  have n := OracleSeries.reserve_bound (series x none).count
  simp only [delta]
  omega

theorem update_range (x : Packet) (row : Row) :
    -1 ≤ delta x (some row) ∧ delta x (some row) ≤ 1 := by
  have n := OracleSeries.reserve_bound (series x (some row)).count
  have m := OracleSeries.reserve_bound row.data.length
  simp only [delta]
  omega

theorem delta_range (x : Packet) (old : Option Row) :
    -1 ≤ delta x old ∧ delta x old ≤ 2 := by
  cases old with
  | none => have := create_range x; omega
  | some r => have := update_range x r; omega

theorem create_threshold (good : OracleSeries.test false x.data = true) :
    delta x none = if x.data.length > 5 then 2 else 1 := by
  simp [delta,series,OracleSeries.create_plan good,OracleSeries.reserve]
  split <;> rfl

theorem update_threshold :
    (delta x (some row) = 1 ↔ row.data.length ≤ 5 ∧ 5 < (series x (some row)).count) ∧
    (delta x (some row) = -1 ↔ 5 < row.data.length ∧ (series x (some row)).count ≤ 5) ∧
    (delta x (some row) = 0 ↔
      (row.data.length ≤ 5 ↔ (series x (some row)).count ≤ 5)) := by
  simp only [delta,OracleSeries.reserve]
  split <;> split <;> omega

theorem confine (valid : c.Valid) (d : Int) :
    owners true c d = (min 4294967295 (max 0 ((c.owner : Int) + adjusted c d))).toNat := by
  have bound := valid.1
  unfold max32 at bound
  have range : -2147483648 ≤ adjusted c d ∧ adjusted c d ≤ 2147483647 := by
    unfold adjusted
    omega
  simp [owners,Arithmetic.confine_exact (c := c.owner) (by omega) range]

theorem limits (valid : c.Valid) (sponsor : Bool) (d : Int) :
    owners sponsor c d ≤ max32 ∧ accounts sponsor c ≤ max32 := by
  cases sponsor
  · simp [owners,accounts,max32]
    omega
  · rw [confine valid]
    simp [accounts,max32]
    omega

theorem checked_exact (valid : c.Valid) (safe : f.Safe) (sponsor : Bool) (d : Int) :
    checked sponsor c f d = some (required sponsor c f d) :=
  (Arithmetic.reserve_all_counts_iff safe.1 safe.2.1).mpr safe.2.2 _ _
    (limits valid sponsor d).1 (limits valid sponsor d).2

theorem checked_iff (hb : 0 ≤ f.base) (hi : 0 ≤ f.increment) :
    checked sponsor c f d = some (required sponsor c f d) ↔
      required sponsor c f d ≤ Arithmetic.hi :=
  Arithmetic.reserve_success _ _ hb hi

theorem plain (h : 0 ≤ (c.owner : Int) + d ∧ (c.owner : Int) + d ≤ max32) :
    required false c f d = f.base + f.increment * ((c.owner : Int) + d) := by
  unfold max32 at h
  have hw : (((c.owner : Int) + d) % 4294967296).toNat = ((c.owner : Int) + d).toNat := by
    rw [Int.emod_eq_of_lt h.1 (by omega)]
  simp [required,Arithmetic.reserve,owners,accounts,hw,Int.toNat_of_nonneg h.1]

theorem plain_change (valid : c.Valid)
    (h : 0 ≤ (c.owner : Int) + d ∧ (c.owner : Int) + d ≤ max32) :
    required false c f d = required false c f 0 + f.increment * d := by
  have range := valid.1
  rw [plain h,plain (by omega),Int.mul_add,Int.add_zero,Int.add_assoc]

def Counts.move (c : Counts) (d : Int) : Counts :=
  {c with owner := ((c.owner : Int) + d).toNat}

def Fits (c : Counts) (d : Int) : Prop :=
  (c.sponsored : Int) ≤ (c.owner : Int) + d ∧ (c.owner : Int) + d ≤ max32

def Unclipped (c : Counts) (d : Int) : Prop :=
  -2147483648 ≤ d - c.sponsored + c.sponsoring ∧
  d - c.sponsored + c.sponsoring ≤ 2147483647

theorem moved (valid : c.Valid) (fit : Fits c d) : (c.move d).Valid := by
  simp only [Counts.Valid,Counts.move,Fits] at *
  omega

theorem charge_after (valid : c.Valid) (fit : Fits c d)
    (ok : sponsor = true → Unclipped c 0 ∧ Unclipped c d) :
    required sponsor c f d = required sponsor (c.move d) f 0 := by
  have hv := moved valid fit
  have h : 0 ≤ (c.owner : Int) + d ∧ (c.owner : Int) + d ≤ max32 :=
    ⟨Int.le_trans (Int.ofNat_nonneg _) fit.1,fit.2⟩
  cases sponsor
  · rw [plain h,plain (by have := hv.1; omega)]
    simp [Counts.move,Int.toNat_of_nonneg h.1]
  · have both := ok rfl
    have a : accounts true c = accounts true (c.move d) := rfl
    have o : owners true c d = owners true (c.move d) 0 := by
      rw [confine valid,confine hv]
      simp only [adjusted,Counts.move,Int.toNat_of_nonneg h.1]
      unfold Unclipped at both
      omega
    rw [required,required,a,o]

theorem checked_word (valid : c.Valid) (safe : f.Safe) (sponsor : Bool) :
    checked sponsor c f (wordDelta x old) = some (required sponsor c f (delta x old)) := by
  rw [word_exact,checked_exact valid safe]

variable {close : Nat} {balance : Option Int} {b : Int}

theorem claim_checked (valid : c.Valid) (safe : f.Safe) :
    claim x old close balance (required sponsor c f) = 0 ↔
    ∃ value cost, balance = some value ∧ Ready x old close ∧
      0 < (series x old).count ∧ (series x old).count ≤ 10 ∧
      checked sponsor c f (wordDelta x old) = some cost ∧ cost ≤ value := by
  simp only [claim_iff,checked_word valid safe,Option.some.injEq,Ready,and_assoc]
  constructor
  · rintro ⟨value,h,t,g,p,lo,hi,le⟩
    exact ⟨value,_,h,t,g,p,lo,hi,rfl,le⟩
  · rintro ⟨value,_,h,t,g,p,lo,hi,rfl,le⟩
    exact ⟨value,h,t,g,p,lo,hi,le⟩

theorem threshold (ready : Ready x old close)
    (room : 0 < (series x old).count ∧ (series x old).count ≤ 10)
    (reserve : Int → Int) :
    claim x old close (some (reserve (delta x old))) reserve = 0 ∧
    claim x old close (some (reserve (delta x old) - 1)) reserve = 141 := by
  exact ⟨claim_some_iff.mpr ⟨ready.1,ready.2.1,ready.2.2,room.1,room.2,Int.le_refl _⟩,
    claim_low.mpr ⟨_,rfl,ready,room.1,room.2,by omega⟩⟩

theorem affordable_after (valid : c.Valid) (fit : Fits c (delta x old))
    (ok : sponsor = true → Unclipped c 0 ∧ Unclipped c (delta x old))
    (pass : claim x old close (some b) (required sponsor c f) = 0) :
    required sponsor (c.move (delta x old)) f 0 ≤ b := by
  rw [← charge_after valid fit ok]
  exact (claim_some_iff.mp pass).2.2.2.2.2


end XRPL.OracleReserve
