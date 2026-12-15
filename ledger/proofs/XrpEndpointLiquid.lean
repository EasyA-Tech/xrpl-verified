import XrpEndpoint
import Exchange

/-! xrpLiquid on post-hook owner counts and balance. Counts saturate at
uint32 bounds before and after applying an endpoint adjustment. -/
namespace XRPL.XrpEndpointLiquid
open XrpEndpoint (Context Step build amount move validate)

structure View where
  present : Bool
  pseudo : Bool
  sponsored : Bool
  sponsoringAccounts : Nat
  owner : Nat
  sponsoredOwner : Nat
  sponsoringOwner : Nat
  balance : Nat
  base : Nat
  increment : Nat
  deriving DecidableEq, Repr

def clamp (x : Nat) := min x (2^32 - 1)

def owners (v : View) := clamp (v.owner + v.sponsoringOwner - v.sponsoredOwner)
def accounts (v : View) := clamp (v.sponsoringAccounts + if v.sponsored then 0 else 1)

def confine (x : Nat) (adjustment : Int) := clamp ((x : Int) + adjustment).toNat

def reserve (v : View) (adjustment : Int) : Nat :=
  if v.pseudo then 0
  else v.base * accounts v + v.increment * confine (owners v) adjustment

def liquid (v : View) (adjustment : Int) : Nat :=
  if v.present then v.balance - reserve v adjustment else 0

def drops (v : View) (s : Step) (requested : Nat) : Nat :=
  amount s (liquid v s.adjustment) requested

variable {x n : Nat} {v : View} {s : Step} {d : Int}

theorem clamp_width (x : Nat) : clamp x < 2^32 := by unfold clamp; omega

theorem confine_word (width : x < 2^32) (signed : -(2^31) ≤ d ∧ d < 2^31) :
    let result := (((x : Int) + d) % 2^32).toNat
    confine x d = if 0 < d then (if result < x then 2^32-1 else result)
      else (if x < result then 0 else result) := by
  simp only [confine,clamp]
  split <;> split <;> omega

theorem ordinary (v : View) : confine (owners v) 0 = owners v := by
  have cap := clamp_width (v.owner + v.sponsoringOwner - v.sponsoredOwner)
  unfold confine owners
  simp only [Int.add_zero,Int.toNat_ofNat]
  exact Nat.min_eq_left (by omega)

theorem reduction (v : View) : confine (owners v) (-1) = owners v - 1 := by
  have w : owners v < 2^32 := clamp_width _
  unfold confine clamp
  omega

theorem reduction_value (e : v.pseudo = false) (one : 0 < owners v) :
    reserve v (-1) + v.increment = reserve v 0 := by
  have h : owners v = (owners v - 1) + 1 := by omega
  simp only [reserve,e,reduction,ordinary,Bool.false_eq_true,if_false]
  conv => rhs; rhs; rhs; rw [h]
  rw [Nat.mul_succ,Nat.add_assoc]

theorem reserve_bounds (v : View) :
    reserve v (-1) ≤ reserve v 0 ∧ reserve v 0 ≤ reserve v (-1) + v.increment := by
  cases h : v.pseudo
  · by_cases w : 0 < owners v
    · have := reduction_value h w
      omega
    have empty : owners v = 0 := by omega
    simp [reserve,h,empty,confine,clamp]
  simp [reserve,h]

theorem extra (v : View) :
    liquid v 0 ≤ liquid v (-1) ∧ liquid v (-1) ≤ liquid v 0 + v.increment := by
  have := reserve_bounds v
  unfold liquid
  split <;> omega

theorem crossing (c : Context) (v : View) (n : Nat) :
    drops v (build {c with crossing := false}) n ≤ drops v (build c) n ∧
    drops v (build c) n ≤ drops v (build {c with crossing := false}) n + v.increment := by
  have := extra v
  simp only [drops,amount,build,Bool.false_and,Bool.false_eq_true,if_false]
  repeat' first | split | omega

theorem available (v : View) (d : Int) : liquid v d ≤ v.balance := by
  unfold liquid
  split <;> omega

theorem limited (src : s.last = false) : drops v s n ≤ v.balance ∧ drops v s n ≤ n := by
  have := available v s.adjustment
  simp [drops,amount,src]
  omega

theorem exchange_liquid (present : v.present = true) :
    Exchange.liquid v.balance (reserve v d) = ((liquid v d) : Int) := by
  rw [liquid,if_pos present,Exchange.liquid]
  split <;> omega

theorem transfer (present : v.present = true) (sent : Bool) (cache : Option Nat) :
    let m := move s (liquid v s.adjustment) n sent cache
    Exchange.xrpEndpoint s.last sent v.balance (reserve v s.adjustment) n =
      (Int.ofNat m.1,Int.ofNat m.1) := by
  simp only [Exchange.xrpEndpoint,exchange_liquid present,move,amount]
  cases sent <;> cases s.last <;> simp
  omega

theorem validation (present : v.present = true) (cache : Option Nat) :
    Exchange.validForward s.last (cache.map Int.ofNat) v.balance (reserve v s.adjustment) n =
      Prod.map id Int.ofNat (validate s (liquid v s.adjustment) n cache) := by
  cases cache <;> cases h : s.last <;>
    simp [Exchange.validForward,exchange_liquid present,validate,h]
  split <;> rfl

theorem maximal (present : v.present = true) (source : s.last = false) :
    min v.balance (reserve v s.adjustment) ≤ v.balance - drops v s n ∧
    ∀ x, x ≤ n → x + min v.balance (reserve v s.adjustment) ≤ v.balance → x ≤ drops v s n := by
  have old := Exchange.xrp_source (Int.ofNat_nonneg v.balance)
    (Int.ofNat_nonneg (reserve v s.adjustment)) (Int.ofNat_nonneg n)
  simp only [Exchange.xrpEndpoint,exchange_liquid present,Bool.false_eq_true,if_false,if_true] at old
  simp only [drops,amount,source,Bool.false_eq_true,if_false]
  constructor
  · have bound := old.2.2.2.2.1
    omega
  intro x h cap
  have := old.2.2.2.2.2 ((x : Int)) (by omega) (by omega)
  omega

end XRPL.XrpEndpointLiquid
