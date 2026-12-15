import DelegateReserve

/-! Owner counter projections. Effective reserve sponsorship and the stamped
    sponsor agree for a non-pseudo owner with a readable sponsor root. -/
namespace XRPL.DelegateOwner
open DelegateSet
open DelegateReserve (effective stamp requested reserve Budget)
open Arithmetic (confineOwnerCount confine_exact)
open OracleReserve (Counts required)

variable {r : Activation.Rules} {tx : CommonFlight.Tx} {b : Budget} {s : Nat}
    {old : Option Row} {z : Result} {x : Packet} {f : Facts}

theorem stamp_matches (ordinary : b.ownerPseudo = false)
    (ok : reserve r tx b = 0) : stamp tx b = effective tx b := by
  cases h : requested tx with
  | none => simp [stamp,effective,ordinary,h]
  | some id =>
    cases root : b.accounts id with
    | none => simp [reserve,effective,h,root,ordinary] at ok
    | some a => simp [stamp,effective,ordinary,h,root]

def sponsored (s : Nat) (old : Option Row) : Int :=
  if old.bind Row.sponsor = some s then 1 else 0

def liable (old : Option Row) (z : Result) : Option Nat :=
  if 0 < z.delta then z.row.bind Row.sponsor else old.bind Row.sponsor

def movement (s : Nat) (old : Option Row) (z : Result) : Int :=
  if liable old z = some s then z.delta else 0

theorem sponsor_accounting (h : Effect x f old z) (s : Nat) :
    sponsored s z.row = sponsored s old + movement s old z := by
  cases h <;> simp [sponsored,movement,liable,fail,create]
  split <;> decide

/-- The relationship counter is consumed only on a positive assignment. -/
def remaining (n : Nat) (d : Int) : Int :=
  if 0 < d then confineOwnerCount n (-d) else n

theorem no_refund (n : Nat) (h : z.delta ≤ 0) :
    remaining n (movement s old z) = n := by
  unfold remaining movement
  split <;> simp_all [Int.not_lt.mpr h]

theorem consume {n : Nat} (limit : 1 ≤ n ∧ n ≤ 4294967295)
    (sponsored : liable old z = some s) (born : z.delta = 1) :
    remaining n (movement s old z) = (n : Int) - 1 := by
  simp only [movement,sponsored,if_true,born,remaining]
  rw [if_pos (by decide),confine_exact (by omega) (by decide)]
  omega

theorem narrow (h : Effect x f old z) :
    -1 ≤ z.delta ∧ z.delta ≤ 1 := by
  cases h <;> simp [fail]

theorem move {n : Nat} {d : Int} (range : n ≤ 4294967295)
    (small : -1 ≤ d ∧ d ≤ 1) (fits : 0 ≤ (n : Int) + d ∧ (n : Int) + d ≤ 4294967295) :
    confineOwnerCount n d = (n : Int) + d := by
  rw [confine_exact (by omega) (by omega)]
  omega

theorem changed {n : Nat} (h : Effect x f old z) (range : n ≤ 4294967295)
    (fits : 0 ≤ (n : Int) + z.delta ∧ (n : Int) + z.delta ≤ 4294967295) :
    confineOwnerCount n z.delta = (n : Int) + units z.row - units old := by
  rw [move range (narrow h) fits]
  cases h <;> simp [units,fail] <;> omega

theorem sponsor_changed {n : Nat} (h : Effect x f old z) (range : n ≤ 4294967295)
    (fits : 0 ≤ (n : Int) + movement s old z ∧ (n : Int) + movement s old z ≤ 4294967295) :
    confineOwnerCount n (movement s old z) = (n : Int) + sponsored s z.row - sponsored s old := by
  have bound : -1 ≤ movement s old z ∧ movement s old z ≤ 1 := by
    unfold movement
    split
    · exact narrow h
    · decide
  rw [move range bound fits,sponsor_accounting h s]
  omega

def sponsorAfter (c : Counts) : Counts := {c with sponsoring := c.sponsoring+1}
def ownerAfter (c : Counts) : Counts := {c with owner := c.owner+1, sponsored := c.sponsored+1}

theorem charged_to_sponsor (c : Counts) (fees : OracleReserve.Fees) :
    required true c fees 1 = required true (sponsorAfter c) fees 0 := by
  have eq : OracleReserve.adjusted c 1 = OracleReserve.adjusted (sponsorAfter c) 0 := by
    simp [OracleReserve.adjusted,sponsorAfter]
    omega
  simp only [required,OracleReserve.owners,eq]
  rfl

theorem owner_unchanged {c : Counts} (fees : OracleReserve.Fees)
    (valid : c.Valid) (room : c.owner < Arithmetic.max32)
    (range : OracleReserve.Unclipped c 0 ∧ OracleReserve.Unclipped (ownerAfter c) 0) :
    required true c fees 0 = required true (ownerAfter c) fees 0 := by
  have newValid : (ownerAfter c).Valid := by
    simp only [OracleReserve.Counts.Valid,ownerAfter] at valid ⊢
    omega
  have owners : OracleReserve.owners true c 0 = OracleReserve.owners true (ownerAfter c) 0 := by
    rw [OracleReserve.confine valid,OracleReserve.confine newValid]
    simp only [OracleReserve.Unclipped,ownerAfter,OracleReserve.adjusted] at range ⊢
    omega
  simp only [required,owners]
  rfl

theorem sponsor_affords_after (on : Activation.enabled r AmendmentTable.featureSponsor.id = true)
    (sponsor : effective tx b = some s)
    (ok : reserve r tx b = 0) : ∃ a, b.accounts s = some a ∧
    required true (sponsorAfter a.counts) b.fees 0 ≤ a.balance := by
  have paid := (DelegateReserve.reserve_iff (fun _ _ => on)).mp ok
  simp only [DelegateReserve.Affordable,sponsor] at paid
  obtain ⟨a,h,_,balance⟩ := paid
  exact ⟨a,h,by rwa [← charged_to_sponsor]⟩


end XRPL.DelegateOwner
