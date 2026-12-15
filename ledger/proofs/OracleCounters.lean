import OracleLedger

/-! Finite support for the documents touched by any sequence of oracle transactions. -/
namespace XRPL.OracleCounters

open OracleLedger OracleExec OracleReserve
open Arithmetic (max32)

structure Scope where
  ids : Nat → List Nat
  unique : ∀ a, (ids a).Nodup

def total (s : World) (a : Nat) (ds : List Nat) : Int :=
  (ds.map (fun d => units (s.rows (a,d)))).sum

def other (p : Scope) (s : World) (a : Nat) : Int :=
  (s.counts a).owner - total s a (p.ids a)

def Room (p : Scope) (s : World) :=
  ∀ a, (s.counts a).Valid ∧ (s.counts a).sponsored ≤ other p s a ∧
    other p s a + 2 * (p.ids a).length ≤ (max32 : Int)

def Covered (p : Scope) (e : Event) := (slot e).2 ∈ p.ids (slot e).1

variable {s : World} {p : Scope} {e : Event} {a : Nat} {ds : List Nat}

theorem total_range (s : World) (a : Nat) (ds : List Nat) :
    0 ≤ total s a ds ∧ total s a ds ≤ (2 : Int) * ds.length := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have := units_bound (s.rows (a,d))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one] at *
    omega

theorem untouched (abs : ∀ d ∈ ds, (a,d) ≠ slot e) :
    total (step s e) a ds = total s a ds := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro d md
  rw [(frame (abs d md)).1]

theorem affected (ok : Coherent s) (nd : ds.Nodup) (mem : (slot e).2 ∈ ds) :
    total (step s e) (slot e).1 ds = total s (slot e).1 ds + change s e := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨notin, uniq⟩ := List.nodup_cons.mp nd
    have cons (t : World) : total t (slot e).1 (d::ds) =
        units (t.rows ((slot e).1,d)) + total t (slot e).1 ds := by simp [total]
    rw [cons, cons]
    rcases List.mem_cons.mp mem with eq | tail
    · subst d
      have absent : ∀ j ∈ ds, ((slot e).1,j) ≠ slot e := by
        intro j mj eq
        have t : j = (slot e).2 := congrArg Prod.snd eq
        exact notin (t ▸ mj)
      rw [untouched absent, show ((slot e).1,(slot e).2) = slot e from rfl, balance ok e]
      omega
    · have ne : ((slot e).1,d) ≠ slot e := by
        intro eq
        have : d = (slot e).2 := congrArg Prod.snd eq
        exact notin (this.symm ▸ tail)
      rw [(frame ne).1, ih uniq tail, Int.add_assoc]

theorem fits (ok : Coherent s) (r : Room p s) (m : Covered p e) :
    Fits (s.counts (slot e).1) (change s e) := by
  have bounds := total_range (step s e) (slot e).1 (p.ids (slot e).1)
  have eq := affected ok (p.unique _) m
  obtain ⟨_,lo,hi⟩ := r (slot e).1
  unfold other at lo hi
  unfold Fits
  omega

theorem exact_move (ok : Coherent s) (r : Room p s) (m : Covered p e) :
    ((step s e).counts (slot e).1).owner = ((s.counts (slot e).1).owner : Int) + change s e := by
  rw [counts_step]
  have h := (fits ok r m).1
  simp only [Counts.move]
  omega

theorem residual (ok : Coherent s) (r : Room p s) (m : Covered p e) :
    other p (step s e) = other p s := by
  funext a
  unfold other
  by_cases h : a = (slot e).1
  · subst a
    rw [exact_move ok r m, affected ok (p.unique _) m]
    omega
  · have absent : ∀ d ∈ p.ids a, (a,d) ≠ slot e := fun _ _ eq => h (congrArg Prod.fst eq)
    rw [count_frame h, untouched absent]

theorem room_step (ok : Coherent s) (r : Room p s) (m : Covered p e) : Room p (step s e) := by
  intro a
  rw [residual ok r m]
  by_cases h : a = (slot e).1
  · subst a
    rw [counts_step]
    exact ⟨moved (r _).1 (fits ok r m), (r _).2⟩
  · rw [count_frame h]
    exact r a

theorem charged_after {u : Context} {x : OracleCheck.Packet}
    (ok : Coherent s) (r : Room p s) (m : Covered p ⟨.set x,u⟩)
    (kept : Kept s ⟨.set x,u⟩)
    (lim : Activation.enabled u.rules AmendmentTable.featureSponsor.id = true →
      Unclipped (s.counts x.account) 0 ∧
      Unclipped (s.counts x.account) (change s ⟨.set x,u⟩)) :
    ∃ b, u.balance = some b ∧
      charge u.rules ((step s ⟨.set x,u⟩).counts x.account) u.fees 0 ≤ b := by
  obtain ⟨b, hb, le⟩ := (charge_matches ok kept).2
  refine ⟨b, hb, ?_⟩
  have eq : (step s ⟨.set x,u⟩).counts x.account =
      (s.counts x.account).move (change s ⟨.set x,u⟩) := counts_step
  rw [eq]
  unfold charge at *
  rw [← charge_after (r x.account).1 (fits ok r m) lim]
  exact le

end XRPL.OracleCounters
