import OfferDetach
import InvariantFallback

/-! Link direct cancellation to the ordinary outer outcome.
    The initial metadata-cap override and any subsequent independent
    cleanup calls are excluded from the ordinary-outcome equivalence. -/
namespace XRPL.OfferRollback
open OfferCancel
open OfferDetach (Remove trial result clean commit)
open InvariantFallback (Reset Config Candidate Outcome enter)
open InvariantDispatch (Correct)

structure Context where
  fee : Int
  changes : Nat
  failHard : Bool
  retry : Bool
  reset : Reset
  config : Config

def start (c : Context) (z : Int) := enter z c.fee c.changes c.failHard c.retry c.reset

def endState (c : Context) (z : Int) := InvariantFallback.run (start c z) c.config

/-- The stage that kept the original view, excluding a protocol-only retry. -/
def original (c : Context) (z : Int) :=
  match endState c z with
  | .applied candidate => candidate.code == 0 && decide (candidate.scope = some InvariantDispatch.Scope.full)
  | _ => false

variable {c : Context} {z : Int} {b : Candidate}

theorem ordinary (small : c.changes ≤ 5200) (bound : z ≤ 0) :
    start c z = ⟨z,c.fee,z == 0⟩ := by
  have off : InvariantFallback.special z = false := by
    simp [InvariantFallback.special]
    omega
  have low : ¬100 ≤ z := by omega
  simp [start,enter,Nat.not_lt.mpr small,off,low]

theorem outcome (small : c.changes ≤ 5200) (negative : z < 0) :
    endState c z = .exclude z := by
  have ne : z ≠ 0 := by omega
  rw [endState,ordinary small (by omega)]
  simp [InvariantFallback.run,ne]

theorem passed (small : c.changes ≤ 5200) (bound : z ≤ 0)
    (ok : endState c z = .applied b) :
    z = 0 ∧ c.config.dry = false := by
  obtain ⟨can,_,_,dry,_⟩ := InvariantFallback.applied_iff.mp ok
  rw [ordinary small bound] at can
  exact ⟨eq_of_beq can,dry⟩

theorem kept (small : c.changes ≤ 5200) (positive : 0 ≤ c.fee)
    (fits : c.config.firstLarge = false) (live : c.config.dry = false)
    (good : Correct .full c.config.tests) : original c 0 = true := by
  have entry := ordinary (z := 0) small (by decide)
  have ok := InvariantFallback.keep_original (e := start c 0) (f := c.config)
    (by rw [entry]; rfl) (by rw [entry]; exact Or.inl rfl) (by rw [entry]; exact (by decide : (0 : Int) ≠ 147))
    (by rw [entry]; exact positive) fits live good
  rw [original,endState,ok,entry]
  rfl

theorem clean_ordinary {α : Type} {rm : Remove α} {s : α} {r : Row}
    (small : c.changes ≤ 5200) :
    clean rm s r (original c (result rm s r).code) := by
  intro h
  by_cases ok : (result rm s r).code = 0
  · exact ok
  obtain ⟨_,_,bad,_⟩ := failed_delete (old := some r) (bits := (trial rm s r).bits) ok
  change (result rm s r).code = -195 at bad
  rw [bad,original,outcome small (by decide)] at h
  contradiction

theorem rolled_back {α : Type} {rm : Remove α} {s : α} {r : Row}
    (small : c.changes ≤ 5200) (error : (result rm s r).code ≠ 0) :
    commit (original c (result rm s r).code) s (trial rm s r) = s :=
  OfferDetach.no_keep (clean_ordinary small) error

end XRPL.OfferRollback
