import PayBasic
import PayExtras
import PayJournal

/-! An exact test for an entire round on the account projection. -/
namespace XRPL.PayChecks
open PayRows (Roots Ordinary)
open PayBasic (Priced)
open InvariantView (Context Attempt changes)
open GuardRoute (Stage)
open InvariantDispatch (Scope Correct Allowed check)
open ProtocolExact (Journal attempt pass)
open PayGuards (Sequences)

abbrev Images := Stage → Roots

def setup (xs : Images) (height : Nat) : ProtocolInputs.Data :=
  {base := ⟨⟨height,fun s => PayGuards.obs (xs s) height s⟩,
    fun s => (PayRows.data (xs s) height).base.given s⟩}

variable {x : Context} {t : Attempt} {xs : Images} {height : Nat} {p : ResetSafety.Input}
  {s : Stage} {j : Journal} {rc : Int} {scope : Scope}

theorem policy (h : Priced x t (xs s)) :
    ProtocolIff.Policy x (setup xs height) p s t rc x.authorized ↔ Sequences x t (xs s) := by
  have base := h.toOrdinary
  have g := PayGuards.guard_iff (height := height) (s := s) base h.size rc
  constructor
  · intro ok
    exact g.mp ((GuardView.equivalent h.size).mpr ok.guards)
  intro seq
  exact ⟨PayBasic.basic h rc,(GuardView.equivalent h.size).mp (g.mpr seq),
    (JournalChecks.equivalent h.size).mp (PayJournal.checks base height p s rc),
    (ProtocolView.equivalent h.size).mp (PayExtras.checks base height p s rc)⟩

theorem good (h : Priced x (attempt j) (xs s)) :
    Correct scope (pass x (setup xs height) p s j rc x.authorized) ↔
      Sequences x (attempt j) (xs s) :=
  ProtocolExact.exact_pass.trans ((ProtocolIff.policy h.size).trans (policy h))

theorem same (h : Priced x (attempt j) (xs s)) (ok : Sequences x (attempt j) (xs s)) :
    check scope rc (pass x (setup xs height) p s j rc x.authorized) = rc :=
  (InvariantDispatch.unchanged ..).mpr (.inl ((good h).mpr ok))

theorem different (h : Priced x (attempt j) (xs s)) (bad : ¬ Sequences x (attempt j) (xs s)) :
    check scope rc (pass x (setup xs height) p s j rc x.authorized) =
      InvariantDispatch.failCode rc :=
  InvariantDispatch.failure_code (mt (good h).mp bad)

theorem decision (h : Priced x (attempt j) (xs s)) (legal : Allowed rc) :
    check scope rc (pass x (setup xs height) p s j rc x.authorized) = rc ↔
      Sequences x (attempt j) (xs s) := (InvariantDispatch.legal_iff legal).trans (good h)

end XRPL.PayChecks
