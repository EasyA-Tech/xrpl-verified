import InvariantRun

/-! Install per-view, result-sensitive finalizers without exposing a choice
    of which round, result code or ledger journal to check. -/
namespace XRPL.GuardRoute
open InvariantView (Context Attempt inspect)
open InvariantRun (InputViews)
open InvariantCommit (Plan Posted config selected result)
open InvariantDispatch (Check Correct Allowed)
open InvariantFallback (Candidate resetToFeeClaim checked firstPass applied_iff certified ResetSafe)

inductive Stage where
  | original | soft | large
  deriving DecidableEq

def round (x : Context) (p : Plan) : Stage :=
  if p.firstLarge then .large
  else if InvariantDispatch.check .full p.entry.code (config x p).tests = 147 then .soft
  else .original

def localResult (rc : Int) : Stage → Int
  | .original => rc
  | .soft => 147
  | .large => 145

variable {x : Context} {p : Plan} {a : Candidate}

theorem code (legal : Allowed p.entry.code) (safe : ResetSafe (config x p))
    (applied : result x p = .applied a) :
    a.code = localResult p.entry.code (round x p) := by
  have cert := certified legal safe applied
  obtain ⟨_,_,_,_,orig|size⟩ := applied_iff.mp applied
  · rw [orig.2] at cert ⊢
    have eq : p.firstLarge = false := orig.1
    unfold checked firstPass at cert ⊢
    simp only [round,eq,Bool.false_eq_true,if_false]
    by_cases resetNow : InvariantDispatch.check .full p.entry.code (config x p).tests = 147
    · simp only [resetNow,if_true] at cert ⊢
      exact (InvariantCommit.reset_test (.inr (by decide : (100:Int) ≤ 147)) cert).1
    simp only [if_neg resetNow] at cert ⊢
    obtain ⟨s,scope,_,good⟩ := cert
    simp at scope
    subst s
    rw [(InvariantDispatch.legal_iff legal).mpr good]
    rfl
  · rw [size.2.2.2] at cert ⊢
    have eq : p.firstLarge = true := size.1
    rw [round,if_pos eq]
    exact (InvariantCommit.reset_test (.inr (by decide : (100:Int) ≤ 145)) cert).1

def atStage (i : InputViews) : Stage → Attempt
  | .original => i.initial
  | .soft => i.soft
  | .large => i.large

abbrev Update := Stage → Attempt → Int → Check → Option Bool

def applyAt (u : Update) (s : Stage) (t : Attempt) (rc : Int) : Attempt :=
  {t with remaining := {t.remaining with finalize := u s t rc}}

def install (x : Context) (i : InputViews) (u : Update) : InputViews :=
  {i with
    initial := applyAt u .original i.initial (InvariantRun.entry x i).code
    soft := applyAt u .soft i.soft 147
    large := applyAt u .large i.large 145}

def plan (x : Context) (i : InputViews) (u : Update) :=
  InvariantRun.build x (install x i u)

theorem unchanged (x : Context) (i : InputViews) (u : Update) :
    (plan x i u).entry = InvariantRun.entry x i := rfl

theorem chosen (x : Context) (i : InputViews) (u : Update) :
    let p := plan x i u
    let s := round x p
    selected x p = applyAt u s (atStage i s) (localResult p.entry.code s) := by
  simp only [selected,round]
  split
  · rfl
  split <;> rfl

variable {i : InputViews} {u : Update}

def kept (x : Context) (i : InputViews) (u : Update) :=
  atStage i (round x (plan x i u))

theorem identify (ok : Posted x (plan x i u) a) :
    selected x (plan x i u) = applyAt u (round x (plan x i u)) (kept x i u) a.code := by
  rw [chosen,← code ok.legal ok.safe ok.applied]
  rfl

theorem same (ok : Posted x (plan x i u) a) :
    let t := kept x i u
    let f := selected x (plan x i u)
    t.ops = f.ops ∧ t.table = f.table ∧ t.lookups = f.lookups ∧
    InvariantView.records x t = InvariantView.records x f ∧
    InvariantView.changes x t = InvariantView.changes x f := by
  rw [identify ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem selected_pass (ok : Posted x (plan x i u) a) :
    ∃ scope, a.scope = some scope ∧
      Correct scope (inspect x (applyAt u (round x (plan x i u)) (kept x i u) a.code)
        a.code a.fee) := by
  rw [← identify ok]
  exact InvariantCommit.selected_pass ok

theorem retained (ok : Posted x (plan x i u) a) :
    InvariantView.Ready x (kept x i u) a.code a.fee := by
  have h := ok.ready
  rw [identify ok] at h
  exact ⟨h.execution,h.fresh,h.size,h.fields,h.feeWidth,h.authWidth,h.policy⟩

theorem from_run (ok : InvariantRun.Admissible x (install x i u))
    (posted : InvariantRun.execute x (install x i u) = .applied a) :
    Posted x (plan x i u) a := InvariantRun.from_run ok posted

end XRPL.GuardRoute
