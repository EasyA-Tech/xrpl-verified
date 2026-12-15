import ProtocolIff

/-! Finite traces of normal-returning dispatches. Retained steps and
    bypassed results share the transaction engine's actual journal choice. -/
namespace XRPL.ProtocolHistory
open ProtocolInputs (Data earlier)
open ProtocolView (model compiled Width Inputs input view)
open ProtocolExecution (Request inputs)
open InvariantView (Context)
open InvariantCommit (support target result didCommit)
open InvariantFallback (Candidate)
open EntryHistory (Image after)
open StateTable (Base)
open SHAMap (Key)

structure Step where
  x : Context
  d : Data
  q : Request

def prepared (e : Step) := inputs e.q
def plan (e : Step) := model e.x e.d (prepared e)
def output (e : Step) := result e.x (plan e)
def post (e : Step) (v : Image) :=
  after e.x (earlier e.d) (input e.x e.d (prepared e)) v

def verified (e : Step) :=
  ∀ a, output e = .applied a →
  ProtocolIff.Policy e.x e.d e.q.payer (GuardRoute.round e.x (plan e))
    (view e.x e.d (prepared e)) a.code a.fee ∧
  (∀ keys hd, ProtocolExecution.Certificate e.x e.d (prepared e) a keys hd)

inductive Trace : List Step → Base → Image → Base → Image → List Key → Int → Int → Prop where
  | nil (b v) : Trace [] b v b v [] 0 0
  | skip {e es v u w ks f b}
      (no : didCommit (output e) = false)
      (tail : Trace es e.x.base v u w ks f b) :
      Trace (e :: es) e.x.base v u w ks ((output e).burn false + f) b
  | cons {e es a v u w ks f b}
      (go : InvariantRun.execute e.x (compiled e.x e.d (prepared e)) = .applied a)
      (width : Width e.x e.d (prepared e))
      (pre : Inputs e.x e.d (prepared e))
      (on : AmountWalk.enforce e.x.rules = true)
      (tail : Trace es (target e.x (plan e) a) (post e v) u w ks f b) :
      Trace (e :: es) e.x.base v u w (support e.x (plan e) a ++ ks)
        ((output e).burn false + f) (e.x.authorized+b)

variable {b u : Base} {v w : Image} {es : List Step} {ks : List Key} {fees auth : Int}

theorem project (h : Trace es b v u w ks fees auth) : EntryHistory.History b v u w ks fees auth := by
  induction h with
  | nil => exact .nil _ _
  | @skip e _ _ _ _ _ _ _ no _ ih =>
    exact .skip (x := e.x) (d := earlier e.d) (i := input e.x e.d (prepared e)) no ih
  | @cons e _ _ _ _ _ _ _ _ go width pre on _ ih =>
    exact .cons (x := e.x) (d := earlier e.d) (i := input e.x e.d (prepared e)) go width pre on ih

theorem every (h : Trace es b v u w ks fees auth) : ∀ e ∈ es, verified e := by
  induction h with
  | nil => simp
  | @skip e _ _ _ _ _ _ _ no _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | mem
    · intro a ha; rw [ha] at no; contradiction
    exact ih y mem
  | @cons e _ a _ _ _ _ _ _ go width pre _ _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | mem
    · intro z hz
      rw [ProtocolView.substitute width] at go
      have eq := hz.symm.trans go
      cases eq
      exact ⟨ProtocolIff.retained (ProtocolExecution.certified pre go [] 0).selected,
             ProtocolExecution.certified pre go⟩
    exact ih y mem

theorem reconciliation (h : Trace es b v u w ks fees auth)
    (prior : GuardState.Sound b) (fields : EntryHistory.Sound b v) (extra : List Key) :
    let keys := StateTable.order (ks ++ extra)
    (∀ e ∈ es, verified e) ∧
    GuardState.Sound u ∧ EntryHistory.Sound u w ∧ (∀ j ∉ ks, u j = b j ∧ w j = v j) ∧
    0 ≤ fees ∧ fees ≤ auth ∧
    Accounting.total (StateJournal.snapshot u keys) + fees =
      Accounting.total (StateJournal.snapshot b keys) :=
  ⟨every h,EntryHistory.reconciliation (project h) prior fields extra⟩

end XRPL.ProtocolHistory
