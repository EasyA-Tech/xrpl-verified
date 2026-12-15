import JournalChecks

/-! Carry the projected amount trees across posted attempts. The state-table
    callback controls every write, including a same-XRP-value modification. -/
namespace XRPL.EntryHistory
open JournalChecks
open InvariantView (Context Attempt)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)
open InvariantCommit (Posted target support result didCommit)
open SHAMap (Key)
open StateTable (Base)
open AmountWalk (Tree Valid)
open Accounting (Change)

abbrev Image := Key → Tree

def visit (x : Context) (t : Attempt) (k : Key) :=
  StateCell.visit (x.base k) (t.table.item k)

def after (x : Context) (d : Data) (i : InputViews) (before : Image) (k : Key) : Tree :=
  match visit x (view x d i) k with
  | none => before k
  | some c => if c.deleted then {} else ((obs x d i).fields k).new

def Sound (b : Base) (v : Image) := ∀ k, (b k).isSome = true → Valid (v k)

def Agrees (x : Context) (d : Data) (i : InputViews) (v : Image) :=
  ∀ k c, visit x (view x d i) k = some c → c.deleted = false → c.before.isSome = true →
    ((obs x d i).fields k).old = v k

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate}
  {v : Image} {c : Change} {k : Key}

theorem outcome (h : Posted x (model x d i) a) :
    target x (model x d i) a = StateTable.result x.base (view x d i).table := by
  unfold target InvariantCommit.outgoing model
  rw [GuardRoute.identify (u := overlay x d) (i := i) h]
  rfl

theorem silent (h : Posted x (model x d i) a) (miss : visit x (view x d i) k = none) :
    target x (model x d i) a k = x.base k ∧ after x d i v k = v k := by
  rw [outcome h,after,miss]
  exact ⟨(StateCell.silent miss).2,rfl⟩

theorem active (h : Posted x (model x d i) a) (hit : visit x (view x d i) k = some c) :
    c.before = x.base k ∧ Accounting.liveAfter c = target x (model x d i) a k := by
  rw [outcome h]
  have props := StateCell.before_entry ((StateTable.run_valid (ready h).execution).1 k) hit
  exact ⟨props.1,props.2.1⟩

theorem nondeleted (h : Posted x (model x d i) a)
    (hit : visit x (view x d i) k = some c)
    (live : (target x (model x d i) a k).isSome = true) : c.deleted = false := by
  rw [← (active h hit).2,Accounting.liveAfter] at live
  cases e : c.deleted <;> simp_all only [if_true,Option.isSome_none,Bool.false_eq_true,not_false_eq_true]

theorem valid (h : Posted x (model x d i) a) (fix : AmountWalk.enforce x.rules = true)
    (hit : visit x (view x d i) k = some c) (keep : c.deleted = false) :
    Valid (after x d i v k) := by
  simp only [after,hit,keep,Bool.false_eq_true,if_false]
  exact (meaning h).amount fix _ (projections h hit (fun j => ((obs x d i).fields j).new)) keep

theorem preserve (h : Posted x (model x d i) a)
    (fix : AmountWalk.enforce x.rules = true) (start : Sound x.base v) :
    Sound (target x (model x d i) a) (after x d i v) := by
  intro j live
  cases e : visit x (view x d i) j with
  | none =>
    obtain ⟨old,unchanged⟩ := silent (v := v) h e
    rw [unchanged]
    exact start j (by rwa [← old])
  | some w => exact valid h fix e (nondeleted h e live)

def kind (t : Attempt) (k : Key) (c : Change) :=
  InvariantCleanup.target ⟨c,t.lookups k⟩

theorem stable (h : Posted x (model x d i) a) (on : FieldPolicy.active x.rules = true)
    (reads : Agrees x d i v) (hit : visit x (view x d i) k = some c)
    (old : (x.base k).isSome = true) (live : (target x (model x d i) a k).isSome = true) :
    FieldPolicy.Stable x.rules (kind (view x d i) k c) (v k) (after x d i v k) := by
  have keep := nondeleted h hit live
  have present : c.before.isSome = true := by rw [(active h hit).1]; exact old
  rw [← reads k c hit keep present]
  simp only [after,hit,keep,Bool.false_eq_true,if_false]
  have hp := (meaning h).stable on _ (projections h hit (obs x d i).fields)
  apply hp
  change (!c.deleted && !c.before.isNone) = true
  cases b : c.before <;> simp_all only [Bool.not_false,Bool.true_and,Option.isNone_none,
    Option.isNone_some,Option.isSome_none,Bool.false_eq_true]

theorem untouched (h : Posted x (model x d i) a)
    (out : k ∉ support x (model x d i) a) : after x d i v k = v k := by
  have hit : visit x (view x d i) k = none := by
    have absent := (StateTable.frame_outside (InvariantCommit.single_charge h).2.1 out).1
    unfold InvariantCommit.outgoing model at absent
    rw [GuardRoute.identify (u := overlay x d) (i := i) h] at absent
    change (view x d i).table.item k = .empty at absent
    rw [visit,absent]
    rfl
  exact (silent h hit).2

inductive History : Base → Image → Base → Image → List Key → Int → Int → Prop where
  | nil (b v) : History b v b v [] 0 0
  | skip {x d i v u w ks f b}
      (no : didCommit (result x (model x d i)) = false)
      (tail : History x.base v u w ks f b) :
      History x.base v u w ks ((result x (model x d i)).burn false + f) b
  | cons {x d i a v u w ks f b}
      (go : InvariantRun.execute x (compiled x d i) = .applied a)
      (width : GuardMachine.AllWidths x d.prev (installed x d i))
      (input : GuardBounds.Inputs x d.prev (installed x d i))
      (on : AmountWalk.enforce x.rules = true)
      (tail : History (target x (model x d i) a) (after x d i v) u w ks f b) :
      History x.base v u w (support x (model x d i) a ++ ks)
        ((result x (model x d i)).burn false + f) (x.authorized+b)

variable {b u : Base} {w : Image} {ks : List Key} {fees auth : Int}

theorem project (h : History b v u w ks fees auth) : GuardState.History b u ks fees auth := by
  induction h with
  | nil => exact .nil _
  | @skip x d i _ _ _ _ _ _ no _ ih =>
    have eq : model x d i = GuardView.model x d.prev (installed x d i) := rfl
    rw [eq] at no ⊢
    exact .skip no ih
  | @cons x d i _ _ _ _ _ _ _ go width input _ _ ih =>
    have eq : model x d i = GuardView.model x d.prev (installed x d i) := rfl
    have ha := posted width input go
    rw [eq] at ha ih ⊢
    exact .cons ha input.enabled ih

theorem invariant (h : History b v u w ks fees auth) (start : Sound b v) : Sound u w := by
  induction h with
  | nil => exact start
  | skip _ _ ih => exact ih start
  | cons go width input on _ ih => exact ih (preserve (posted width input go) on start)

theorem frame (h : History b v u w ks fees auth) (unused : k ∉ ks) : w k = v k := by
  induction h with
  | nil => rfl
  | skip _ _ ih => exact ih unused
  | cons go width input _ _ ih =>
    rw [List.mem_append,not_or] at unused
    exact (ih unused.2).trans (untouched (posted width input go) unused.1)

theorem reconciliation (h : History b v u w ks fees auth)
    (prior : GuardState.Sound b) (fields : Sound b v) (extra : List Key) :
    let keys := StateTable.order (ks ++ extra)
    GuardState.Sound u ∧ Sound u w ∧ (∀ j ∉ ks, u j = b j ∧ w j = v j) ∧
    0 ≤ fees ∧ fees ≤ auth ∧
    Accounting.total (StateJournal.snapshot u keys) + fees =
      Accounting.total (StateJournal.snapshot b keys) := by
  obtain ⟨post,old,money⟩ := GuardState.combined (project h) prior extra
  exact ⟨post,invariant h fields,fun j m => ⟨old j m,frame h m⟩,money⟩

end XRPL.EntryHistory
