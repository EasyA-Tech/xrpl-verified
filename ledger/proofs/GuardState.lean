import GuardView

/-! Lift callback properties to ledger keys before and after commit. -/
namespace XRPL.GuardState
open GuardView (Data Observations model view obs update fixed accounts amounts lines)
open InvariantView (Context Attempt)
open InvariantCommit (Posted target)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)
open Accounting (Change Entry cap)
open SHAMap (Key)

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate} {k : Key}
  {c : Change} {n : Int}

def journal (x : Context) (t : Attempt) :=
  StateTable.events x.base t.table (StateTable.domain t.ops [])

def attach (t : Attempt) (o : Observations) (pair : Key × Change) : InvariantCreation.Row :=
  (⟨pair.2,t.lookups pair.1⟩,o.accounts pair.1)

def emitted (x : Context) (t : Attempt) (o : Observations) :=
  (journal x t).filter fun pair => InvariantCreation.created (attach t o pair)

theorem emitted_eq (x : Context) (t : Attempt) (o : Observations) :
    (emitted x t o).map (attach t o) = InvariantCreation.creations (accounts x t o) := by
  unfold InvariantCreation.creations accounts emitted journal attach
  rw [List.filter_map]
  rfl

theorem base (h : Posted x (model x d i) a) :
    InvariantView.Ready x (view x d i) a.code a.fee :=
  GuardRoute.retained (u := update x d) (i := i) h

theorem end_view (h : Posted x (model x d i) a) :
    target x (model x d i) a = StateTable.result x.base (view x d i).table := by
  unfold target InvariantCommit.outgoing model
  rw [GuardRoute.identify (u := update x d) (i := i) h]
  rfl

def Hit (x : Context) (t : Attempt) (k : Key) (c : Change) :=
  StateCell.visit (x.base k) (t.table.item k) = some c

theorem projections (h : Posted x (model x d i) a) (hit : Hit x (view x d i) k c) :
    let t := view x d i
    let o := obs x d i
    let row := InvariantCleanup.Event.mk c (t.lookups k)
    (k,c) ∈ journal x t ∧ c ∈ InvariantView.changes x t ∧
    (row,o.accounts k) ∈ accounts x t o ∧ (row,o.amounts k) ∈ amounts x t o ∧
    (row,o.lines k) ∈ lines x t o ∧
    c.before = x.base k ∧ Accounting.liveAfter c = target x (model x d i) a k := by
  have ready := base h
  have mem : (k,c) ∈ journal x (view x d i) :=
    (StateTable.event_iff (StateTable.covers ready.execution [])).mpr hit
  obtain ⟨prior,after,_⟩ :=
    StateCell.before_entry ((StateTable.run_valid ready.execution).1 k) hit
  refine ⟨mem,?_,?_,?_,?_,prior,?_⟩
  · rw [InvariantView.changes,← StateTable.event_changes]
    exact List.mem_map.mpr ⟨(k,c),mem,rfl⟩
  · exact List.mem_map.mpr ⟨(k,c),mem,rfl⟩
  · exact List.mem_map.mpr ⟨(k,c),mem,rfl⟩
  · exact List.mem_map.mpr ⟨(k,c),mem,rfl⟩
  · rw [end_view h]
    exact after

theorem active (h : Posted x (model x d i) a)
    (diff : x.base k ≠ target x (model x d i) a k) :
    ∃ c, Hit x (view x d i) k c := by
  unfold Hit
  cases hit : StateCell.visit (x.base k) ((view x d i).table.item k) with
  | some v => exact ⟨v,rfl⟩
  | none =>
    rw [end_view h] at diff
    exact (diff (StateCell.silent hit).2.symm).elim

theorem birth (h : Posted x (model x d i) a) (empty : x.base k = none)
    (alive : target x (model x d i) a k = some (.account n)) :
    ∃ c, (k,c) ∈ emitted x (view x d i) (obs x d i) ∧
      c.before = none ∧ c.after = .account n ∧ c.deleted = false ∧
      InvariantCreation.Allowed x.rules x.tx d.height a.code
        (attach (view x d i) (obs x d i) (k,c)) := by
  obtain ⟨v,hit⟩ := active h (k := k) (by simp [empty,alive])
  obtain ⟨mem,_,root,_,_,before,after⟩ := projections h hit
  rw [empty] at before
  rw [alive,Accounting.liveAfter] at after
  have keep : v.deleted = false := by cases hx : v.deleted <;> simp [hx] at after ⊢
  rw [if_neg (by simp [keep])] at after
  have val := Option.some.inj after
  have created : InvariantCreation.created (attach (view x d i) (obs x d i) (k,v)) = true := by
    simp [attach,InvariantCreation.created,before,val,InvariantCleanup.target,InvariantCleanup.tag]
  have nrows : (accounts x (view x d i) (obs x d i)).length < 2^32 := by
    rw [GuardView.size]; exact (base h).size
  exact ⟨v,List.mem_filter.mpr ⟨mem,created⟩,before,val,keep,
    (InvariantCreation.creation_allowed nrows (GuardView.accepted h).creation root created).2⟩

theorem at_most_one (h : Posted x (model x d i) a) :
    (emitted x (view x d i) (obs x d i)).length ≤ 1 := by
  have ready := base h
  have nrows : (accounts x (view x d i) (obs x d i)).length < 2^32 := by
    rw [GuardView.size]; exact ready.size
  have bound := InvariantCreation.unique_creation nrows (GuardView.accepted h).creation
  rw [← emitted_eq,List.length_map] at bound
  exact bound

theorem single {α : Type} {es : List α} {l r : α} (len : es.length ≤ 1)
    (left : l ∈ es) (right : r ∈ es) : l = r := by
  cases es with
  | nil => contradiction
  | cons x xs =>
    have : xs = [] := by simpa using len
    simp [this] at left right
    exact left.trans right.symm

theorem unique {j : Key} {m : Int} (h : Posted x (model x d i) a) (l : x.base k = none)
    (r : x.base j = none) (newL : target x (model x d i) a k = some (.account n))
    (newR : target x (model x d i) a j = some (.account m)) : k = j ∧ n = m := by
  obtain ⟨_,first,_⟩ := birth h l newL
  obtain ⟨_,second,_⟩ := birth h r newR
  have eq : k = j := congrArg Prod.fst (single (at_most_one h) first second)
  subst j
  exact ⟨rfl, Entry.account.inj (Option.some.inj (newL.symm.trans newR))⟩

theorem claim_no_birth (h : Posted x (model x d i) a) (fail : a.code ≠ 0)
    (empty : x.base k = none) : target x (model x d i) a k ≠ some (.account n) := by
  intro out
  obtain ⟨_,_,_,_,_,approved⟩ := birth h empty out
  exact fail approved.1

/-- Projected account and native escrow bounds on every lookup in a state. -/
def Valid : Option Entry → Prop
  | some (.account b) => 0 ≤ b ∧ b ≤ cap
  | some (.escrow (some z)) => 0 < z ∧ z < cap
  | _ => True

def Sound (b : StateTable.Base) := ∀ k, Valid (b k)

theorem new_value {e : Entry} (h : Posted x (model x d i) a)
    (diff : x.base k ≠ target x (model x d i) a k)
    (out : target x (model x d i) a k = some e) :
    ∃ c, Hit x (view x d i) k c ∧ c.after = e ∧ c.deleted = false := by
  obtain ⟨v,hit⟩ := active h diff
  have after := (projections h hit).2.2.2.2.2.2
  rw [out,Accounting.liveAfter] at after
  cases hx : v.deleted <;> simp [hx] at after
  exact ⟨v,hit,after,hx⟩

theorem account (h : Posted x (model x d i) a)
    (diff : x.base k ≠ target x (model x d i) a k)
    (out : target x (model x d i) a k = some (.account n)) :
    0 ≤ n ∧ n ≤ cap := by
  obtain ⟨v,hit,eq,_⟩ := new_value h diff out
  have good := (Accounting.accepts_iff ..).mp (InvariantCommit.single_charge h).2.2.2.2
  have listOK := good.2.2.2.2.1
  unfold model at listOK
  rw [← (GuardRoute.same (i := i) (u := update x d) h).2.2.2.2] at listOK
  have balances := List.all_eq_true.mp listOK v (projections h hit).2.1
  simpa [Accounting.balancesOK,eq,Accounting.accountOK] using (Bool.and_eq_true ..).mp balances |>.2

theorem escrow (h : Posted x (model x d i) a) (enabled : fixed x = true)
    (diff : x.base k ≠ target x (model x d i) a k)
    (out : target x (model x d i) a k = some (.escrow (some n))) :
    0 < n ∧ n < cap := by
  obtain ⟨v,hit,eq,_⟩ := new_value h diff out
  have good := (GuardView.meaning h).escrows
  rw [if_pos enabled] at good
  exact InvariantEscrow.xrp_after (good _ (projections h hit).2.2.2.1) eq

theorem preserve (h : Posted x (model x d i) a) (enabled : fixed x = true)
    (start : Sound x.base) : Sound (target x (model x d i) a) := by
  intro key
  by_cases same : x.base key = target x (model x d i) a key
  · rw [← same]; exact start key
  cases out : target x (model x d i) a key with
  | none => trivial
  | some e =>
    cases e with
    | account b => exact account h same out
    | escrow z =>
      cases z with
      | none => trivial
      | some b => exact escrow h enabled same out
    | _ => trivial

open InvariantCommit (result support didCommit)
open StateTable (Base)

inductive History : Base → Base → List Key → Int → Int → Prop where
  | nil (b : Base) : History b b [] 0 0
  | skip {x d i u ks f b}
      (h : didCommit (result x (model x d i)) = false) (tail : History x.base u ks f b) :
      History x.base u ks ((result x (model x d i)).burn false + f) b
  | cons {x d i a u ks f b}
      (h : Posted x (model x d i) a) (enabled : fixed x = true)
      (tail : History (target x (model x d i) a) u ks f b) :
      History x.base u (support x (model x d i) a ++ ks)
        ((result x (model x d i)).burn false + f) (x.authorized+b)

variable {b u : Base} {ks : List Key} {fees auth : Int}

theorem forget (h : History b u ks fees auth) : InvariantCommit.History b u ks fees auth := by
  induction h with
  | nil => exact .nil _
  | skip no _ ih => exact .skip no ih
  | cons head _ _ ih => exact .cons head ih

theorem closed (h : History b u ks fees auth) (start : Sound b) : Sound u := by
  induction h with
  | nil => exact start
  | skip _ _ ih => exact ih start
  | cons head enabled _ ih => exact ih (preserve head enabled start)

theorem combined (h : History b u ks fees auth) (start : Sound b) (extra : List Key) :
    let keys := StateTable.order (ks ++ extra)
    Sound u ∧ (∀ j ∉ ks, u j = b j) ∧
    0 ≤ fees ∧ fees ≤ auth ∧
    Accounting.total (StateJournal.snapshot u keys) + fees =
      Accounting.total (StateJournal.snapshot b keys) := by
  obtain ⟨lo,hi,reconcile,_⟩ := InvariantCommit.reconciliation (forget h) extra
  exact ⟨closed h start,fun _ hkey => InvariantCommit.outside (forget h) hkey,lo,hi,reconcile⟩

end XRPL.GuardState
