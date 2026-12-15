import GuardState

/-! Recover the cap premises from the finalizers for accounts and escrows.
    Only channel and sponsorship contributions retain external cap bounds. -/
namespace XRPL.GuardBounds
open Accounting (Entry Change cap balancesOK accountOK debit credit bounded held)
open InvariantWords (fits check before after ok old_ok new_ok)
open InvariantTerms (inv_balances)
open InvariantFold (balances push scan Cursor)
open GuardView (Data model update run obs view amounts fixed)
open InvariantView (changes inspect Context)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)

def Range (v : Int) := -cap ≤ v ∧ v ≤ cap

def Input : Entry → Prop
  | .account n => fits n
  | .channel v paid => Range (v-paid)
  | .sponsorship (some n) => Range n
  | _ => True

def Observed (c : Change) :=
  (∀ e ∈ c.before, Input e) ∧ Input c.after

theorem previous {c : Change} (h : Observed c) :
    (c.before.isNone || ok (before c)) = (c.before.map accountOK).getD true := by
  cases c with
  | mk b a d =>
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | account n => exact old_ok (c := ⟨some (.account n),a,d⟩) (h.1 _ rfl : Input (.account n))
      | _ => rfl

theorem next_entry {c : Change} (h : Observed c) :
    ok (after c) = accountOK c.after := by
  cases c with
  | mk b a d =>
    cases a with
    | account n => exact new_ok (c := ⟨b,.account n,d⟩) h.2
    | _ => rfl

theorem step {c : Change} (h : Observed c) (bad : Bool) :
    check c bad = (!bad && balancesOK c) := by
  change _ = (!bad && ((c.before.map accountOK).getD true && accountOK c.after))
  rw [← previous h,← next_entry h]
  apply Bool.eq_iff_iff.mpr
  simp [check,inv_balances,ok,and_assoc,or_assoc]
  intro _ _
  by_cases ht : (after c).tag = 97#16 <;> simp [ht]

theorem fold {cs : List Change} (input : ∀ c ∈ cs, Observed c) (s : Cursor) :
    balances (cs.foldl push s) = (!s.bad && cs.all balancesOK) := by
  induction cs generalizing s with
  | nil => simp [balances]
  | cons c cs ih =>
    rw [List.foldl_cons,ih (fun _ m => input _ (List.mem_cons_of_mem c m))]
    simp [push,step (input c List.mem_cons_self), Bool.and_assoc]

theorem derive (e : Entry) (read : Input e) (acct : accountOK e = true)
    (esc : ∀ n, e = .escrow (some n) → 0 < n ∧ n < cap) : Range (held e) := by
  cases e with
  | channel _ _ => exact read
  | sponsorship z => cases z with
    | some n => exact read
    | none => unfold Range held cap; decide
  | other => unfold Range held cap; decide
  | account b =>
    simp only [accountOK,decide_eq_true_eq] at acct
    change Range b
    unfold Range
    omega
  | escrow z =>
    cases z with
    | none => unfold Range held cap; decide
    | some n =>
      have := esc n rfl
      change Range n
      unfold Range
      omega

theorem row (c : Change) (reads : Observed c) (acct : balancesOK c = true)
    (old : ∀ n, c.before = some (.escrow (some n)) → 0 < n ∧ n < cap)
    (new : ∀ n, c.after = .escrow (some n) → 0 < n ∧ n < cap) : bounded c := by
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp acct
  have left : Range (debit c) := by
    unfold debit
    cases eq : c.before with
    | none => unfold Range cap; decide
    | some b =>
      rw [eq] at h₁
      exact derive b (reads.1 _ eq) h₁ (fun n v => old n (by rw [eq,v]))
  have right : Range (credit c) := by
    have raw := derive c.after reads.2 h₂ new
    have zero : Range 0 := by unfold Range cap; decide
    cases eq : c.after <;> cases e : c.deleted <;>
      simp only [credit,eq,e,Bool.false_eq_true,if_false,if_true] at raw ⊢ <;>
      first | exact raw | exact zero
  exact ⟨left.1,left.2,right.1,right.2⟩

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate}

theorem checking (go : InvariantRun.execute x (run x d i) = .applied a) :
    GuardView.Checks x d.height (obs x d i) (view x d i) a.code ∧
    balances (scan (changes x (view x d i))) = true := by
  let p := GuardRoute.plan x i (update x d)
  have hit : InvariantCommit.result x p = .applied a := go
  have safe : InvariantFallback.ResetSafe (InvariantCommit.config x p) :=
    InvariantRun.reset_safe x (run x d i)
  have legal : InvariantDispatch.Allowed p.entry.code :=
    InvariantFallback.entry_legal (run x d i).localCode x.authorized (run x d i).affected
      (run x d i).failHard (run x d i).retry
      (ResetSafety.observed (run x d i).payer x.authorized (run x d i).initial.remaining)
      (InvariantFallback.applied_iff.mp hit).1
  obtain ⟨s,_,_,pass⟩ := InvariantFallback.certified legal safe hit
  rw [InvariantCommit.identity_of_pass legal safe hit] at pass
  have id : InvariantCommit.selected x p = GuardRoute.applyAt (update x d)
      (GuardRoute.round x p) (view x d i) a.code := by
    rw [GuardRoute.code legal safe hit]
    exact GuardRoute.chosen x i (update x d)
  rw [id] at pass
  have valid := (InvariantView.checks pass).1
  exact ⟨GuardView.extract pass,((Bool.and_eq_true ..).mp valid).2⟩

theorem fields (go : InvariantRun.execute x (run x d i) = .applied a)
    (enabled : fixed x = true) (reads : ∀ c ∈ changes x (view x d i), Observed c) :
    ∀ c ∈ changes x (view x d i), bounded c := by
  obtain ⟨pass,clear⟩ := checking go
  have es := (InvariantEscrow.fixed_iff (r := x.rules) enabled).mp pass.escrow
  unfold scan at clear
  rw [fold reads] at clear
  intro c m
  have accounts := List.all_eq_true.mp ((Bool.and_eq_true ..).mp clear).2 _ m
  have mem := m
  rw [← InvariantAmounts.edits_eq x (view x d i) (obs x d i).amounts] at mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact row _ (reads _ m) accounts
    (fun _ hx => InvariantEscrow.xrp_before (es e he) hx)
    (fun _ hx => InvariantEscrow.xrp_after (es e he) hx)

/-- The selected table requires no exogenous cap on account or escrow amounts. -/
structure Inputs (x : Context) (d : Data) (i : InputViews) : Prop where
  policy : Accounting.policyOK (ResetSafety.policy i.payer)
  available : 0 ≤ ResetSafety.balance i.payer
  budget : 0 ≤ x.authorized ∧ x.authorized < cap
  table : StateTable.run x.base (view x d i).ops = some (view x d i).table
  fresh : (view x d i).table.destroyed = 0
  count : (changes x (view x d i)).length < 2^32
  reads : ∀ c ∈ changes x (view x d i), Observed c
  cleanup : InvariantCleanup.sweep x.tx 0 = true → InvariantCleanup.enforce x.rules = true
  enabled : fixed x = true

theorem admissible (go : InvariantRun.execute x (run x d i) = .applied a)
    (h : Inputs x d i) : InvariantRun.Admissible x (run x d i) := by
  have chosen : InvariantRun.chosen x (run x d i) =
      GuardRoute.applyAt (update x d) (GuardRoute.round x (model x d i))
        (view x d i) (GuardRoute.localResult (InvariantRun.entry x i).code
          (GuardRoute.round x (model x d i))) := GuardRoute.chosen x i (update x d)
  refine ⟨h.policy,h.available,h.budget,?_,?_,?_,?_,h.cleanup⟩
  · rw [chosen]; exact h.table
  · rw [chosen]; exact h.fresh
  · rw [chosen]; exact h.count
  · rw [chosen]; exact fields go h.enabled h.reads

theorem posted (go : InvariantRun.execute x (run x d i) = .applied a)
    (h : Inputs x d i) : InvariantCommit.Posted x (model x d i) a :=
  InvariantRun.from_run (admissible go h) go

theorem preserves (go : InvariantRun.execute x (run x d i) = .applied a)
    (h : Inputs x d i) (prior : GuardState.Sound x.base) :
    GuardState.Sound (InvariantCommit.target x (model x d i) a) :=
  GuardState.preserve (posted go h) h.enabled prior

open InvariantCommit (result support didCommit target)
open StateTable (Base)
open SHAMap (Key)

inductive Chain : Base → Base → List Key → Int → Int → Prop where
  | nil (b : Base) : Chain b b [] 0 0
  | skip {x d i u ks f b}
      (h : didCommit (result x (model x d i)) = false) (tail : Chain x.base u ks f b) :
      Chain x.base u ks ((result x (model x d i)).burn false + f) b
  | cons {x d i a u ks f b}
      (go : InvariantRun.execute x (run x d i) = .applied a) (h : Inputs x d i)
      (tail : Chain (target x (model x d i) a) u ks f b) :
      Chain x.base u (support x (model x d i) a ++ ks)
        ((result x (model x d i)).burn false + f) (x.authorized+b)

variable {b u : Base} {ks : List Key} {fees auth : Int}

theorem refine_chain (h : Chain b u ks fees auth) : GuardState.History b u ks fees auth := by
  induction h with
  | nil => exact .nil _
  | skip no _ ih => exact .skip no ih
  | cons go inputs _ ih => exact .cons (posted go inputs) inputs.enabled ih

theorem history (h : Chain b u ks fees auth) (start : GuardState.Sound b) (extra : List Key) :
    let keys := StateTable.order (ks ++ extra)
    GuardState.Sound u ∧ (∀ j ∉ ks, u j = b j) ∧
    0 ≤ fees ∧ fees ≤ auth ∧
    Accounting.total (StateJournal.snapshot u keys) + fees =
      Accounting.total (StateJournal.snapshot b keys) :=
  GuardState.combined (refine_chain h) start extra

end XRPL.GuardBounds
