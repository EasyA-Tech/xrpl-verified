import InvariantDEX
import BookIndex

/-! Book-directory callback control and terminal post-view lookups. -/
namespace XRPL.InvariantBook
open InvariantDomain (Fields Row Env)
open InvariantDEX (dirType directory insert)
open TreeUpdate (sameKey sameKey_iff)
open SHAMap (Key)
open Activation (Rules enabled)
open BookIndex (quality)

def enforce (r : Rules) := enabled r AmendmentTable.fixCleanup3_2_0.id

def marker (f : Fields) :=
  f.rate.isSome || f.paysCurrency || f.paysIssuer || f.paysMPT ||
  f.getsCurrency || f.getsIssuer || f.getsMPT || f.domain.isSome

def badRate (e : Row) :=
  marker e.2.2 && (e.2.2.rate.isNone || e.2.2.rate.getD 0 != quality e.1)

def changed (e : Row) :=
  !(e.2.1.edit.before.isSome && sameKey e.2.2.oldRoot e.2.2.root)

def selected (e : Row) := !e.2.1.edit.deleted && directory e && changed e
def root (e : Row) := sameKey e.1 e.2.2.root

structure Acc where
  bad : Bool := false
  roots : List Key := []

def visit (s : Acc) (e : Row) : Acc :=
  if s.bad || !selected e then s
  else if root e then {s with bad := s.bad || badRate e}
  else {s with roots := insert (some e.2.2.root) s.roots}

def valid (env : Env) (s : Acc) := !s.bad && s.roots.all (env.read dirType)
def finalize (r : Rules) (env : Env) (s : Acc) :=
  if !enforce r then true else if s.bad then false else s.roots.all (env.read dirType)

def check (r : Rules) (env : Env) (es : List Row) : Bool :=
  finalize r env (es.foldl visit {})

def Good (env : Env) (e : Row) : Prop :=
  selected e = true →
    (e.1 = e.2.2.root → marker e.2.2 = true → e.2.2.rate = some (quality e.1)) ∧
    (e.1 ≠ e.2.2.root → env.read dirType e.2.2.root = true)

variable {r : Rules} {env : Env} {s : Acc} {es : List Row} {e : Row} {k : Key}

theorem selected_iff : selected e = true ↔
    e.2.1.edit.deleted = false ∧ InvariantCleanup.target e.2.1 = dirType ∧
    (e.2.1.edit.before.isSome = true → e.2.2.oldRoot ≠ e.2.2.root) := by
  cases history : e.2.1.edit.before <;> simp [selected,directory,changed,history,
    and_assoc]
  intro _ _
  rw [Bool.eq_false_iff,Ne,sameKey_iff]

theorem rate_iff : badRate e = false ↔
    (marker e.2.2 = true → e.2.2.rate = some (quality e.1)) := by
  cases h : e.2.2.rate <;> cases b : marker e.2.2 <;> simp [badRate,b,h]

theorem inserted_iff :
    (insert (some k) s.roots).all (env.read dirType) = true ↔
    s.roots.all (env.read dirType) = true ∧ env.read dirType k = true := by
  simp only [List.all_eq_true,InvariantDEX.inserted,Option.mem_def]
  constructor
  · intro h
    exact ⟨fun a ha => h a (.inl ha),h k (.inr rfl)⟩
  rintro ⟨h,hit⟩ a (ha|eq)
  · exact h a ha
  exact (Option.some.inj eq) ▸ hit

theorem visit_iff : valid env (visit s e) = true ↔ valid env s = true ∧ Good env e := by
  cases b : s.bad
  · cases sel : selected e
    · simp [valid,visit,b,sel,Good]
    cases isRoot : root e with
    | true =>
      have eq := (sameKey_iff _ _).mp isRoot
      simp [valid,visit,b,sel,isRoot,Good,rate_iff,eq,and_comm]
    | false =>
      have ne : e.1 ≠ e.2.2.root := fun h => Bool.noConfusion
        (isRoot.symm.trans ((sameKey_iff _ _).mpr h))
      simp only [valid,visit,b,sel,isRoot,Bool.not_true,Bool.false_or,
        Bool.false_eq_true,if_false,Bool.not_false,Bool.true_and,inserted_iff]
      simp [Good,sel,ne]
  · simp [visit,valid,b]

theorem fold_iff :
    valid env (es.foldl visit s) = true ↔ valid env s = true ∧ ∀ e ∈ es, Good env e := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,visit_iff,List.forall_mem_cons,and_assoc]

theorem check_iff : check r env es = true ↔
    (enforce r = true → ∀ e ∈ es, Good env e) := by
  have fin (a : Acc) : finalize r env a = true ↔ (enforce r = true → valid env a = true) := by
    cases mode : enforce r <;> cases b : a.bad <;> simp [finalize,valid,mode,b]
  rw [check,fin,fold_iff]
  simp [valid]

theorem ignore_ordinary (prior : e.2.1.edit.before.isSome = true)
    (same : e.2.2.oldRoot = e.2.2.root) : visit s e = s := by
  have no : selected e ≠ true := fun yes => (selected_iff.mp yes).2.2 prior same
  simp [visit,Bool.eq_false_iff.mpr no]

theorem ignore_deletion (deleted : e.2.1.edit.deleted = true) : visit s e = s := by
  simp [visit,selected,deleted]

theorem root_rate (ok : check r env es = true) (mode : enforce r = true)
    (mem : e ∈ es) (sel : selected e = true) (isRoot : e.1 = e.2.2.root)
    (book : marker e.2.2 = true) :
    e.2.2.rate = some (quality e.1) :=
  ((check_iff.mp ok) mode e mem sel).1 isRoot book

theorem child_root (ok : check r env es = true) (mode : enforce r = true)
    (mem : e ∈ es) (sel : selected e = true) (child : e.1 ≠ e.2.2.root) :
    env.read dirType e.2.2.root = true :=
  ((check_iff.mp ok) mode e mem sel).2 child

theorem resolved_child {x : InvariantView.Context} {t : InvariantView.Attempt}
    (ok : check r (InvariantDomain.overlay env t) es = true) (mode : enforce r = true)
    (mem : e ∈ es) (sel : selected e = true) (child : e.1 ≠ e.2.2.root)
    (baseOK : t.table.item e.2.2.root = .empty →
      (env.read dirType e.2.2.root = true ↔
        (x.base e.2.2.root).map (InvariantCleanup.tag (t.lookups e.2.2.root).oldOther) =
          some dirType)) :
    InvariantDomain.tags x t e.2.2.root = some dirType ∧
    ∀ a, t.table.item e.2.2.root ≠ .erase a := by
  have hit := child_root ok mode mem sel child
  have matched := (InvariantDomain.probe_iff baseOK).mp hit
  refine ⟨matched,?_⟩
  intro a gone
  simp [InvariantDomain.tags,StateTable.read,gone,StateCell.visible] at matched

theorem constructed_rate {h : SHAMap.Hash} {a b : BookIndex.Asset} {d : Option Key}
    {q : BookIndex.Rate} (ok : check r env es = true) (mode : enforce r = true)
    (mem : e ∈ es) (sel : selected e = true) (isRoot : e.1 = e.2.2.root)
    (book : marker e.2.2 = true)
    (built : e.1 = BookIndex.directory h a b d q) : e.2.2.rate = some q := by
  rw [root_rate ok mode mem sel isRoot book,built,BookIndex.directory_quality]

theorem domain_root {tx : Nat} {d : Key}
    (ok : check r env es = true) (mode : enforce r = true)
    (dex : InvariantDEX.check r tx 0 env es = true)
    (eligible : tx = InvariantDEX.payment ∨ tx = InvariantDEX.offerCreate)
    (specified : env.txDomain = some k) (mem : e ∈ es)
    (sel : selected e = true) (isRoot : e.1 = e.2.2.root) (tagged : e.2.2.domain = some d) :
    d = k ∧ env.existsAt InvariantDomain.domainType k = true ∧
      e.2.2.rate = some (quality e.1) := by
  obtain ⟨alive,kind,_⟩ := selected_iff.mp sel
  exact ⟨InvariantDEX.live_directory dex eligible specified mem alive
    (by simp [directory,kind]) d tagged,(InvariantDEX.domain_bound dex eligible specified).1,
    root_rate ok mode mem sel isRoot (by simp [marker,tagged])⟩

theorem restrict_rows {xs : List Row} (p : xs ⊆ es) (ok : check r env es = true) :
    check r env xs = true :=
  check_iff.mpr fun active row mem => check_iff.mp ok active row (p mem)

theorem reorder {xs : List Row} (p : xs.Perm es) : check r env xs = check r env es :=
  Bool.eq_iff_iff.mpr ⟨restrict_rows p.symm.subset,restrict_rows p.subset⟩

theorem singleton_root (sel : selected e = true) (isRoot : e.1 = e.2.2.root)
    (book : marker e.2.2 = true) :
    check r env [e] = true ↔
      (enforce r = true → e.2.2.rate = some (quality e.1)) := by
  simp [check_iff,Good,sel,isRoot,book]

theorem singleton_child (sel : selected e = true) (child : e.1 ≠ e.2.2.root) :
    check r env [e] = true ↔
      (enforce r = true → env.read dirType e.2.2.root = true) := by
  simp [check_iff,Good,sel,child]

theorem unmarked_root (isRoot : e.1 = e.2.2.root) (notBook : marker e.2.2 = false) :
    check r env [e] = true := by
  simp [check_iff,Good,isRoot,notBook]

end XRPL.InvariantBook
