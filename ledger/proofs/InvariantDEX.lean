import InvariantDomain

/-! Permissioned DEX. The two domain sets and four failure flags are
    accumulated before finalizer selection under independent rule bits. -/
namespace XRPL.InvariantDEX
open InvariantDomain (Row Env fixed domainType)
open InvariantCleanup (target)
open SHAMap (Key)
open Activation (Rules enabled)
open TreeUpdate (sameKey sameKey_iff)

def payment : Nat := 0
def offerCreate : Nat := 7
def offerType : Nat := 111
def dirType : Nat := 100
def hybridMask : BitVec 32 := 0x00040000

def skipRegular (r : Rules) := enabled r AmendmentTable.fixCleanup3_2_0.id
def skipDomain (r : Rules) := enabled r AmendmentTable.fixCleanup3_4_0.id

def offer (e : Row) := target e.2.1 == offerType
def directory (e : Row) := target e.2.1 == dirType
def hybrid (e : Row) := offer e && (e.2.2.flags &&& hybridMask) == hybridMask

def seen (e : Row) : Option Key :=
  if directory e || offer e then e.2.2.domain else none

def regular (e : Row) := offer e && e.2.2.domain.isNone

def bad (fix : Bool) (e : Row) :=
  hybrid e && (e.2.2.domain.isNone ||
    match e.2.2.additionalBooks with
    | none => true
    | some n => if fix then n != 1 else decide (n > 1))

def insert (key : Option Key) (ks : List Key) :=
  match key with
  | none => ks
  | some k => if ks.any (sameKey k) then ks else k :: ks

structure Acc where
  allKeys : List Key := []
  liveKeys : List Key := []
  regularOld : Bool := false
  regularNew : Bool := false
  badOld : Bool := false
  badNew : Bool := false

def visit (s : Acc) (e : Row) : Acc :=
  {allKeys := insert (seen e) s.allKeys
   liveKeys := if e.2.1.edit.deleted then s.liveKeys else insert (seen e) s.liveKeys
   regularOld := s.regularOld || regular e
   regularNew := s.regularNew || (!e.2.1.edit.deleted && regular e)
   badOld := s.badOld || bad false e
   badNew := s.badNew || bad true e}

def domains (r : Rules) (s : Acc) := if skipDomain r then s.liveKeys else s.allKeys
def regulars (r : Rules) (s : Acc) := if skipRegular r then s.regularNew else s.regularOld
def malformed (r : Rules) (s : Acc) := if fixed r then s.badNew else s.badOld

def finalize (r : Rules) (tx : Nat) (rc : Int) (env : Env) (s : Acc) :=
  if (tx ≠ payment ∧ tx ≠ offerCreate) ∨ rc ≠ 0 then true
  else if tx == offerCreate && malformed r s then false
  else match env.txDomain with
    | none => true
    | some k =>
      if !env.existsAt domainType k then false
      else if !(domains r s).all (sameKey k) then false
      else if regulars r s then false
      else true

def check (r : Rules) (tx : Nat) (rc : Int) (env : Env) (es : List Row) : Bool :=
  finalize r tx rc env (es.foldl visit {})

def tracked (r : Rules) (e : Row) :=
  if skipDomain r && e.2.1.edit.deleted then none else seen e

def forbidden (r : Rules) (e : Row) :=
  !(skipRegular r && e.2.1.edit.deleted) && regular e

def HybridOK (r : Rules) (e : Row) : Prop :=
  hybrid e = true → e.2.2.domain.isSome = true ∧
    ∃ n, e.2.2.additionalBooks = some n ∧ (if fixed r then n = 1 else n ≤ 1)

def DomainOK (r : Rules) (es : List Row) (env : Env) : Prop :=
  ∀ k, env.txDomain = some k → env.existsAt domainType k = true ∧
    (∀ e ∈ es, ∀ d ∈ tracked r e, k = d) ∧
    (∀ e ∈ es, forbidden r e = false)

def Allowed (r : Rules) (tx : Nat) (rc : Int) (env : Env) (es : List Row) : Prop :=
  rc = 0 → (tx = payment ∨ tx = offerCreate) →
    (tx = offerCreate → ∀ e ∈ es, HybridOK r e) ∧ DomainOK r es env

variable {r : Rules} {s : Acc} {tx : Nat} {rc : Int} {env : Env}
variable {e : Row} {es : List Row} {k : Key}

theorem inserted (x : Option Key) (ks : List Key) :
    k ∈ insert x ks ↔ k ∈ ks ∨ k ∈ x := by
  cases x with
  | none => simp [insert]
  | some a =>
    have eq : ks.any (sameKey a) = true ↔ a ∈ ks := by
      simp [List.any_eq_true,sameKey_iff]
    by_cases h : a ∈ ks
    · simp [insert,eq,h]
      intro same
      exact same.symm ▸ h
    simp [insert,eq,h,or_comm,eq_comm]

theorem no_duplicate (x : Option Key) (ks : List Key) (h : ks.Nodup) : (insert x ks).Nodup := by
  cases x with
  | none => exact h
  | some a =>
    have eq : ks.any (sameKey a) = true ↔ a ∈ ks := by
      simp [List.any_eq_true,sameKey_iff]
    by_cases seen : a ∈ ks <;> simp [insert,eq,seen,h]

theorem key_step (r : Rules) (s : Acc) (e : Row) :
    k ∈ domains r (visit s e) ↔ k ∈ domains r s ∨ k ∈ tracked r e := by
  cases mode : skipDomain r <;> cases d : e.2.1.edit.deleted <;>
    simp [domains,visit,mode,d,tracked,inserted]

theorem keys_iff :
    k ∈ domains r (es.foldl visit s) ↔ k ∈ domains r s ∨ ∃ e ∈ es, k ∈ tracked r e := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,key_step]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

theorem regular_step (r : Rules) (s : Acc) (e : Row) :
    regulars r (visit s e) = (regulars r s || forbidden r e) := by
  cases h : skipRegular r <;> cases d : e.2.1.edit.deleted <;>
    simp [regulars,visit,h,d,forbidden]

theorem bad_step (r : Rules) (s : Acc) (e : Row) :
    malformed r (visit s e) = (malformed r s || bad (fixed r) e) := by
  cases h : fixed r <;> simp [malformed,visit,h]

theorem regular_fold (r : Rules) (s : Acc) (es : List Row) :
    regulars r (es.foldl visit s) = (regulars r s || es.any (forbidden r)) := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih => simp [ih,regular_step,Bool.or_assoc]

theorem bad_fold (r : Rules) (s : Acc) (es : List Row) :
    malformed r (es.foldl visit s) = (malformed r s || es.any (bad (fixed r))) := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih => simp [ih,bad_step,Bool.or_assoc]

theorem bad_iff : bad (fixed r) e = false ↔ HybridOK r e := by
  cases a : hybrid e <;> cases d : e.2.2.domain <;> cases n : e.2.2.additionalBooks <;>
    cases mode : fixed r <;> simp [bad,HybridOK,a,d,n,mode]

theorem keys_clean :
    (domains r (es.foldl visit {})).all (sameKey k) = true ↔
      ∀ e ∈ es, ∀ d ∈ tracked r e, k = d := by
  have empty : domains r {} = [] := by simp [domains]
  rw [List.all_eq_true]
  simp only [keys_iff,empty,List.not_mem_nil,false_or,sameKey_iff]
  constructor
  · exact fun h e mem d hit => h d ⟨e,mem,hit⟩
  rintro h d ⟨e,mem,hit⟩
  exact h e mem d hit

theorem regular_clean :
    regulars r (es.foldl visit {}) = false ↔ ∀ e ∈ es, forbidden r e = false := by
  have empty : regulars r {} = false := by simp [regulars]
  rw [regular_fold,empty,Bool.false_or,List.any_eq_false]
  simp only [Bool.not_eq_true]

theorem hybrids_clean :
    malformed r (es.foldl visit {}) = false ↔ ∀ e ∈ es, HybridOK r e := by
  have empty : malformed r {} = false := by simp [malformed]
  rw [bad_fold,empty,Bool.false_or,List.any_eq_false]
  simp only [Bool.not_eq_true,bad_iff]

theorem active_iff (success : rc = 0) (eligible : tx = payment ∨ tx = offerCreate) :
    check r tx rc env es = true ↔
      (tx = offerCreate → ∀ e ∈ es, HybridOK r e) ∧ DomainOK r es env := by
  have active : ¬((tx ≠ payment ∧ tx ≠ offerCreate) ∨ rc ≠ 0) := by
    simp [success]
    exact fun h => eligible.resolve_left h
  rw [check,finalize,if_neg active,← hybrids_clean]
  unfold DomainOK
  cases dom : env.txDomain with
  | none => by_cases isOffer : tx = offerCreate <;> simp [isOffer]
  | some id =>
    have lemma1 := keys_clean (r := r) (es := es) (k := id)
    rw [List.all_eq_true] at lemma1
    by_cases isOffer : tx = offerCreate <;>
      simp [isOffer,regular_clean,lemma1]

theorem check_iff : check r tx rc env es = true ↔ Allowed r tx rc env es := by
  by_cases rcOK : rc = 0
  · by_cases txOK : tx = payment ∨ tx = offerCreate
    · rw [active_iff rcOK txOK]
      simp only [Allowed,rcOK,txOK,true_implies]
    have neither := not_or.mp txOK
    simp [check,finalize,Allowed,neither.1,neither.2]
  simp [check,finalize,Allowed,rcOK]

theorem domains_distinct (r : Rules) (es : List Row) (s : Acc)
    (unique : (domains r s).Nodup) : (domains r (es.foldl visit s)).Nodup := by
  induction es generalizing s with
  | nil => exact unique
  | cons e es ih =>
    rw [List.foldl_cons]
    apply ih
    cases mode : skipDomain r <;> cases d : e.2.1.edit.deleted <;>
      simp [domains,visit,mode,d] at unique ⊢ <;> first | exact unique | exact no_duplicate _ _ unique

theorem domain_bound (ok : check r tx 0 env es = true)
    (eligible : tx = payment ∨ tx = offerCreate) (specified : env.txDomain = some k) :
    env.existsAt domainType k = true ∧
    (domains r (es.foldl visit {}) = [] ∨ domains r (es.foldl visit {}) = [k]) := by
  obtain ⟨hit,uniform,_⟩ := ((active_iff rfl eligible).mp ok).2 k specified
  have unique := domains_distinct r es {} (by simp [domains])
  have all := keys_clean.mpr uniform
  refine ⟨hit,?_⟩
  generalize domains r (es.foldl visit {}) = ks at all unique ⊢
  cases ks with
  | nil => exact Or.inl rfl
  | cons a tail =>
    rw [List.all_cons,Bool.and_eq_true,sameKey_iff] at all
    cases tail with
    | nil => simp [all.1]
    | cons b bs =>
      have eq := (sameKey_iff k b).mp (Bool.and_eq_true .. |>.mp all.2).1
      have ne := (List.nodup_cons.mp unique).1
      exact (ne (List.mem_cons.mpr (.inl (all.1.symm.trans eq)))).elim

theorem live_offer (ok : check r tx 0 env es = true)
    (eligible : tx = payment ∨ tx = offerCreate) (specified : env.txDomain = some k)
    (mem : e ∈ es) (alive : e.2.1.edit.deleted = false) (kind : offer e = true) :
    e.2.2.domain = some k := by
  obtain ⟨_,uniform,clean⟩ := ((active_iff rfl eligible).mp ok).2 k specified
  cases h : e.2.2.domain with
  | none =>
    have o := clean e mem
    simp [forbidden,regular,h,kind,alive] at o
  | some d =>
    have eq := uniform e mem d (by simp [tracked,alive,seen,kind,h])
    rw [eq]

theorem live_directory (ok : check r tx 0 env es = true)
    (eligible : tx = payment ∨ tx = offerCreate) (specified : env.txDomain = some k)
    (mem : e ∈ es) (alive : e.2.1.edit.deleted = false) (kind : directory e = true)
    (d : Key) (tag : e.2.2.domain = some d) : d = k := by
  have uniform := (((active_iff rfl eligible).mp ok).2 k specified).2.1
  exact (uniform e mem d (by simp [tracked,alive,seen,kind,tag])).symm

theorem hybrid_one (ok : check r offerCreate 0 env es = true)
    (onMode : fixed r = true) (mem : e ∈ es) (isHybrid : hybrid e = true) :
    e.2.2.domain.isSome = true ∧ e.2.2.additionalBooks = some 1 := by
  obtain ⟨valid,_,field,num⟩ :=
    ((active_iff rfl (.inr rfl)).mp ok).1 rfl e mem isHybrid
  rw [if_pos onMode] at num
  exact ⟨valid,by simpa [num] using field⟩

theorem deleted_domain (r : Rules) (e : Row) (gone : e.2.1.edit.deleted = true) :
    tracked r e = (if skipDomain r then none else seen e) ∧
    forbidden r e = (!skipRegular r && regular e) := by
  simp [tracked,forbidden,gone]

theorem every_offer_hybrid (ok : check r offerCreate 0 env es = true) :
    ∀ e ∈ es, HybridOK r e :=
  ((active_iff rfl (.inr rfl)).mp ok).1 rfl

theorem no_domain_payment (no : env.txDomain = none) :
    check r payment 0 env es = true := by
  apply (active_iff rfl (.inl rfl)).mpr
  simp [payment,offerCreate,DomainOK,no]

theorem restrict_rows {xs : List Row} (p : xs ⊆ es) (ok : check r tx rc env es = true) :
    check r tx rc env xs = true := by
  rw [check_iff] at ok ⊢
  intro success kind
  obtain ⟨hy,domain⟩ := ok success kind
  refine ⟨fun eq v mem => hy eq v (p mem),?_⟩
  intro id present
  obtain ⟨hit,uniform,good⟩ := domain id present
  exact ⟨hit,fun v mem => uniform v (p mem),fun v mem => good v (p mem)⟩

theorem reorder {xs : List Row} (p : xs.Perm es) : check r tx rc env xs = check r tx rc env es :=
  Bool.eq_iff_iff.mpr ⟨restrict_rows p.symm.subset,restrict_rows p.subset⟩

/-- No key touched by a successful domain Payment or OfferCreate can
    create or modify the domain that satisfies its own existence check.
    The base view need not use typed existence on misses. -/
theorem preserved_domain {x : InvariantView.Context} {t : InvariantView.Attempt}
    {fields : Key → InvariantDomain.Fields} {base : Env}
    (ran : StateTable.run x.base t.ops = some t.table)
    (types : (InvariantView.records x t).all InvariantCleanup.typeOK = true)
    (mode : fixed x.rules = true)
    (kind : x.tx = payment ∨ x.tx = offerCreate) (specified : base.txDomain = some k)
    (domainsOK : InvariantDomain.check x.rules x.tx 0 (InvariantDomain.attach x t fields) = true)
    (dexOK : check x.rules x.tx 0 (InvariantDomain.overlay base t)
      (InvariantDomain.attach x t fields) = true) :
    StateCell.active (t.table.item k) = false ∧
      StateTable.result x.base t.table k = x.base k ∧
      ((x.base k).isSome = true ∨ (t.table.item k = .empty ∧ base.existsAt domainType k = true)) := by
  have hit := (domain_bound (k := k) dexOK kind specified).1
  by_cases miss : t.table.item k = .empty
  · have yes : base.existsAt domainType k = true := by
      simpa [InvariantDomain.overlay,InvariantDomain.probe,miss] using hit
    simp [StateTable.result,miss,StateCell.applied,StateCell.active,yes]
  have tag : InvariantDomain.tags x t k = some domainType :=
    (InvariantDomain.probe_iff (base := base.existsAt) (t := t) (k := k)
      (fun eq => (miss eq).elim)).mp hit
  have ne : x.tx ≠ InvariantDomain.setType ∧ x.tx ≠ InvariantDomain.deleteType := by
    rcases kind with h|h <;> simp [h,payment,offerCreate,InvariantDomain.setType,
      InvariantDomain.deleteType]
  have no := InvariantDomain.domain_inactive ran types mode domainsOK ne.1 ne.2 tag
  have valid := (StateTable.run_valid ran).1 k
  cases state : t.table.item k <;> simp [state,StateCell.active,StateCell.Valid,StateTable.result,
    StateCell.applied] at no valid miss ⊢
  exact valid

theorem empty_additional (isHybrid : hybrid e = true)
    (present : e.2.2.domain.isSome = true) (empty : e.2.2.additionalBooks = some 0)
    (no : env.txDomain = none) :
    check r offerCreate 0 env [e] = true ↔ fixed r = false := by
  rw [active_iff rfl (.inr rfl)]
  cases mode : fixed r <;> simp [DomainOK,no,HybridOK,isHybrid,empty,present,mode]

theorem removed_regular (specified : env.txDomain = some k)
    (present : env.existsAt domainType k = true)
    (deleted : e.2.1.edit.deleted = true) (isOffer : offer e = true)
    (absent : e.2.2.domain = none) :
    check r payment 0 env [e] = true ↔ skipRegular r = true := by
  rw [active_iff rfl (.inl rfl)]
  simp [DomainOK,offerCreate,payment,specified,present,tracked,deleted,seen,isOffer,absent,
    forbidden,regular]

theorem removed_domain {d : Key} (specified : env.txDomain = some k)
    (present : env.existsAt domainType k = true)
    (deleted : e.2.1.edit.deleted = true) (isOffer : offer e = true)
    (other : e.2.2.domain = some d) (distinct : k ≠ d) :
    check r payment 0 env [e] = true ↔ skipDomain r = true := by
  rw [active_iff rfl (.inl rfl)]
  cases mode : skipDomain r <;>
    simp [DomainOK,offerCreate,payment,specified,present,tracked,deleted,seen,isOffer,other,
      forbidden,regular,distinct,mode]

end XRPL.InvariantDEX
