import BrokerVisit

/-! Executable ValidLoanBroker finalizer, with its acceptance conditions
    phrased directly on keyed callback lists. -/
namespace XRPL.InvariantBroker
open Activation (Rules)
open FieldPolicy (v11 v12)
open LoanSchedule (Index)
open BrokerAssets (owners sequenceNo domain vaultRef brokerRef accountID holds)
open BrokerPolicy (Sound MayRemove)
open BrokerVisit (tag key prior final before Discovered Removed removed Latest Direct collect)

abbrev Env := BrokerPolicy.Context
abbrev Fields := BrokerVisit.Endpoints
abbrev Row := SHAMap.Key × InvariantCleanup.Event × (FieldPolicy.Fields × Fields)
def shared (x : Row) : FieldPolicy.Row := (x.1,x.2.1,x.2.2.1)

def eraseOK (r : Rules) (tx : Nat) (e : Env) (s : BrokerVisit.Log) :=
  if v11 r then
    match s with
    | .many => false
    | .one x => BrokerPolicy.remove tx e (prior x)
    | .empty => true
  else true

def evaluate (r : Rules) (tx : Nat) (e : Env) (i : Index) (x : Option Row) :=
  match x with
  | some direct => BrokerPolicy.entry r tx e (before direct) (final direct)
  | none =>
    match e.broker i with
    | none => false
    | some t => BrokerPolicy.entry r tx e none t

def check (r : Rules) (tx : Nat) (_rc : Int) (env : Env) (rs : List Row) : Bool :=
  if !eraseOK r tx env (BrokerVisit.gone rs) then false
  else
    let brokers := collect env rs
    brokers.ids.all fun i => evaluate r tx env i (brokers.latest i)

def Deletions (r : Rules) (tx : Nat) (e : Env) (rs : List Row) :=
  v11 r = true → (rs.filter removed).length ≤ 1 ∧
    ∀ x ∈ rs, Removed x → MayRemove tx e (prior x)

def Fetched (r : Rules) (tx : Nat) (e : Env) (i : Index) :=
  ∃ t, e.broker i = some t ∧ Sound r tx e none t

structure Valid (r : Rules) (tx : Nat) (e : Env) (rs : List Row) : Prop where
  deletions : Deletions r tx e rs
  direct : ∀ i x, Latest rs i x → Sound r tx e (before x) (final x)
  fetched : ∀ i, Discovered e rs i → (∀ x ∈ rs, ¬Direct i x) → Fetched r tx e i

variable {r : Rules} {tx : Nat} {rc : Int} {env : Env} {rs ss : List Row} {x : Row} {i : Index}

theorem erase_track (xs : List Row) :
    eraseOK r tx env (BrokerVisit.track xs) = true ↔
    (v11 r = true → xs.length ≤ 1 ∧ ∀ x ∈ xs, MayRemove tx env (prior x)) := by
  cases xs with
  | nil => simp [eraseOK,BrokerVisit.track]
  | cons x xs =>
    cases xs <;> cases hv : v11 r <;>
      simp [eraseOK,hv,BrokerVisit.track,BrokerPolicy.remove_iff]

theorem erase_iff :
    eraseOK r tx env (BrokerVisit.gone rs) = true ↔ Deletions r tx env rs := by
  rw [BrokerVisit.gone_eq,erase_track]
  simp [Deletions,List.mem_filter,BrokerVisit.removed_iff]

theorem fallback_iff : evaluate r tx env i none = true ↔ Fetched r tx env i := by
  cases h : env.broker i <;> simp [evaluate,Fetched,h,BrokerPolicy.entry_iff]

theorem check_iff : check r tx rc env rs = true ↔ Valid r tx env rs := by
  simp [check,erase_iff,List.all_eq_true,BrokerVisit.collect_mem]
  constructor
  · rintro ⟨del,ok⟩
    refine ⟨del,?_,?_⟩
    · intro i x latest
      have pass := ok i (BrokerVisit.latest_direct latest)
      rw [BrokerVisit.latest_some.mpr latest] at pass
      exact BrokerPolicy.entry_iff.mp pass
    · intro i discovered none
      have pass := ok i discovered
      rw [BrokerVisit.latest_none.mpr none] at pass
      exact fallback_iff.mp pass
  · intro h
    refine ⟨h.deletions,?_⟩
    intro i discovered
    cases eq : (collect env rs).latest i with
    | none => exact fallback_iff.mpr (h.fetched i discovered (BrokerVisit.latest_none.mp eq))
    | some x =>
      exact BrokerPolicy.entry_iff.mpr (h.direct i x (BrokerVisit.latest_some.mp eq))

theorem ignores_result (r : Rules) (tx : Nat) (rc rc' : Int) (env : Env) (rs : List Row) :
    check r tx rc env rs = check r tx rc' env rs := rfl

theorem erase_count (h : Valid r tx env rs) (onRule : v11 r = true) :
    (rs.filter removed).length ≤ 1 := (h.deletions onRule).1

theorem may_remove (h : Valid r tx env rs) (onRule : v11 r = true)
    (mem : x ∈ rs) (del : Removed x) :
    MayRemove tx env (prior x) := (h.deletions onRule).2 x mem del

theorem only_deletion (h : Valid r tx env rs) (onRule : v11 r = true)
    (mem : x ∈ rs) (del : Removed x) : rs.filter removed = [x] := by
  have present := List.mem_filter.mpr ⟨mem,BrokerVisit.removed_iff.mpr del⟩
  have lim := erase_count h onRule
  cases q : rs.filter removed with
  | nil => simp [q] at present
  | cons a as =>
    cases as
    · simp [q] at present
      rw [present]
    · simp [q] at lim

theorem other_type (h : Valid r tx env rs) (onRule : v11 r = true) (ne : tx ≠ 75) :
    rs.filter removed = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro y mem rem
  exact ne (may_remove h onRule mem (BrokerVisit.removed_iff.mp rem)).1

theorem directly_checked (h : Valid r tx env rs) (unique : (rs.map Prod.fst).Nodup)
    (mem : x ∈ rs) (broker : tag x = 136) :
    Sound r tx env (before x) (final x) :=
  h.direct (key x) x (BrokerVisit.unique_latest unique mem ⟨broker,rfl⟩)

theorem all_checked (h : Valid r tx env rs) (seen : Discovered env rs i) :
    (∃ x, Latest rs i x ∧ Sound r tx env (before x) (final x)) ∨ Fetched r tx env i := by
  cases eq : (collect env rs).latest i with
  | none => exact .inr (h.fetched i seen (BrokerVisit.latest_none.mp eq))
  | some x =>
    have latest := BrokerVisit.latest_some.mp eq
    exact .inl ⟨x,latest,h.direct i x latest⟩

theorem via_line (h : Valid r tx env rs) (mem : x ∈ rs) (line : tag x = 114)
    (link : BrokerVisit.Linked env x.2.2.2.low i ∨ BrokerVisit.Linked env x.2.2.2.high i)
    (no : ∀ y ∈ rs, ¬Direct i y) : Fetched r tx env i :=
  h.fetched i (.inr (.inl ⟨x,mem,line,link⟩)) no

theorem via_mpt (h : Valid r tx env rs) (mem : x ∈ rs) (mpt : tag x = 127)
    (link : BrokerVisit.Linked env (accountID (final x)) i)
    (no : ∀ y ∈ rs, ¬Direct i y) : Fetched r tx env i :=
  h.fetched i (.inr (.inr ⟨x,mem,mpt,link⟩)) no

theorem via_root (h : Valid r tx env rs) (mem : x ∈ rs) (root : tag x = 97)
    (link : brokerRef (final x) = some i)
    (no : ∀ y ∈ rs, ¬Direct i y) : Fetched r tx env i :=
  h.fetched i (.inl ⟨x,mem,.inr ⟨root,link⟩⟩) no

theorem direct_sequence (h : Valid r tx env rs) (unique : (rs.map Prod.fst).Nodup)
    (mem : x ∈ rs) (broker : tag x = 136) (old : x.2.1.edit.before ≠ none) :
    (sequenceNo (prior x)).toNat ≤ (sequenceNo (final x)).toNat := by
  apply BitVec.le_def.mp
  apply (directly_checked h unique mem broker).monotone
  cases eq : x.2.1.edit.before <;> simp [before,eq] at old ⊢

theorem both_states (h : Valid r tx env rs) (onRule : v11 r = true)
    (unique : (rs.map Prod.fst).Nodup) (mem : x ∈ rs)
    (del : Removed x) (same : InvariantCleanup.typeOK x.2.1 = true) :
    MayRemove tx env (prior x) ∧ Sound r tx env (some (prior x)) (final x) := by
  have broker : tag x = 136 := by
    simp only [InvariantCleanup.typeOK,del.2,Bool.and_eq_true,Option.all_some,beq_iff_eq] at same
    exact same.1.symm
  have present : before x = some (prior x) := by
    have b := del.2
    unfold InvariantCleanup.source at b
    cases eq : x.2.1.edit.before <;> simp [before,eq] at b ⊢
  rw [← present]
  exact ⟨may_remove h onRule mem del,directly_checked h unique mem broker⟩

theorem perm_valid (perm : rs.Perm ss) (unique : (ss.map Prod.fst).Nodup)
    (h : Valid r tx env ss) : Valid r tx env rs := by
  refine ⟨?_,?_,?_⟩
  · unfold Deletions
    simp only [(perm.filter removed).length_eq,perm.mem_iff]
    exact h.deletions
  · intro i x latest
    exact h.direct i x (BrokerVisit.unique_latest unique
      (perm.mem_iff.mp (BrokerVisit.latest_mem latest)) latest.1)
  · intro i seen none
    apply h.fetched i
    · simpa only [Discovered,perm.mem_iff] using seen
    · simpa only [perm.mem_iff] using none

theorem permute (perm : rs.Perm ss) (unique : (rs.map Prod.fst).Nodup) :
    check r tx rc env rs = check r tx rc env ss := by
  rw [Bool.eq_iff_iff,check_iff,check_iff]
  exact ⟨perm_valid perm.symm unique,perm_valid perm ((perm.map Prod.fst).nodup_iff.mp unique)⟩

theorem empty (r : Rules) (tx : Nat) (rc : Int) (env : Env) :
    check r tx rc env [] = true := by
  apply check_iff.mpr
  refine ⟨by simp [Deletions],?_,?_⟩
  · intro i x latest
    have := BrokerVisit.latest_mem latest
    contradiction
  · simp [Discovered]

end XRPL.InvariantBroker
