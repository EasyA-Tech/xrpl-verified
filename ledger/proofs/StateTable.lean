import StateCell
import Arithmetic
import TreeUpdate
import Finality

/-! Histories on a finite overlay of a fixed base. Keys are full 256-bit
    digests. The projected table uses an extensional lookup function. -/
namespace XRPL.StateTable
open SHAMap (Key)
open StateCell (Item Cell Op)
open Accounting (Entry Change)
open TreeUpdate (sameKey sameKey_iff)

abbrev Base := Key → Option Entry

structure Table where
  item : Key → Cell
  destroyed : Int

def initial : Table := ⟨fun _ => .empty,0⟩

inductive Command where
  | atKey (k : Key) (o : Op)
  | burn (amount : Int)

def set (t : Table) (k : Key) (c : Cell) : Table :=
  {t with item := fun j => if sameKey j k then c else t.item j}

def read (b : Base) (t : Table) : Base := fun k => StateCell.visible (b k) (t.item k)
def result (b : Base) (t : Table) : Base := fun k => StateCell.applied (b k) (t.item k)

def Valid (b : Base) (t : Table) : Prop :=
  (∀ k, StateCell.Valid (b k) (t.item k)) ∧ 0 ≤ t.destroyed ∧ t.destroyed ≤ Arithmetic.hi

def Registered (b : Base) (t : Table) : Prop :=
  ∀ k, StateCell.registered (b k) (t.item k)

def step (b : Base) (t : Table) : Command → Option Table
  | .atKey k o => (StateCell.step (b k) (t.item k) o).map (set t k)
  | .burn n =>
    if 0 ≤ n ∧ n ≤ Arithmetic.hi then
      (Arithmetic.checkedAdd t.destroyed n).map fun fee => { t with destroyed := fee }
    else none

def replay (b : Base) (t : Table) : List Command → Option Table
  | [] => some t
  | o :: os => (step b t o).bind fun v => replay b v os

def run (b : Base) := replay b initial

def burns : List Command → Int
  | [] => 0
  | .atKey _ _ :: rest => burns rest
  | .burn n :: rest => n + burns rest

def touched : List Command → List Key
  | [] => []
  | .atKey k _ :: rest => k :: touched rest
  | .burn _ :: rest => touched rest

variable {b : Base} {t v u : Table} {k j : Key} {n : Int} {o : Command} {os : List Command}

theorem initial_valid (b : Base) : Valid b initial := ⟨fun _ => True.intro,by decide,by decide⟩

theorem initial_registered (b : Base) : Registered b initial := fun _ => True.intro

theorem read_iff (b : Base) (t : Table) : result b t = read b t ↔ Registered b t := by
  constructor
  · intro eq k; exact (StateCell.visible_iff ..).mp (congrFun eq k)
  · intro h; funext k; exact (StateCell.visible_iff ..).mpr (h k)

theorem set_self (t : Table) (k : Key) (c : Cell) : (set t k c).item k = c := by
  simp [set,sameKey_iff]

theorem set_other (ne : j ≠ k) (t : Table) (c : Cell) :
    (set t k c).item j = t.item j := by simp [set,sameKey_iff,ne]

theorem keyed_iff {cmd : Op} :
    step b t (.atKey k cmd) = some v ↔
      ∃ c, StateCell.step (b k) (t.item k) cmd = some c ∧ set t k c = v := by
  simp [step,Option.map_eq_some]

theorem burn_iff (ok : Valid b t) :
    step b t (.burn n) = some v ↔
      0 ≤ n ∧ t.destroyed + n ≤ Arithmetic.hi ∧ v = {t with destroyed := t.destroyed + n} := by
  have lo := ok.2.1
  have fits : Arithmetic.fits t.destroyed := ⟨by unfold Arithmetic.lo; omega,ok.2.2⟩
  rw [step,Arithmetic.checkedAdd_exact fits]
  split
  · rename_i h
    simp [Arithmetic.expected_some,Arithmetic.fits]
    constructor
    · rintro ⟨f,⟨⟨_,hi⟩,eq⟩,rfl⟩
      subst f; exact ⟨h.1,hi,rfl⟩
    · rintro ⟨_,hi,rfl⟩
      exact ⟨_,⟨⟨by unfold Arithmetic.lo; omega,hi⟩,rfl⟩,rfl⟩
  · simp; omega

theorem step_valid (ok : Valid b t) (hit : step b t o = some v) : Valid b v := by
  cases o with
  | atKey k cmd =>
    obtain ⟨c,entry,rfl⟩ := keyed_iff.mp hit
    refine ⟨?_,ok.2⟩
    intro j
    by_cases eq : j = k
    · subst j
      rw [set_self]
      exact StateCell.valid (ok.1 k) entry
    · rw [set_other eq]
      exact ok.1 j
  | burn n =>
    obtain ⟨lo,hi,rfl⟩ := (burn_iff ok).mp hit
    exact ⟨ok.1,Int.add_nonneg ok.2.1 lo,hi⟩

theorem replay_cons_iff :
    replay b t (o :: os) = some u ↔ ∃ v, step b t o = some v ∧ replay b v os = some u := by
  simp [replay,Option.bind_eq_some]

theorem replay_append (b : Base) (t : Table) (xs ys : List Command) :
    replay b t (xs ++ ys) = (replay b t xs).bind fun v => replay b v ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,replay]
    cases step b t x <;> simp [ih]

theorem valid (ok : Valid b t) (hit : replay b t os = some v) : Valid b v := by
  induction os generalizing t with
  | nil => cases hit; exact ok
  | cons _ _ ih =>
    obtain ⟨_,head,tail⟩ := replay_cons_iff.mp hit
    exact ih (step_valid ok head) tail

theorem run_valid (hit : run b os = some v) : Valid b v := valid (initial_valid _) hit

theorem burned (ok : Valid b t) (hit : replay b t os = some v) :
    v.destroyed = t.destroyed + burns os ∧ 0 ≤ burns os := by
  induction os generalizing t with
  | nil => cases hit; simp [burns]
  | cons o os ih =>
    obtain ⟨u,head,tail⟩ := replay_cons_iff.mp hit
    obtain ⟨fee,pos⟩ := ih (step_valid ok head) tail
    cases o with
    | atKey k cmd =>
      obtain ⟨_,_,rfl⟩ := keyed_iff.mp head
      exact ⟨fee,pos⟩
    | burn n =>
      obtain ⟨lo,_,rfl⟩ := (burn_iff ok).mp head
      exact ⟨fee.trans (Int.add_assoc ..),Int.add_nonneg lo pos⟩

theorem run_fee (hit : run b os = some v) :
    v.destroyed = burns os ∧ 0 ≤ burns os ∧ burns os ≤ Arithmetic.hi := by
  have eq := (burned (initial_valid b) hit).1
  simp only [initial,Int.zero_add] at eq
  rw [← eq]
  exact ⟨rfl,(run_valid hit).2⟩

theorem untouched (hit : replay b t os = some v) (unused : k ∉ touched os) : v.item k = t.item k := by
  induction os generalizing t with
  | nil => cases hit; rfl
  | cons o os ih =>
    obtain ⟨u,head,tail⟩ := replay_cons_iff.mp hit
    cases o with
    | atKey j cmd =>
      obtain ⟨_,_,rfl⟩ := keyed_iff.mp head
      have sep : k ≠ j ∧ k ∉ touched os := by simpa [touched] using unused
      exact (ih tail sep.2).trans (set_other sep.1 _ _)
    | burn n =>
      rw [step] at head
      split at head
      · obtain ⟨f,_,rfl⟩ := Option.map_eq_some.mp head
        exact ih (t := {t with destroyed := f}) tail unused
      · contradiction

theorem frame_outside (hit : run b os = some v) (unused : k ∉ touched os) :
    v.item k = .empty ∧ result b v k = b k ∧ read b v k = b k := by
  have miss : v.item k = .empty := untouched hit unused
  simp [miss,result,read,StateCell.visible,StateCell.applied]

def unique : List Key → List Key
  | [] => []
  | k :: ks =>
    let rest := unique ks
    if rest.any (sameKey k) then rest else k :: rest

theorem any_key (k : Key) (ks : List Key) : ks.any (sameKey k) = true ↔ k ∈ ks := by
  simp [List.any_eq_true,sameKey_iff]

theorem mem_unique (k : Key) (ks : List Key) : k ∈ unique ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [unique]
  | cons j ks ih =>
    rw [unique]
    by_cases seen : (unique ks).any (sameKey j) = true
    · have mem := (any_key ..).mp seen
      simp only [seen,if_true,List.mem_cons,← ih]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ mem) id⟩
    · simp [seen,ih]

theorem nodup_unique (ks : List Key) : (unique ks).Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons j ks ih =>
    rw [unique]
    split
    · exact ih
    · rename_i no
      exact List.nodup_cons.mpr ⟨fun h => no ((any_key ..).mpr h),ih⟩

def rank (k : Key) := Finality.number (List.ofFn k)
def leKey (i j : Key) : Bool := decide (rank i ≤ rank j)
def order (ks : List Key) := (unique ks).mergeSort leKey

/-- Add any desired untouched base keys to the support of this run. -/
def domain (os : List Command) (extra : List Key) := order (touched os ++ extra)

theorem rank_injective (eq : rank j = rank k) : j = k :=
  SHAMap.ofFn_unique (Finality.number_aux _ _ (by simp) 0 0 eq).2

theorem mem_order (k : Key) (ks : List Key) : k ∈ order ks ↔ k ∈ ks := by
  simp [order,List.mem_mergeSort,mem_unique]

theorem order_unique (ks : List Key) : (order ks).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_unique _)

theorem ascending (ks : List Key) : (order ks).Pairwise (fun x y => rank x < rank y) := by
  have sorted : (order ks).Pairwise (fun x y => leKey x y = true) := by
    apply List.sorted_mergeSort
    · simp [leKey]; intros; omega
    · simp [leKey]; intros; omega
  apply (sorted.and (order_unique ks)).imp
  intro x y h
  have le : rank x ≤ rank y := by simpa [leKey] using h.1
  exact Nat.lt_of_le_of_ne le (fun eq => h.2 (rank_injective eq))

theorem mem_domain (k : Key) (os : List Command) (extra : List Key) :
    k ∈ domain os extra ↔ k ∈ touched os ∨ k ∈ extra := by simp [domain,mem_order]

def Covers (t : Table) (ks : List Key) : Prop :=
  ∀ k, StateCell.active (t.item k) = true → k ∈ ks

theorem covers (hit : run b os = some v) (extra : List Key) : Covers v (domain os extra) := by
  intro k changed
  apply (mem_domain ..).mpr
  apply Or.inl
  apply Classical.byContradiction
  intro absent
  rw [(frame_outside hit absent).1] at changed
  contradiction

theorem outside {ks : List Key} (covered : Covers t ks) (absent : k ∉ ks) :
    result b t k = b k ∧ StateCell.visit (b k) (t.item k) = none := by
  have no : StateCell.active (t.item k) ≠ true := fun active => absent (covered _ active)
  cases eq : t.item k <;>
    simp [result,StateCell.visit,StateCell.applied,StateCell.active,eq] at *

def keys (t : Table) (ks : List Key) := ks.filter fun k => StateCell.active (t.item k)
def size (t : Table) (ks : List Key) := (keys t ks).length

def events (b : Base) (t : Table) (ks : List Key) : List (Key × Change) :=
  ks.filterMap fun k => (StateCell.visit (b k) (t.item k)).map fun c => (k,c)

def visits (b : Base) (t : Table) (ks : List Key) : List Change :=
  ks.filterMap fun k => StateCell.visit (b k) (t.item k)

def stable (b : Base) (t : Table) (ks : List Key) : List Entry :=
  ks.filterMap fun k => StateCell.frame (b k) (t.item k)

theorem event_keys (b : Base) (t : Table) (ks : List Key) :
    (events b t ks).map Prod.fst = keys t ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [events,keys,List.filterMap_cons,List.filter_cons] at *
    rw [← StateCell.active_visit (b k)]
    cases StateCell.visit (b k) (t.item k) <;> simp [ih]

theorem event_changes (b : Base) (t : Table) (ks : List Key) :
    (events b t ks).map Prod.snd = visits b t ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [events,visits,List.filterMap_cons] at *
    cases StateCell.visit (b k) (t.item k) <;> simp [ih]

theorem visit_size (b : Base) (t : Table) (ks : List Key) :
    (visits b t ks).length = size t ks := by
  rw [← event_changes,size,← event_keys b,List.length_map,List.length_map]

theorem event_sorted (b : Base) (t : Table) (os : List Command) (extra : List Key) :
    ((events b t (domain os extra)).map Prod.fst).Pairwise (fun x y => rank x < rank y) := by
  rw [event_keys]
  exact List.Pairwise.filter _ (ascending _)

theorem event_unique (b : Base) (t : Table) (os : List Command) (extra : List Key) :
    ((events b t (domain os extra)).map Prod.fst).Nodup := by
  rw [event_keys]
  exact List.Pairwise.filter _ (order_unique _)

theorem event_iff {ks : List Key} {c : Change} (covered : Covers t ks) :
    (k,c) ∈ events b t ks ↔ StateCell.visit (b k) (t.item k) = some c := by
  constructor
  · intro h
    obtain ⟨j,_,event⟩ := List.mem_filterMap.mp h
    obtain ⟨change,hit,eq⟩ := Option.map_eq_some.mp event
    cases eq
    exact hit
  · intro hit
    have active : StateCell.active (t.item k) = true := by
      rw [← StateCell.active_visit (b k),hit]; rfl
    exact List.mem_filterMap.mpr ⟨k,covered _ active,by simp [hit]⟩

/-- BaseUInt compares the first unequal unsigned byte, most significant first. -/
def value (x : Nat) (xs : SHAMap.Blob) : Nat :=
  xs.foldl (fun acc d => acc*256 + d.val) x

theorem prefix_less {xs ys : SHAMap.Blob} (len : xs.length = ys.length)
    {m n : Nat} (lt : m < n) : value m xs < value n ys := by
  induction xs generalizing ys m n with
  | nil => cases ys <;> simp_all [value]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      exact ih (ys := ys) (m := m*256+a.val) (n := n*256+b.val)
        (Nat.succ.inj len) (by omega)

theorem bytes_lt {xs ys : SHAMap.Blob} (len : xs.length = ys.length) (prefixNumber : Nat) :
    value prefixNumber xs < value prefixNumber ys ↔ List.Lex (· < ·) xs ys := by
  induction xs generalizing ys prefixNumber with
  | nil =>
    cases ys
    · constructor
      · intro bad; exact (Nat.lt_irrefl _ bad).elim
      · intro bad; cases bad
    · contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      have same := Nat.succ.inj len
      change value (prefixNumber*256+a.val) xs < value (prefixNumber*256+b.val) ys ↔ _
      constructor
      · intro lt
        by_cases eq : a = b
        · subst b; exact .cons ((ih same _).mp lt)
        · apply List.Lex.rel
          have diff : a.val ≠ b.val := fun e => eq (Fin.ext e)
          have le : ¬prefixNumber*256+b.val < prefixNumber*256+a.val :=
            fun rev => Nat.not_lt.mpr (Nat.le_of_lt lt) (prefix_less same.symm rev)
          exact show a.val < b.val by omega
      · intro cmp
        cases cmp with
        | rel ab => exact prefix_less same (Nat.add_lt_add_left ab _)
        | cons tail => exact (ih same _).mpr tail

theorem visit_order (b : Base) (t : Table) (os : List Command) (extra : List Key) :
    (events b t (domain os extra)).Pairwise
      (fun x y => List.Lex (· < ·) (List.ofFn x.1) (List.ofFn y.1)) := by
  apply (List.pairwise_map.mp (event_sorted b t os extra)).imp
  intro i j lt
  exact (bytes_lt (by simp) 0).mp lt

/-- Projecting onto one key removes all interleaving commands at other keys. -/
def localOps (k : Key) : List Command → List Op
  | [] => []
  | .burn _ :: rest => localOps k rest
  | .atKey j op :: rest =>
    if sameKey k j then op :: localOps k rest else localOps k rest

def localRun (base : Option Entry) (c : Cell) : List Op → Option Cell
  | [] => some c
  | o :: ops => (StateCell.step base c o).bind fun next => localRun base next ops

theorem project (hit : replay b t os = some v) (k : Key) :
    localRun (b k) (t.item k) (localOps k os) = some (v.item k) := by
  induction os generalizing t with
  | nil => cases hit; rfl
  | cons o os ih =>
    obtain ⟨u,head,tail⟩ := replay_cons_iff.mp hit
    specialize ih tail
    cases o with
    | burn n =>
      have same : u.item = t.item := by
        rw [step] at head
        split at head
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp head; rfl
        · contradiction
      rw [same] at ih
      exact ih
    | atKey j op =>
      obtain ⟨c,localStep,rfl⟩ := keyed_iff.mp head
      by_cases eq : k = j
      · subst j
        rw [set_self] at ih
        simpa only [localOps,if_pos ((sameKey_iff k k).mpr rfl),localRun,localStep,
          Option.some_bind] using ih
      · rw [set_other eq] at ih
        simpa [localOps,sameKey_iff,eq] using ih

theorem same_projection {os' : List Command} (left : run b os = some t) (right : run b os' = some v)
    (same : ∀ k, localOps k os = localOps k os') (fees : burns os = burns os') : t = v := by
  have items : t.item = v.item := by
    funext k
    have h := project left k
    rw [same k] at h
    exact Option.some.inj (h.symm.trans (project right k))
  have charges := (run_fee left).1.trans (fees.trans (run_fee right).1.symm)
  cases t; cases v; simp_all

def Ready (b : Base) (t : Table) (os : List Command) : Prop :=
  (∀ n, Command.burn n ∈ os → 0 ≤ n) ∧ t.destroyed + burns os ≤ Arithmetic.hi ∧
  ∀ k, ∃ c, localRun (b k) (t.item k) (localOps k os) = some c

theorem burn_nonneg (pos : ∀ n, Command.burn n ∈ os → 0 ≤ n) : 0 ≤ burns os := by
  induction os with
  | nil => exact Int.le_refl 0
  | cons o os ih =>
    specialize ih (fun n mem => pos _ (List.mem_cons_of_mem _ mem))
    cases o with
    | atKey => exact ih
    | burn n => exact Int.add_nonneg (pos n List.mem_cons_self) ih

theorem nonnegative_calls (ok : Valid b t) (hit : replay b t os = some v) :
    ∀ n, Command.burn n ∈ os → 0 ≤ n := by
  induction os generalizing t with
  | nil => simp
  | cons o os ih =>
    obtain ⟨_,head,tail⟩ := replay_cons_iff.mp hit
    intro n mem
    rcases List.mem_cons.mp mem with first | later
    · subst o; exact ((burn_iff ok).mp head).1
    · exact ih (step_valid ok head) tail _ later

theorem ready (ok : Valid b t) (hit : replay b t os = some v) : Ready b t os := by
  refine ⟨nonnegative_calls ok hit,?_,fun k => ⟨_,project hit k⟩⟩
  rw [← (burned ok hit).1]
  exact (valid ok hit).2.2

theorem progress (ok : Valid b t) (pre : Ready b t (o :: os)) :
    ∃ v, step b t o = some v ∧ Ready b v os := by
  obtain ⟨positive,hi,localReady⟩ := pre
  have pos : ∀ n, Command.burn n ∈ os → 0 ≤ n :=
    fun n mem => positive _ (List.mem_cons_of_mem _ mem)
  cases o with
  | burn n =>
    have lo := positive n List.mem_cons_self
    have after := burn_nonneg pos
    rw [burns,← Int.add_assoc] at hi
    refine ⟨_,(burn_iff ok).mpr ⟨lo,by omega,rfl⟩,pos,hi,localReady⟩
  | atKey j op =>
    obtain ⟨last,seen⟩ := localReady j
    rw [localOps,if_pos ((sameKey_iff ..).mpr rfl),localRun,Option.bind_eq_some] at seen
    obtain ⟨c,head,tail⟩ := seen
    refine ⟨set t j c,keyed_iff.mpr ⟨c,head,rfl⟩,pos,hi,?_⟩
    intro k
    by_cases eq : k = j
    · subst j
      rw [set_self]
      exact ⟨_,tail⟩
    · rw [set_other eq]
      simpa [localOps,sameKey_iff,eq] using localReady k

theorem replay_iff (ok : Valid b t) : (∃ v, replay b t os = some v) ↔ Ready b t os := by
  constructor
  · rintro ⟨_,hit⟩; exact ready ok hit
  induction os generalizing t with
  | nil => exact fun _ => ⟨_,rfl⟩
  | cons o os ih =>
    intro pre
    obtain ⟨v,head,tail⟩ := progress ok pre
    obtain ⟨u,rest⟩ := ih (step_valid ok head) tail
    exact ⟨u,replay_cons_iff.mpr ⟨_,head,rest⟩⟩

theorem rearrange {os' : List Command} (left : run b os = some t)
    (same : ∀ k, localOps k os = localOps k os') (fees : burns os = burns os')
    (pos : ∀ n, Command.burn n ∈ os' → 0 ≤ n) : run b os' = some t := by
  have pre : Ready b initial os' := by
    obtain ⟨_,hi,enabled⟩ := ready (initial_valid b) left
    refine ⟨pos,by rw [← fees]; exact hi,?_⟩
    intro k; rw [← same]; exact enabled k
  obtain ⟨v,right⟩ := (replay_iff (initial_valid b)).mpr pre
  rw [same_projection left right same fees]
  exact right

end XRPL.StateTable
