import BookStepGate
import StreamCleanup

/-! Selection of the single AMM target, and normalization of permanent removals. -/
namespace XRPL.BookStepMarket
open BookStep BookStepGate
open Activation (Rules)

variable {r : Rules} {c : Context} {m : Math} {o : Offer} {s : State}
  {x : Next} {pool : Option Offer} {i : Nat}

def target (r : Rules) (c : Context) (x : Next) :=
  match x.tip with
  | none => if ranked r c && !x.permanent.isEmpty then x.raw else none
  | some o => if stale r c x o then x.raw else some o.quality

def queries (c : Context) (q : Option Nat) :=
  if c.domain.isSome then [] else [q.bind (StepPolicy.threshold c.policy)]

theorem stale_iff :
    stale r c x o = true ↔ ranked r c = true ∧ x.permanent ≠ [] ∧
      ∃ q, x.raw = some q ∧ q ≠ o.quality := by
  cases h : x.raw <;> simp [stale,h,and_assoc]

theorem preserved (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) :
    let z := (execute r c m s o).state
    z.ammQueries = s.ammQueries ∧ z.counter = s.counter ∧
    ∀ i ∈ s.permanent, i ∈ z.permanent := by
  have same : (here s o).ammQueries = s.ammQueries ∧ (here s o).counter = s.counter ∧
      (here s o).permanent = s.permanent := by unfold here;split <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨q,n,p⟩ := same
  rw [split_action]
  cases move r c m s o with
  | stop | drop => simp [perform,remove,q,n,p]; try (intro i hi;exact Or.inl hi)
  | overflow => simp [perform,exception];split <;> simp [remove,q,n,p] <;> (intro i hi;exact Or.inl hi)
  | enter a =>
    cases h : o.callback with
    | some b => simp [perform,callback,h,q,n,p]
    | none => simp [perform,callback,h,exception];split <;> simp [remove,q,n,p] <;> (intro i hi;exact Or.inl hi)

theorem throughout (xs : List Next) :
    (loop r c m s xs).ammQueries = s.ammQueries ∧
    ∀ i ∈ s.permanent, i ∈ (loop r c m s xs).permanent := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,fun _ h => h⟩
  | cons x xs ih =>
    rw [loop]
    have mem : ∀ i ∈ s.permanent, i ∈ (take s x).permanent :=
      fun _ h => List.mem_append.mpr (.inl h)
    cases h : x.tip with
    | none => exact ⟨rfl,mem⟩
    | some o =>
      obtain ⟨q,_,incl⟩ := preserved r c m (take s x) o
      dsimp only
      split
      · exact ⟨ih.1.trans q,fun i k => ih.2 i (incl i (mem i k))⟩
      · exact ⟨q,fun i k => incl i (mem i k)⟩

theorem market (q : Option Nat) :
    let z := (amm r c m (take {} x) q pool).state
    z.ammQueries = queries c q ∧ ∀ i ∈ x.permanent, i ∈ z.permanent := by
  rw [amm,queries]
  split
  · exact ⟨rfl,fun _ h => h⟩
  cases pool with
  | none => exact ⟨rfl,fun _ h => h⟩
  | some o =>
    dsimp only
    apply And.intro (preserved r c m _ o).1
    exact (preserved r c m {(take {} x) with ammQueries := [q.bind (StepPolicy.threshold c.policy)]} o).2.2

theorem started (xs : List Next) :
    let z := start r c m x xs pool
    z.ammQueries = queries c (target r c x) ∧ ∀ i ∈ x.permanent, i ∈ z.permanent := by
  rw [start,target]
  cases h : x.tip with
  | none => exact market _
  | some o =>
    dsimp only
    split
    · exact market _
    obtain ⟨aq,ap⟩ := market (c:=c) (x:=x) (r:=r) (m:=m) (pool:=pool) (some o.quality)
    split
    · exact ⟨aq,ap⟩
    obtain ⟨eq,_,ep⟩ := preserved r c m
      (amm r c m (take {} x) (some o.quality) pool).state o
    split
    · exact ⟨(throughout xs).1.trans (eq.trans aq),
        fun i k => (throughout xs).2 i (ep i (ap i k))⟩
    · exact ⟨eq.trans aq,fun i k => ep i (ap i k)⟩

theorem unique (is : List Nat) : distinct is = Stream.unique is := by
  induction is with
  | nil => rfl
  | cons x xs ih => simp [distinct,Stream.unique,ih]

theorem membership : i ∈ (finish s).permanent ↔ i ∈ s.permanent := by
  simp only [finish,unique,(List.mergeSort_perm _ _).mem_iff,StreamCleanup.dedup]

theorem normalized (r : Rules) (c : Context) (m : Math) (xs : List Next) (pool : Option Offer) :
    let z := run r c m xs pool
    z.permanent.Nodup ∧ z.permanent.Pairwise (· ≤ ·) := by
  have step (s : State) :
      (finish s).permanent.Nodup ∧ (finish s).permanent.Pairwise (· ≤ ·) := by
    simp only [finish,unique]
    refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (StreamCleanup.no_repeat _),?_⟩
    simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp;omega) (by simp;omega) (Stream.unique s.permanent)
  exact step _

theorem queried (r : Rules) (c : Context) (m : Math) (xs : List Next) (pool : Option Offer) :
    let x := xs.headD ⟨none,[],0,none⟩
    (run r c m xs pool).ammQueries = queries c (target r c x) := by
  cases xs with
  | nil => exact (started (r:=r) (c:=c) (m:=m) (pool:=pool) (x:=⟨none,[],0,none⟩) []).1
  | cons x xs => exact (started (x:=x) (r:=r) (c:=c) (m:=m) (pool:=pool) xs).1

theorem retained (xs : List Next) (h : i ∈ x.permanent) :
    i ∈ (run r c m (x::xs) pool).permanent :=
  membership.mpr ((started (x:=x) (r:=r) (c:=c) (m:=m) (pool:=pool) xs).2 i h)

theorem stale_run (xs : List Next) (hit : x.tip = some o) (dirty : stale r c x o = true) :
    run r c m (x::xs) pool = finish (amm r c m (take {} x) x.raw pool).state := by
  simp [run,start,hit,dirty]

theorem domain_stale (xs : List Next) (hit : x.tip = some o)
    (dirty : stale r c x o = true) (inside : c.domain.isSome = true) :
    run r c m (x::xs) pool = finish (take {} x) := by
  rw [stale_run xs hit dirty];simp [amm,inside]

end XRPL.BookStepMarket
