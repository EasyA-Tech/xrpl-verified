import BridgeWitness

/-! The destination bridge tracks a consumed prefix and an outstanding
    sequence window for account creation. The upper bound uses uint64_t. -/
namespace XRPL.BridgeWindow
open BridgeWitness (Vote Env Unique Eligible add Quorum selected)

structure Pending where
  page : Nat
  votes : List Vote
  deriving DecidableEq

abbrev Slots := Nat → Option Pending

structure State where
  cursor : Nat
  slots : Slots

def empty : State := ⟨0,fun _ => none⟩

def Valid (s : State) :=
  s.cursor < 2^64 ∧ ∀ k row, s.slots k = some row →
    s.cursor < k ∧ k < s.cursor + 128 ∧ k < 2^64 ∧ Unique row.votes

def gate (cursor k : Nat) : Int :=
  if k ≤ cursor then 181 else if (cursor + 128) % 2^64 ≤ k then 182 else 0

def votes (s : State) (k : Nat) := ((s.slots k).map Pending.votes).getD []
def collect (s : State) (k : Nat) (e : Env) (a : Vote) := add e (votes s k) a

def ready (s : State) (k : Nat) (e : Env) (a : Vote) :=
  if s.cursor + 1 = k then (collect s k e a).rewards else none

def hold (s : State) (k : Nat) (e : Env) (a : Vote) (page : Nat) : State :=
  ⟨s.cursor,fun n => if n = k then some ⟨page,(collect s k e a).votes⟩ else s.slots n⟩

def advance (s : State) (k : Nat) : State :=
  ⟨k,fun n => if n = k then none else s.slots n⟩

inductive Edit where
  | store (k : Nat)
  | consume (k : Nat) (rs : List Nat)
  | skip
  deriving DecidableEq

inductive Step : State → Edit → State → Prop where
  | store (s : State) (k : Nat) (e : Env) (a : Vote) (page : Nat) :
      gate s.cursor k = 0 → Eligible e a → ready s k e a = none →
      (∀ row, s.slots k = some row → page = row.page) →
      Step s (.store k) (hold s k e a page)
  | consume (s : State) (k : Nat) (e : Env) (a : Vote) (rs : List Nat) :
      gate s.cursor k = 0 → Eligible e a → ready s k e a = some rs →
      Step s (.consume k rs) (advance s k)
  | skip (s : State) : Step s .skip s

inductive Trace : State → List Edit → State → Prop where
  | nil (s : State) : Trace s [] s
  | cons {s u v : State} {x : Edit} {xs : List Edit} :
      Step s x u → Trace u xs v → Trace s (x::xs) v

def consumed : Edit → Option Nat
  | .consume k _ => some k
  | _ => none

variable {s u v : State} {k n page : Nat} {x : Edit} {xs : List Edit}
  {e : Env} {a : Vote} {rs : List Nat}

theorem empty_valid : Valid empty := by simp [Valid,empty]

theorem gate_iff : gate n k = 0 ↔ n < k ∧ k < (n + 128) % 2^64 := by
  unfold gate
  split
  · omega
  split <;> omega

theorem past : gate n k = 181 ↔ k ≤ n := by
  unfold gate
  split
  · omega
  split <;> omega

theorem cutoff : gate n k = 182 ↔ n < k ∧ (n+128) % 2^64 ≤ k := by
  unfold gate
  split
  · omega
  split <;> omega

theorem range_iff : gate n k = 0 ↔
    n + 128 < 2^64 ∧ n < k ∧ k < n + 128 := by
  rw [gate_iff]
  constructor
  · rintro ⟨lo,hi⟩
    have w := Nat.mod_lt (n+128) (by decide : 0 < 2^64)
    have room : n + 128 < 2^64 := by omega
    rw [Nat.mod_eq_of_lt room] at hi
    exact ⟨room,lo,hi⟩
  rintro ⟨room,lo,hi⟩
  rw [Nat.mod_eq_of_lt room]
  exact ⟨lo,hi⟩

theorem closed (full : 2^64 ≤ n+128) (future : n < k) : gate n k = 182 := by
  rw [cutoff]; exact ⟨future,by omega⟩

theorem ready_iff : ready s k e a = some rs ↔
    s.cursor + 1 = k ∧ Quorum e (selected true a.fields (collect s k e a).votes) rs := by
  by_cases next : s.cursor + 1 = k <;> simp [ready,next,collect,BridgeWitness.add_iff]

theorem votes_unique (ok : Valid s) (k : Nat) : Unique (votes s k) := by
  cases h : s.slots k with
  | none => simp [votes,h,Unique]
  | some r => simpa [votes,h] using (ok.2 _ _ h).2.2.2

theorem stored (s : State) (k : Nat) (e : Env) (a : Vote) (p : Nat) :
    (hold s k e a p).slots k = some ⟨p,(collect s k e a).votes⟩ := by simp [hold]

theorem frozen (s : State) (k : Nat) : (advance s k).slots k = none := by simp [advance]

theorem step (ok : Valid s) (h : Step s x u) : Valid u := by
  cases h with
  | skip => exact ok
  | store id e a page pass _ _ _ =>
    obtain ⟨fits,lo,hi⟩ := range_iff.mp pass
    refine ⟨ok.1,?_⟩
    intro n row mem
    by_cases same : n = id
    · subst n
      rw [stored] at mem
      cases Option.some.inj mem
      exact ⟨lo,hi,by omega,BridgeWitness.add_unique e a (votes_unique ok _)⟩
    exact ok.2 _ _ (by simpa [hold,same] using mem)
  | consume id e a rs pass _ go =>
    obtain ⟨fits,lo,hi⟩ := range_iff.mp pass
    obtain ⟨next,_⟩ := ready_iff.mp go
    refine ⟨by simp only [advance]; omega,?_⟩
    intro n row mem
    by_cases same : n = id
    · subst n; rw [frozen] at mem; contradiction
    obtain ⟨l,r,width,nd⟩ := ok.2 n row (by simpa [advance,same] using mem)
    exact ⟨by simp only [advance]; omega,by simp only [advance]; omega,width,nd⟩

theorem valid (ok : Valid s) (tr : Trace s xs v) : Valid v := by
  induction tr with
  | nil => exact ok
  | cons h _ ih => exact ih (step ok h)

theorem next_only (h : Step s x u) :
    u.cursor = s.cursor + (consumed x).toList.length := by
  cases h with
  | consume k _ _ _ _ _ go => exact (ready_iff.mp go).1.symm
  | _ => rfl

theorem counted (tr : Trace s xs v) :
    v.cursor = s.cursor + (xs.filterMap consumed).length := by
  induction tr with
  | nil => simp
  | @cons s u v x xs h _ ih =>
    rw [ih,next_only h]
    cases x <;> simp [consumed] <;> omega

theorem monotone (tr : Trace s xs v) : s.cursor ≤ v.cursor := by
  rw [counted tr]; omega

theorem order (tr : Trace s xs v) :
    xs.filterMap consumed = List.range' (s.cursor+1) (v.cursor-s.cursor) := by
  induction tr with
  | nil => simp
  | @cons s u v x xs h tl ih =>
    have lo := monotone tl
    cases h with
    | skip => exact ih
    | store => exact ih
    | consume id e a rs _ _ go =>
      obtain ⟨next,_⟩ := ready_iff.mp go
      simp only [advance] at ih lo
      rw [show v.cursor-s.cursor = (v.cursor-id)+1 by omega,List.range'_succ]
      simp only [List.filterMap_cons,consumed,ih,next,Nat.one_mul]

theorem distinct (tr : Trace s xs v) : (xs.filterMap consumed).Nodup := by
  rw [order tr]; exact List.nodup_range' _ (by decide)

theorem member (tr : Trace s xs v) :
    k ∈ xs.filterMap consumed ↔ s.cursor < k ∧ k ≤ v.cursor := by
  rw [order tr,List.mem_range'_1]
  omega

theorem once (tr : Trace s xs u) (later : Trace u ys v)
    (mem : k ∈ xs.filterMap consumed) :
    gate u.cursor k = 181 ∧ gate v.cursor k = 181 ∧ k ∉ ys.filterMap consumed := by
  obtain ⟨_,hi⟩ := (member tr).mp mem
  have lo := monotone later
  rw [past,past,member later]
  omega

theorem frame (h : Step s x u) (other : x ≠ .store k)
    (outside : ∀ rs, x ≠ .consume k rs) : u.slots k = s.slots k := by
  cases h with
  | skip => rfl
  | store id _ _ _ _ _ _ _ =>
    have ne : k ≠ id := fun eq => other (by rw [eq])
    simp [hold,ne]
  | consume id _ _ rs _ _ _ =>
    have ne : k ≠ id := fun eq => outside rs (by rw [eq])
    simp [advance,ne]

theorem earlier (tr : Trace s xs v) (prev : k ≤ s.cursor) :
    v.slots k = s.slots k ∧ .store k ∉ xs := by
  induction tr with
  | nil => simp
  | @cons s u v x xs h _ ih =>
    have next := next_only h
    have no : x ≠ .store k := by
      intro eq; subst x
      cases h with
      | store _ _ _ _ ok _ _ _ => exact (Nat.not_lt_of_ge prev) (gate_iff.mp ok).1
    have skip : ∀ rs, x ≠ .consume k rs := by
      intro rs eq; subst x
      cases h with
      | consume _ _ _ _ ok _ _ => exact (Nat.not_lt_of_ge prev) (gate_iff.mp ok).1
    obtain ⟨eq,inside⟩ := ih (by omega)
    exact ⟨eq.trans (frame h no skip),by simp [Ne.symm no,inside]⟩

theorem certificate (h : Step s (.consume k rs) u) :
    k = s.cursor+1 ∧ u = advance s k ∧
    ∃ e a, Eligible e a ∧ a.reward ∈ rs ∧
      Quorum e (selected true a.fields (collect s k e a).votes) rs := by
  cases h with
  | consume _ e a _ _ ok go =>
    obtain ⟨next,quorum⟩ := ready_iff.mp go
    exact ⟨next.symm,rfl,e,a,ok,BridgeWitness.fresh_reward
      (BridgeWitness.key_iff.mpr ok) (BridgeWitness.add_iff.mpr quorum),quorum⟩

theorem pending (h : Step s (.store k) u) :
    s.cursor = u.cursor ∧
    ∃ e a p, Eligible e a ∧ a ∈ (collect s k e a).votes ∧
      u.slots k = some ⟨p,(collect s k e a).votes⟩ ∧
      (∀ row, s.slots k = some row → p = row.page) ∧
      (s.cursor+1 = k → (collect s k e a).rewards = none) := by
  cases h with
  | store _ e a p _ ok wait old =>
    refine ⟨rfl,e,a,p,ok,BridgeWitness.add_mem (BridgeWitness.key_iff.mpr ok),stored ..,old,?_⟩
    intro next
    simpa only [ready,next,if_true] using wait

theorem progress_bound (tr : Trace s xs v) (start : s.cursor ≤ 2^64 - 128) :
    v.cursor ≤ 2^64 - 128 := by
  induction tr with
  | nil => exact start
  | cons h _ ih =>
    apply ih
    cases h with
    | consume _ _ _ _ pass _ go =>
      have room := (range_iff.mp pass).1
      have next := (ready_iff.mp go).1
      simp only [advance]; omega
    | _ => exact start

theorem maximum (tr : Trace empty xs v) :
    v.cursor ≤ 2^64-128 ∧ v.cursor = (xs.filterMap consumed).length := by
  exact ⟨progress_bound tr (by decide),by simpa [empty] using counted tr⟩

end XRPL.BridgeWindow
