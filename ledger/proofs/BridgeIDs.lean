import BridgeSetup
import BridgeWitness

/-! One projection per full bridge specification. The numeric component
    of the claim key is 64 bits but ordinary allocation uses uint32_t. -/
namespace XRPL.BridgeIDs
open BridgeSetup (Spec Row)
open BridgeWitness (Vote Unique)

structure Claim where
  owner : Nat
  source : Nat
  reward : Int
  page : Nat
  votes : List Vote
  deriving DecidableEq, Repr

abbrev Slots := Nat → Option Claim

structure State where
  cursor : Nat
  slots : Slots

def empty : State := ⟨0,fun _ => none⟩

def update (s : State) (id : Nat) (row : Option Claim) : State :=
  {s with slots := fun k => if k = id then row else s.slots k}

def next (cursor : Nat) := (cursor+1) % 2^32
def issue (s : State) (a : Claim) :=
  {update s (next s.cursor) (some a) with cursor := next s.cursor}

def Valid (s : State) :=
  s.cursor < 2^32 ∧ ∀ k a, s.slots k = some a →
    0 < k ∧ k ≤ s.cursor ∧ Unique a.votes

def Retired (s : State) (id : Nat) := id ≤ s.cursor ∧ s.slots id = none

inductive Edit where
  | allocate (id : Nat)
  | amend (id : Nat)
  | consume (id : Nat)
  | skip
  deriving DecidableEq, Repr

inductive Step : State → Edit → State → Prop where
  | allocate (s : State) (a : Claim) : next s.cursor ≠ 0 →
      s.slots (next s.cursor) = none → a.votes = [] →
      Step s (.allocate (next s.cursor)) (issue s a)
  | amend (s : State) (k : Nat) (a : Claim) (vs : List Vote) :
      s.slots k = some a → (Unique a.votes → Unique vs) →
      Step s (.amend k) (update s k (some {a with votes := vs}))
  | consume (s : State) (k : Nat) (a : Claim) : s.slots k = some a →
      Step s (.consume k) (update s k none)
  | skip (s : State) : Step s .skip s

inductive Trace : State → List Edit → State → Prop where
  | nil (s : State) : Trace s [] s
  | cons {s e u es v} : Step s e u → Trace u es v → Trace s (e::es) v

variable {s u v : State} {id k : Nat} {a : Claim} {e : Edit} {es : List Edit}

theorem empty_valid : Valid empty := by simp [empty,Valid]

theorem here (s : State) (id : Nat) (row : Option Claim) :
    (update s id row).slots id = row := by simp [update]

theorem away (s : State) (row : Option Claim) (ne : k ≠ id) :
    (update s id row).slots k = s.slots k := by simp [update,ne]

theorem increment {n : Nat} (bound : n < 2^32) (ok : next n ≠ 0) : next n = n+1 := by
  unfold next at *
  omega

theorem exhausted {n : Nat} (bound : n < 2^32) : next n = 0 ↔ n = 2^32-1 := by
  unfold next; omega

theorem fresh (ok : Valid s) (good : next s.cursor ≠ 0) :
    s.slots (next s.cursor) = none := by
  cases eq : s.slots (next s.cursor) with
  | none => rfl
  | some row =>
    have le := (ok.2 _ _ eq).2.1
    rw [increment ok.1 good] at le
    omega

theorem step (ok : Valid s) (h : Step s e u) : Valid u := by
  cases h with
  | skip => exact ok
  | allocate a good _ cleared =>
    have inc := increment ok.1 good
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    intro k row hit
    by_cases same : k = next s.cursor
    · subst k
      change (update s _ _).slots _ = _ at hit
      rw [here] at hit
      cases Option.some.inj hit
      exact ⟨by omega,Nat.le_refl _,by simp [cleared,Unique]⟩
    have prev := ok.2 k row ((away _ _ same).symm.trans hit)
    exact ⟨prev.1,Nat.le_trans prev.2.1 (show s.cursor ≤ next s.cursor by omega),prev.2.2⟩
  | amend id a vs hit preserve =>
    refine ⟨ok.1,?_⟩
    intro k row eq
    by_cases same : k = id
    · subst k; rw [here] at eq
      cases Option.some.inj eq
      obtain ⟨lo,hi,nd⟩ := ok.2 _ _ hit
      exact ⟨lo,hi,preserve nd⟩
    exact ok.2 _ _ ((away _ _ same).symm.trans eq)
  | consume id _ _ =>
    refine ⟨ok.1,?_⟩
    intro k row eq
    by_cases same : k = id
    · subst k; rw [here] at eq; contradiction
    exact ok.2 _ _ ((away _ _ same).symm.trans eq)

theorem valid (ok : Valid s) (tr : Trace s es v) : Valid v := by
  induction tr with
  | nil => exact ok
  | cons h _ ih => exact ih (step ok h)

theorem later (ok : Valid s) (h : Step s e u) :
    s.cursor ≤ u.cursor ∧ u.cursor ≤ s.cursor+1 := by
  cases h with
  | allocate a good _ _ => simp [issue,increment ok.1 good]
  | _ => simp [update]

theorem monotone (ok : Valid s) (tr : Trace s es v) : s.cursor ≤ v.cursor := by
  induction tr with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans (later ok h).1 (ih (step ok h))

theorem exhausted_step (ok : Valid s) (full : s.cursor = 2^32-1) (k : Nat) :
    ¬ Step s (.allocate k) u := by
  intro h
  cases h with
  | allocate _ good _ _ => exact good ((exhausted ok.1).mpr full)

theorem after_consume (ok : Valid s) (h : Step s (.consume id) u) :
    Retired u id := by
  cases h with
  | consume _ _ hit => exact ⟨(ok.2 _ _ hit).2.1,here ..⟩

theorem permanent (ok : Valid s) (gone : Retired s id) (h : Step s e u) :
    Retired u id := by
  refine ⟨Nat.le_trans gone.1 (later ok h).1,?_⟩
  cases h with
  | skip => exact gone.2
  | allocate a good _ _ =>
    have ne : id ≠ next s.cursor := Nat.ne_of_lt (by rw [increment ok.1 good]; exact Nat.lt_succ_of_le gone.1)
    exact (away s (some a) ne).trans gone.2
  | amend k a vs hit _ =>
    have ne : id ≠ k := by intro eq; subst k; rw [gone.2] at hit; contradiction
    exact (away s _ ne).trans gone.2
  | consume k a hit =>
    have ne : id ≠ k := by intro eq; subst k; rw [gone.2] at hit; contradiction
    exact (away s _ ne).trans gone.2

theorem never_again (ok : Valid s) (gone : Retired s id) (tr : Trace s es v) :
    Retired v id ∧ Edit.consume id ∉ es ∧ Edit.amend id ∉ es ∧ Edit.allocate id ∉ es := by
  induction tr with
  | nil => simp [gone]
  | cons h _ ih =>
    obtain ⟨endGone,noc,noa,nob⟩ := ih (step ok h) (permanent ok gone h)
    refine ⟨endGone,?_,?_,?_⟩
    · intro mem
      rcases List.mem_cons.mp mem with rfl|tail
      · cases h with
        | consume _ _ hit => rw [gone.2] at hit; contradiction
      exact noc tail
    · intro mem
      rcases List.mem_cons.mp mem with rfl|tail
      · cases h with
        | amend _ _ _ hit _ => rw [gone.2] at hit; contradiction
      exact noa tail
    intro mem
    rcases List.mem_cons.mp mem with rfl|tail
    · cases h with
      | allocate _ good _ _ =>
        have le := gone.1
        rw [increment ok.1 good] at le
        omega
    exact nob tail

def consumed : Edit → Option Nat
  | .consume k => some k
  | _ => none

theorem at_most_once (ok : Valid s) (tr : Trace s es v) :
    (es.filterMap consumed).Nodup := by
  induction tr with
  | nil => simp
  | @cons s e u es v h tl ih =>
    have nd := ih (step ok h)
    cases e with
    | consume k =>
      have absent := (never_again (step ok h) (after_consume ok h) tl).2.1
      refine List.nodup_cons.mpr ⟨?_,nd⟩
      intro mem
      obtain ⟨a,hit,eq⟩ := List.mem_filterMap.mp mem
      cases a <;> simp [consumed] at eq
      subst k; exact absent hit
    | _ => exact nd
end XRPL.BridgeIDs
