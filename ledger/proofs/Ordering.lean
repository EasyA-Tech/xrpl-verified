import Std

/-! Sorted traversal of a fixed XRPL transaction set, with distinct map keys. -/
namespace XRPL.Ordering

structure Tx (Payload : Type) where
  account : BitVec 160
  ticket : Bool
  value : BitVec 32
  txid : BitVec 256
  data : Payload

variable {α σ : Type}

def accountKey (salt : BitVec 256) (a : BitVec 160) : BitVec 256 :=
  (a ++ (0 : BitVec 96)) ^^^ salt

theorem accountKey_injective (salt : BitVec 256) (a b : BitVec 160) :
    accountKey salt a = accountKey salt b ↔ a = b := by
  unfold accountKey
  rw [BitVec.xor_left_inj]
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_append, BitVec.toNat_append] at eq
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftLeft_eq, show (0 : BitVec 96).toNat = 0 by rfl, Nat.or_zero] at eq
    omega
  · rintro rfl
    rfl

def proxy (x : Tx α) : Nat := (if x.ticket then 2^32 else 0) + x.value.toNat

theorem proxy_bound (x : Tx α) : proxy x < 2^33 := by
  unfold proxy
  have := x.value.isLt
  split <;> omega

def rank (salt : BitVec 256) (x : Tx α) : Nat :=
  ((accountKey salt x.account).toNat * 2^33 + proxy x) * 2^256 + x.txid.toNat

theorem rank_bound (salt : BitVec 256) (x : Tx α) : rank salt x < 2^545 := by
  unfold rank
  have := (accountKey salt x.account).isLt
  have := proxy_bound x
  have := x.txid.isLt
  omega

def before (salt : BitVec 256) (x y : Tx α) : Bool :=
  if (accountKey salt x.account).toNat < (accountKey salt y.account).toNat then true
  else if (accountKey salt x.account).toNat > (accountKey salt y.account).toNat then false
  else if proxy x < proxy y then true
  else if proxy x > proxy y then false
  else decide (x.txid.toNat < y.txid.toNat)

theorem before_iff (salt : BitVec 256) (x y : Tx α) :
    before salt x y = true ↔ rank salt x < rank salt y := by
  have px := proxy_bound x
  have py := proxy_bound y
  have tx := x.txid.isLt
  have ty := y.txid.isLt
  unfold before rank
  repeat' split
  all_goals simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

theorem seq_first (salt : BitVec 256) (x y : Tx α) (h : x.account = y.account)
    (hx : x.ticket = false) (hy : y.ticket = true) : before salt x y = true := by
  have lt : proxy x < proxy y := by
    have := x.value.isLt
    simp [proxy, hx, hy]
    omega
  simp [before, h, lt]

theorem same_proxy (salt : BitVec 256) (x y : Tx α)
    (h : x.account = y.account) (hp : proxy x = proxy y) :
    before salt x y = true ↔ x.txid.toNat < y.txid.toNat := by
  simp [before, h, hp]

def leKey (salt : BitVec 256) (x y : Tx α) := !before salt y x

theorem leKey_iff (salt : BitVec 256) (x y : Tx α) :
    leKey salt x y = true ↔ rank salt x ≤ rank salt y := by
  unfold leKey
  rw [Bool.not_eq_true', ← Bool.not_eq_true, before_iff]
  omega

def canon (salt : BitVec 256) (xs : List (Tx α)) : List (Tx α) :=
  xs.mergeSort (leKey salt)

theorem canon_perm (salt : BitVec 256) (xs : List (Tx α)) :
    (canon salt xs).Perm xs := List.mergeSort_perm _ _

theorem canon_sorted (salt : BitVec 256) (xs : List (Tx α)) :
    (canon salt xs).Pairwise (fun x y => rank salt x ≤ rank salt y) := by
  have trans (a b c : Tx α) (hab : leKey salt a b = true) (hbc : leKey salt b c = true) :
      leKey salt a c = true := by
    simp only [leKey_iff] at *
    omega
  have total (a b : Tx α) : (leKey salt a b || leKey salt b a) = true := by
    simp only [Bool.or_eq_true, leKey_iff]
    omega
  exact List.Pairwise.imp (fun {_ _} => (leKey_iff _ _ _).mp)
    (List.sorted_mergeSort trans total xs)

def Unique (salt : BitVec 256) (xs : List (Tx α)) := (xs.map (rank salt)).Nodup

theorem unique_inj {salt : BitVec 256} {xs : List (Tx α)} (h : Unique salt xs)
    {x y : Tx α} (hx : x ∈ xs) (hy : y ∈ xs) (eq : rank salt x = rank salt y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [Unique, List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hyt, eq.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hxt, eq⟩))
    · exact ih h.2 hxt hyt

theorem canon_strict {salt : BitVec 256} {xs : List (Tx α)} (h : Unique salt xs) :
    (canon salt xs).Pairwise (fun x y => before salt x y = true) := by
  have hn := ((canon_perm salt xs).map (rank salt)).nodup_iff.mpr h
  have ne : (canon salt xs).Pairwise (fun x y => rank salt x ≠ rank salt y) :=
    List.pairwise_map.mp hn
  exact (canon_sorted salt xs).imp₂ (fun x y le hne =>
    (before_iff salt x y).mpr (Nat.lt_of_le_of_ne le hne)) ne

theorem canon_invariant {salt : BitVec 256} {xs ys : List (Tx α)}
    (unique : Unique salt xs) (same : xs.Perm ys) : canon salt xs = canon salt ys := by
  have hx := canon_perm salt xs
  have hy := (canon_perm salt ys).trans same.symm
  exact List.Perm.eq_of_sorted (fun x y ax ay le ge =>
    unique_inj unique (hx.mem_iff.mp ax) (hy.mem_iff.mp ay) (Nat.le_antisymm le ge))
    (canon_sorted _ _) (canon_sorted _ _) (hx.trans hy.symm)

/-- A caller can supply arbitrary deterministic transitions. Commutativity
    between two transactions is unnecessary. -/
theorem replay_invariant {salt : BitVec 256} {xs ys : List (Tx α)}
    (unique : Unique salt xs) (same : xs.Perm ys) (step : σ → Tx α → σ) (s : σ) :
    (canon salt xs).foldl step s = (canon salt ys).foldl step s := by
  rw [canon_invariant unique same]

inductive Outcome where
  | success | drop | retry

structure Result (α σ : Type) where
  state : σ
  waiting : List (Tx α)
  changes : Nat

abbrev Step (α σ : Type) := Bool → σ → Tx α → σ × Outcome

/-- A deterministic state includes any failure log of interest. The caller
    represents failures and caught exceptions with the drop outcome. -/
def pass (step : Step α σ) (skip : Tx α → Bool) (retry : Bool)
    (s : σ) : List (Tx α) → Result α σ
  | [] => ⟨s, [], 0⟩
  | x :: xs =>
    if skip x then pass step skip retry s xs
    else
      let choice := step retry s x
      let r := pass step skip retry choice.1 xs
      match choice.2 with
      | .success => { r with changes := r.changes + 1 }
      | .drop => r
      | .retry => { r with waiting := x :: r.waiting }

theorem pass_bound (step : Step α σ) (skip : Tx α → Bool) (retry : Bool)
    (s : σ) (xs : List (Tx α)) :
    let r := pass step skip retry s xs
    r.waiting.Sublist xs ∧ r.changes + r.waiting.length ≤ xs.length := by
  induction xs generalizing s with
  | nil => simp [pass]
  | cons x xs ih =>
    simp only [pass, List.length_cons]
    split
    · exact ⟨(ih s).1.cons x, Nat.le.step (ih s).2⟩
    · have tail := ih (step retry s x).1
      dsimp only at tail ⊢
      cases (step retry s x).2 with
      | success => exact ⟨tail.1.cons x, by dsimp; omega⟩
      | drop => exact ⟨tail.1.cons x, Nat.le.step tail.2⟩
      | retry => exact ⟨tail.1.cons₂ x, by simp; omega⟩

/-- Zero-based pass index. A no-change final pass stops early. -/
def passes (step : Step α σ) (existsTx : Tx α → Bool) (i : Nat) (retry : Bool)
    (s : σ) (xs : List (Tx α)) : Nat → Result α σ
  | 0 => ⟨s, xs, 0⟩
  | fuel + 1 =>
    let r := pass step (fun x => i == 0 && existsTx x) retry s xs
    if r.changes = 0 ∧ retry = false then r else
    let more := passes step existsTx (i+1) (retry && r.changes != 0 && i < 1)
      r.state r.waiting fuel
    { more with changes := r.changes + more.changes }

theorem passes_bound (step : Step α σ) (existsTx : Tx α → Bool) (i : Nat)
    (retry : Bool) (s : σ) (xs : List (Tx α)) (fuel : Nat) :
    let r := passes step existsTx i retry s xs fuel
    r.waiting.Sublist xs ∧ r.changes + r.waiting.length ≤ xs.length := by
  induction fuel generalizing i retry s xs with
  | zero => simp [passes]
  | succ fuel ih =>
    rw [passes]
    have hp := pass_bound step (fun x => i == 0 && existsTx x) retry s xs
    generalize pass step _ retry s xs = r at hp ⊢
    dsimp only at hp ⊢
    split
    · exact hp
    · have h := ih (i+1) (retry && r.changes != 0 && i < 1) r.state r.waiting
      dsimp only at h ⊢
      exact ⟨h.1.trans hp.1, by omega⟩

def run (salt : BitVec 256) (step : Step α σ) (existsTx : Tx α → Bool)
    (s : σ) (xs : List (Tx α)) : Result α σ :=
  passes step existsTx 0 true s (canon salt xs) 3

theorem run_invariant {salt : BitVec 256} {xs ys : List (Tx α)}
    (unique : Unique salt xs) (same : xs.Perm ys)
    (step : Step α σ) (existsTx : Tx α → Bool) (s : σ) :
    run salt step existsTx s xs = run salt step existsTx s ys := by
  unfold run
  rw [canon_invariant unique same]

theorem run_bound {salt : BitVec 256} {xs : List (Tx α)}
    (unique : Unique salt xs) (step : Step α σ) (existsTx : Tx α → Bool) (s : σ) :
    let r := run salt step existsTx s xs
    r.waiting.Pairwise (fun x y => before salt x y = true) ∧
      r.changes + r.waiting.length ≤ xs.length := by
  have h := passes_bound step existsTx 0 true s (canon salt xs) 3
  exact ⟨List.Pairwise.sublist h.1 (canon_strict unique),
    Nat.le_trans h.2 (Nat.le_of_eq (canon_perm salt xs).length_eq)⟩

theorem rank_eq_iff (salt : BitVec 256) (x y : Tx α) :
    rank salt x = rank salt y ↔
    x.account = y.account ∧ x.ticket = y.ticket ∧ x.value = y.value ∧ x.txid = y.txid := by
  have px := proxy_bound x
  have py := proxy_bound y
  have tx := x.txid.isLt
  have ty := y.txid.isLt
  constructor
  · intro eq
    unfold rank at eq
    have he : proxy x = proxy y := by omega
    have ha : accountKey salt x.account = accountKey salt y.account := by
      apply BitVec.eq_of_toNat_eq
      omega
    have ht : x.txid = y.txid := by apply BitVec.eq_of_toNat_eq; omega
    refine ⟨(accountKey_injective salt _ _).mp ha, ?_, ?_, ht⟩
    · cases hx : x.ticket <;> cases hy : y.ticket <;>
        simp [proxy, hx, hy] at he ⊢ <;> omega
    · apply BitVec.eq_of_toNat_eq
      cases hx : x.ticket <;> cases hy : y.ticket <;>
        simp [proxy, hx, hy] at he ⊢ <;> omega
  · rintro ⟨ha, ht, hv, hid⟩
    simp [rank, proxy, ha, ht, hv, hid]

theorem distinct_ids_suffice (salt : BitVec 256) (xs : List (Tx α))
    (h : (xs.map Tx.txid).Nodup) : Unique salt xs := by
  apply List.pairwise_map.mpr
  have nh : xs.Pairwise (fun a b => a.txid ≠ b.txid) := List.pairwise_map.mp h
  exact nh.imp fun {a b} ne he => ne ((rank_eq_iff salt a b).mp he).2.2.2

/-- Exact half-open interval of keys for one effective account, even if
    the salted account is the largest possible unsigned 256-bit value. -/
theorem account_interval (salt : BitVec 256) (a : BitVec 160) (x : Tx α) :
    let k := (accountKey salt a).toNat
    (k * 2^289 ≤ rank salt x ∧ rank salt x < (k + 1) * 2^289) ↔ x.account = a := by
  have hx := proxy_bound x
  have ht := x.txid.isLt
  dsimp only [rank]
  rw [← accountKey_injective salt]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    omega
  · intro h
    rw [h]
    omega

/-- In this sorted list the first attempt must be retried after the later
    transaction changes the model state. -/
example :
    let early : Tx Unit := ⟨3, false, 1, 7, ()⟩
    let late : Tx Unit := ⟨3, false, 2, 5, ()⟩
    let step : Step Unit Nat := fun _ s x =>
      if x.value == 1 && s == 0 then (s, .retry)
      else (s * 10 + x.value.toNat, .success)
    let r := passes step (fun _ => false) 0 true 0 [early, late] 3
    r.state = 21 ∧ r.changes = 2 ∧ r.waiting.length = 0 := by decide

example :
    let seq : Tx Unit := ⟨3, false, 79, 5, ()⟩
    let ticket : Tx Unit := ⟨3, true, 1, 4, ()⟩
    let seq2 : Tx Unit := ⟨3, false, 79, 3, ()⟩
    before 1 seq2 seq = true ∧ before 1 seq ticket = true := by decide

#print axioms rank_eq_iff
#print axioms distinct_ids_suffice
#print axioms account_interval
#print axioms accountKey_injective
#print axioms before_iff
#print axioms seq_first
#print axioms canon_strict
#print axioms canon_invariant
#print axioms replay_invariant
#print axioms run_invariant
#print axioms run_bound

end XRPL.Ordering
