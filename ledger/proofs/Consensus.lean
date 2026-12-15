import Std

/-!
A model for the pinned XRPL validation and proposal rules. See Consensus.md.
All time values are nonnegative ticks. Each validator has its own clock.
-/
namespace XRPL.Consensus

/-! ## Local validation sequence gate -/

structure Request where
  tick : Nat
  seq : Nat
  id : Nat
  deriving DecidableEq

structure Gate where
  largest : Nat
  lastSuccess : Nat
  -- The clock and issued requests are ghost state.
  clock : Nat
  issued : List Request

def initial : Gate := ⟨0, 0, 0, []⟩

def baseline (expiry : Nat) (s : Gate) (r : Request) : Nat :=
  if r.tick > s.lastSuccess + expiry then 0 else s.largest

def step (expiry : Nat) (s : Gate) (r : Request) : Gate :=
  if r.seq ≤ baseline expiry s r then
    {s with largest := baseline expiry s r, clock := r.tick}
  else
    ⟨r.seq, r.tick, r.tick, r :: s.issued⟩

inductive Reachable (expiry : Nat) : Gate → Prop where
  | start : Reachable expiry initial
  | next {s : Gate} (r : Request) (prev : Reachable expiry s)
      (mono : s.clock ≤ r.tick) : Reachable expiry (step expiry s r)

/-- Every prior unexpired success remains bounded by the stored sequence.
The last-success clock remains set even when the stored sequence resets. -/
theorem gate_bound {e : Nat} {s : Gate} (h : Reachable e s) :
    ∀ u ∈ s.issued, u.tick ≤ s.lastSuccess ∧ s.lastSuccess ≤ s.clock ∧
      (s.clock ≤ u.tick + e → u.seq ≤ s.largest) := by
  induction h with
  | start => simp [initial]
  | @next s r _ mono ih =>
    have prev : ∀ u ∈ s.issued, r.tick ≤ u.tick + e → u.seq ≤ baseline e s r := by
      intro u hu htime
      obtain ⟨_, _, prior⟩ := ih u hu
      unfold baseline
      split <;> omega
    unfold step
    split
    · intro u hu
      have vals := ih u hu
      exact ⟨vals.1, Nat.le_trans vals.2.1 mono, prev u hu⟩
    · intro u hu
      change u ∈ r :: s.issued at hu
      rcases List.mem_cons.mp hu with eq | hu
      · subst u
        exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩
      · obtain ⟨_, _, _⟩ := ih u hu
        have old := prev u hu
        change u.tick ≤ r.tick ∧ r.tick ≤ r.tick ∧ (r.tick ≤ u.tick + e → u.seq ≤ r.seq)
        omega

/-- An arbitrary serialized run of one gate cannot authorize distinct IDs
at the same sequence within a time window whose width is at most expiry. -/
theorem gate_unique {e : Nat} {s : Gate} (h : Reachable e s) :
    ∀ a ∈ s.issued, ∀ b ∈ s.issued,
      a.seq = b.seq → a.tick ≤ b.tick + e → b.tick ≤ a.tick + e → a.id = b.id := by
  induction h with
  | start => simp [initial]
  | @next s r prior mono ih =>
    unfold step
    split
    · exact ih
    · have strict : ∀ u ∈ s.issued, r.tick ≤ u.tick + e → u.seq < r.seq := by
        intro u hu htime
        obtain ⟨_, _, old⟩ := gate_bound prior u hu
        unfold baseline at *
        split at * <;> omega
      intro a ha b hb hseq ha' hb'
      change a ∈ r :: s.issued at ha
      change b ∈ r :: s.issued at hb
      rcases List.mem_cons.mp ha with rfl | haMem <;>
        rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · have := strict b hb ha'
        omega
      · have := strict a haMem hb'
        omega
      · exact ih a haMem b hb hseq ha' hb'

/-- The time bound matters. The gate alone can authorize the same positive
sequence again after expiry. This is a model run, not a network claim. -/
theorem expiry_boundary (e n : Nat) (hp : 0 < n) :
    let s := step e initial ⟨0,n,1⟩
    (step e s ⟨e,n,2⟩).issued = [⟨0,n,1⟩] ∧
    (step e s ⟨e+1,n,2⟩).issued = [⟨e+1,n,2⟩, ⟨0,n,1⟩] := by
  simp [initial, step, baseline, Nat.not_le_of_lt hp]

/-! ## Heterogeneous effective trust lists -/

variable {V : Type}

structure Roster (V : Type) where
  keys : List V
  distinct : keys.Nodup

def both (a b : V → Bool) (v : V) : Bool := a v && b v

def honestCommon (l r a b f : V → Bool) (v : V) : Bool :=
  l v && r v && a v && b v && !f v

/-- Pointwise inclusion-exclusion. A doubly counted signer is either
a shared fault or one of the honest common signers. -/
theorem pointwise (l r a b f : Bool) :
    (if l && r then 1 else 0) + (if l && a then 1 else 0) + (if r && b then 1 else 0)
      ≤ (if l then 1 else 0) + (if r then 1 else 0) +
        (if l && r && f then 1 else 0) + (if l && r && a && b && !f then 1 else 0) := by
  cases l <;> cases r <;> cases a <;> cases b <;> cases f <;> decide

/-- Quantitative overlap bound over any finite list of identities. -/
theorem signer_bound (u : List V) (l r a b f : V → Bool) :
    u.countP (both l r) + u.countP (both l a) + u.countP (both r b) ≤
      u.countP l + u.countP r + u.countP (both (both l r) f) +
      u.countP (honestCommon l r a b f) := by
  induction u with
  | nil => simp
  | cons v u ih =>
    simp only [List.countP_cons, both, honestCommon] at *
    have := pointwise (l v) (r v) (a v) (b v) (f v)
    omega

def Overlap (u : Roster V) (l r f : V → Bool) (q₁ q₂ : Nat) : Prop :=
  u.keys.countP l + u.keys.countP r + u.keys.countP (both (both l r) f) <
    u.keys.countP (both l r) + q₁ + q₂

def Meets (u : Roster V) (l a : V → Bool) (q : Nat) : Prop :=
  q ≤ u.keys.countP (both l a)

/-- Any qualifying pair of validation sets has a common nonfaulty signer. -/
theorem shared_signer {u : Roster V} {l r a b f : V → Bool} {q₁ q₂ : Nat}
    (hov : Overlap u l r f q₁ q₂) (ha : Meets u l a q₁) (hb : Meets u r b q₂) :
    ∃ v ∈ u.keys, l v = true ∧ r v = true ∧ a v = true ∧ b v = true ∧ f v = false := by
  have bound := signer_bound u.keys l r a b f
  unfold Overlap at hov
  unfold Meets at ha hb
  have pos : 0 < u.keys.countP (honestCommon l r a b f) := by omega
  obtain ⟨v, hv, common⟩ := List.countP_pos_iff.mp pos
  exact ⟨v, hv, by simpa [honestCommon, and_assoc] using common⟩

/-- A reported full validation by a nonfaulty trusted key must be backed by
a successful gate event in that key's local window. -/
def Authentic (u : Roster V) (trusted votes faulty : V → Bool)
    (hist : V → Gate) (start : V → Nat) (expiry seq id : Nat) : Prop :=
  ∀ v ∈ u.keys, trusted v = true → votes v = true → faulty v = false →
    ∃ p ∈ (hist v).issued, p.seq = seq ∧ p.id = id ∧
      start v ≤ p.tick ∧ p.tick ≤ start v + expiry

/-- Same-sequence validation agreement. Both observers can use different
trust lists, signatures, and numeric thresholds. Their honest signatures
must come from a common per-key history, within a common per-key window. -/
theorem validation_agreement {u : Roster V} {l r a b f : V → Bool}
    {q₁ q₂ e seq id₁ id₂ : Nat} {hist : V → Gate} {start : V → Nat}
    (ov : Overlap u l r f q₁ q₂) (ha : Meets u l a q₁) (hb : Meets u r b q₂)
    (run : ∀ v ∈ u.keys, f v = false → Reachable e (hist v))
    (authA : Authentic u l a f hist start e seq id₁)
    (authB : Authentic u r b f hist start e seq id₂) : id₁ = id₂ := by
  obtain ⟨v, hv, hl, hr, ha', hb', hf⟩ := shared_signer ov ha hb
  obtain ⟨p, hp, _, aid, _, _⟩ := authA v hv hl ha' hf
  obtain ⟨q, hq, _, bid, _, _⟩ := authB v hv hr hb' hf
  rw [← aid, ← bid]
  exact gate_unique (run v hv hf) p hp q hq (by omega) (by omega) (by omega)

/-! ## Default validation quorum

In units of 2⁻²⁴, the two binary32 coefficients are integers. For small
validator counts the integer conversion is exact. Model multiplication
by reducing the exact positive product to 24 significant bits, rounding
to nearest with ties to even. No subnormals arise at these magnitudes.
-/

/-- Release 3.5.0 compares a cutoff time to the previous success time.
Use signed integers for this subtraction even at the start of the clock. -/
theorem cutoff_iff (now last e : Nat) :
    (last : Int) < (now : Int) - (e : Int) ↔ now > last + e := by omega

def spacing (p : Nat) : Nat := 2 ^ (p.log2 - 23)

def roundedUnits (p : Nat) : Nat :=
  let d := spacing p
  let k := p / d
  let r := p % d
  if 2*r > d ∨ (2*r = d ∧ k % 2 = 1) then d * (k+1) else d*k

def ceilUnits (u : Nat) : Nat := (u + 16777215) / 16777216

def binaryQuorum (orig eff : Nat) : Nat :=
  max (ceilUnits (roundedUnits (eff * 13421773))) (ceilUnits (roundedUnits (orig * 10066330)))

def rationalQuorum (orig eff : Nat) : Nat := max ((eff*4+4)/5) ((orig*3+4)/5)

theorem rounding_bound (p : Nat) (hp : p < 2^40) :
    p ≤ roundedUnits p + 32768 ∧ roundedUnits p ≤ p + 32768 := by
  have hlog : p.log2 < 40 := by
    by_cases hz : p = 0
    · subst p
      have hz := Nat.log2_le_self 0; omega
    exact (Nat.log2_lt hz).mpr hp
  have hd : spacing p ≤ 2^16 :=
    Nat.pow_le_pow_right (by decide) (show p.log2 - 23 ≤ 16 by omega)
  have hm := Nat.mod_lt p (show 0 < spacing p from Nat.pow_pos (by decide))
  have decomp := Nat.mod_add_div p (spacing p)
  unfold roundedUnits
  dsimp
  split
  · rw [Nat.mul_succ]
    omega
  · omega

/-- The validation threshold in the bounded binary32 model never falls
below the rational expression, and may exceed it by at most one. -/
theorem quorum_bounds {orig eff : Nat} (he : eff ≤ orig) (hn : orig ≤ 65535) :
    rationalQuorum orig eff ≤ binaryQuorum orig eff ∧
    binaryQuorum orig eff ≤ rationalQuorum orig eff + 1 := by
  have left := rounding_bound (eff * 13421773) (by omega)
  have right := rounding_bound (orig * 10066330) (by omega)
  unfold binaryQuorum rationalQuorum ceilUnits
  omega

theorem quorum_example : binaryQuorum 25 18 = 16 ∧ rationalQuorum 25 18 = 15 := by
  have l : (18*13421773 : Nat).log2 = 27 := by
    have lt := (Nat.log2_lt (n := 18*13421773) (k := 28) (by decide)).mpr (by decide)
    have ge : ¬(18*13421773 : Nat).log2 < 27 := by rw [Nat.log2_lt (by decide)]; decide
    omega
  have r : (25*10066330 : Nat).log2 = 27 := by
    have lt := (Nat.log2_lt (n := 25*10066330) (k := 28) (by decide)).mpr (by decide)
    have ge : ¬(25*10066330 : Nat).log2 < 27 := by rw [Nat.log2_lt (by decide)]; decide
    omega
  unfold binaryQuorum roundedUnits spacing
  simp only [l, r]
  decide

theorem rational_threshold (orig eff votes : Nat) :
    rationalQuorum orig eff ≤ votes ↔ 4*eff ≤ 5*votes ∧ 3*orig ≤ 5*votes := by
  unfold rationalQuorum
  omega

theorem quorum_floors {orig eff votes : Nat} (he : eff ≤ orig) (hn : orig ≤ 65535)
    (h : binaryQuorum orig eff ≤ votes) :
    4*eff ≤ 5*votes ∧ 3*orig ≤ 5*votes :=
  (rational_threshold _ _ _).mp (Nat.le_trans (quorum_bounds he hn).1 h)

/-- Combining the rounded default quorum with heterogeneous list overlap
and the gate invariant. The overlap premise only needs rational quorums. -/
theorem default_agreement {u : Roster V} {l r a b f : V → Bool}
    {n₁ n₂ e seq id₁ id₂ : Nat} {hist : V → Gate} {start : V → Nat}
    (hl : u.keys.countP l ≤ n₁) (hr : u.keys.countP r ≤ n₂)
    (hn₁ : n₁ ≤ 65535) (hn₂ : n₂ ≤ 65535)
    (ov : Overlap u l r f (rationalQuorum n₁ (u.keys.countP l))
      (rationalQuorum n₂ (u.keys.countP r)))
    (ha : Meets u l a (binaryQuorum n₁ (u.keys.countP l)))
    (hb : Meets u r b (binaryQuorum n₂ (u.keys.countP r)))
    (run : ∀ v ∈ u.keys, f v = false → Reachable e (hist v))
    (authA : Authentic u l a f hist start e seq id₁)
    (authB : Authentic u r b f hist start e seq id₂) : id₁ = id₂ :=
  validation_agreement ov (Nat.le_trans (quorum_bounds hl hn₁).1 ha)
    (Nat.le_trans (quorum_bounds hr hn₂).1 hb) run authA authB

/-- A sufficient overlap inequality in terms of effective set sizes alone.
The strict inequality scales by five to avoid fractional cardinalities. -/
theorem sufficient_overlap {u : Roster V} {l r f : V → Bool} {n₁ n₂ : Nat}
    (h : u.keys.countP l + u.keys.countP r + 5*u.keys.countP (both (both l r) f) <
        5*u.keys.countP (both l r)) :
    Overlap u l r f (rationalQuorum n₁ (u.keys.countP l))
      (rationalQuorum n₂ (u.keys.countP r)) := by
  unfold Overlap rationalQuorum
  omega

/-- If publisher availability disables quorum, either the missing lists
reach the threshold or too few lists remain to reach it. -/
theorem publisher_disabled {publishers required missing : Nat} (h : required ≤ publishers) :
    missing ≥ min required (publishers - required + 1) ↔
      missing ≥ required ∨ publishers - missing < required := by omega

/-! ## When the rounding distinction can matter -/

theorem mul_four_fifths_integer (k : Nat) (hk : 5*k ≤ 65535) :
    roundedUnits (5*k*13421773) = k*67108864 := by
  by_cases hz : k = 0
  · subst k
    simp [roundedUnits]
  let p := 5*k*13421773
  have hp : p ≠ 0 := by unfold p; omega
  have hhigh : p.log2 < 40 := (Nat.log2_lt hp).mpr (by unfold p; omega)
  have hlow : ¬p.log2 < 23 := by rw [Nat.log2_lt hp]; unfold p; omega
  have hnext := (Nat.log2_lt (k := p.log2+1) hp).mp (Nat.lt_succ_self _)
  rw [show p.log2+1 = p.log2-23+24 by omega, Nat.pow_add] at hnext
  have hsmall : 2*k < spacing p := by
    change p < spacing p * 16777216 at hnext
    have peq : p = 5*k*13421773 := rfl
    omega
  have hdvd : spacing p ∣ k*67108864 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show p.log2-23 ≤ 26 by omega))
      (Nat.dvd_mul_left (2^26) k)
  have hmod : p % spacing p = k := by
    have eq : p = k * 67108864 + k := by unfold p; omega
    calc
      p % spacing p = (k * 67108864 + k) % spacing p := congrArg (· % spacing p) eq
      _ = k := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add,
        Nat.mod_eq_of_lt (show k < spacing p by omega), Nat.mod_eq_of_lt (by omega)]
  have decomp := Nat.mod_add_div p (spacing p)
  change roundedUnits p = _
  unfold roundedUnits
  dsimp
  split
  · omega
  · have eq : p = k*67108864+k := by unfold p; omega
    omega

theorem four_fifths_exact {n : Nat} (hn : n ≤ 65535) :
    ceilUnits (roundedUnits (n*13421773)) = (n*4+4)/5 := by
  by_cases h : n % 5 = 0
  · have eq : n = 5*(n/5) := by omega
    have hround : roundedUnits (n*13421773) = (n/5)*67108864 := by
      calc
        _ = roundedUnits (5*(n/5)*13421773) := by rw [← eq]
        _ = _ := mul_four_fifths_integer _ (by omega)
    rw [hround]
    unfold ceilUnits
    omega
  · have bound := rounding_bound (n*13421773) (by omega)
    have strict : 4*n + 1 ≤ 5*((n*4+4)/5) := by
      have : n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
      rcases this with h1|h2|h3|h4 <;> omega
    unfold ceilUnits
    omega

/-- If the maximum differs, the original list must have a multiple of
five entries and at most three quarters of that list can remain effective. -/
theorem rounding_requires {orig eff : Nat} (he : eff ≤ orig) (hn : orig ≤ 65535)
    (hdiff : binaryQuorum orig eff ≠ rationalQuorum orig eff) :
    orig % 5 = 0 ∧ 4*eff ≤ 3*orig ∧ binaryQuorum orig eff = rationalQuorum orig eff + 1 := by
  have bounds := quorum_bounds he hn
  have bound := rounding_bound (orig*10066330) (by omega)
  have one : binaryQuorum orig eff = rationalQuorum orig eff + 1 := by omega
  suffices h : orig % 5 = 0 ∧ 4*eff ≤ 3*orig from ⟨h.1, h.2, one⟩
  unfold binaryQuorum rationalQuorum at hdiff
  rw [four_fifths_exact (Nat.le_trans he hn)] at hdiff
  unfold ceilUnits at hdiff
  have cases : orig%5 = 0 ∨ 3*orig + 1 ≤ 5*((orig*3+4)/5) := by
    have : orig%5 = 0 ∨ orig%5 = 1 ∨ orig%5 = 2 ∨ orig%5 = 3 ∨ orig%5 = 4 := by omega
    rcases this with h0|h1|h2|h3|h4 <;> omega
  omega

/-! ## Transaction proposal decision under default ConsensusParms

The proposal decision is distinct from validation. Time inputs below are
nonnegative milliseconds, with arithmetic assumed to fit source types.
-/

def checkReached (agree total : Nat) (self pastMax stalled : Bool) : Bool :=
  if total = 0 then pastMax
  else if stalled then true
  else
    let adj := if self then 1 else 0
    decide (80 ≤ ((agree + adj)*100) / (total + adj))

def reachedSpec (agree total : Nat) (self pastMax stalled : Bool) : Prop :=
  (total = 0 ∧ pastMax = true) ∨
  (0 < total ∧ (stalled = true ∨ 4 * (total + self.toNat) ≤ 5 * (agree + self.toNat)))

theorem reached_iff (agree total : Nat) (self pastMax stalled : Bool) :
    checkReached agree total self pastMax stalled = true ↔
    reachedSpec agree total self pastMax stalled := by
  unfold checkReached reachedSpec
  by_cases ht : total = 0
  · simp [ht]
  have hp : 0 < total + (if self then 1 else 0) := by omega
  simp only [ht, if_false, decide_eq_true_eq, false_and, false_or]
  cases stalled
  · simp only [Bool.false_eq_true, if_false, decide_eq_true_eq, false_or]
    rw [Nat.le_div_iff_mul_le hp]
    cases self <;> simp [Bool.toNat] <;> omega
  · simp
    omega

inductive Decision where
  | no | yes | movedOn | expired
  deriving DecidableEq

structure Round where
  previous : Nat
  total : Nat
  agree : Nat
  finished : Nat
  previousMs : Nat
  elapsedMs : Nat
  stalled : Bool
  proposing : Bool

def ready (r : Round) : Prop :=
  1950 < r.elapsedMs ∧
  (r.previous*3/4 ≤ r.total ∨ r.previousMs + 1950 ≤ r.elapsedMs)

def currentReached (r : Round) : Bool :=
  checkReached r.agree r.total r.proposing (decide (r.elapsedMs > 15000)) r.stalled

def finishedReached (r : Round) : Bool :=
  checkReached r.finished r.total false (decide (r.elapsedMs > 15000)) false

def checkConsensus (r : Round) : Decision :=
  if r.elapsedMs ≤ 1950 then .no
  else if r.total < r.previous*3/4 ∧ r.elapsedMs < r.previousMs + 1950 then .no
  else if currentReached r then .yes
  else if finishedReached r then .movedOn
  else if r.elapsedMs > min (max (r.previousMs * 10) 15000) 120000 then .expired
  else .no

theorem yes_iff (r : Round) :
    checkConsensus r = .yes ↔ ready r ∧
      reachedSpec r.agree r.total r.proposing (decide (r.elapsedMs > 15000)) r.stalled := by
  rw [← reached_iff]
  change checkConsensus r = .yes ↔ ready r ∧ currentReached r = true
  unfold checkConsensus ready
  split
  · simp only [reduceCtorEq, false_iff, not_and]
    omega
  · split
    · simp only [reduceCtorEq, false_iff, not_and]
      omega
    · have hr : 1950 < r.elapsedMs ∧
          (r.previous*3/4 ≤ r.total ∨ r.previousMs + 1950 ≤ r.elapsedMs) := by omega
      simp [hr]
      split <;> simp_all
      all_goals split <;> simp_all
      all_goals split <;> simp_all

theorem moved_on_iff (r : Round) :
    checkConsensus r = .movedOn ↔
      ready r ∧ currentReached r = false ∧ 0 < r.total ∧ 4*r.total ≤ 5*r.finished := by
  have haux :
      checkConsensus r = .movedOn ↔
        ready r ∧ currentReached r = false ∧ finishedReached r = true := by
    unfold checkConsensus ready
    split
    · simp only [reduceCtorEq, false_iff, not_and]
      omega
    · split
      · simp only [reduceCtorEq, false_iff, not_and]
        omega
      · have hr : 1950 < r.elapsedMs ∧
            (r.previous*3/4 ≤ r.total ∨ r.previousMs + 1950 ≤ r.elapsedMs) := by omega
        simp [hr]
        split <;> simp_all
        all_goals split <;> simp_all
        all_goals split <;> simp_all
  rw [haux]
  by_cases hz : r.total = 0
  · simp [finishedReached, currentReached, checkReached, hz]
  · unfold finishedReached
    rw [reached_iff]
    simp [reachedSpec, hz, Bool.toNat]

theorem expired_iff (r : Round) :
    checkConsensus r = .expired ↔ ready r ∧ currentReached r = false ∧
      finishedReached r = false ∧ 15000 < r.elapsedMs ∧
      (120000 < r.elapsedMs ∨ 10*r.previousMs < r.elapsedMs) := by
  unfold checkConsensus ready
  split
  · simp only [reduceCtorEq, false_iff, not_and]
    omega
  · split
    · simp only [reduceCtorEq, false_iff, not_and]
      omega
    · have hr : 1950 < r.elapsedMs ∧
          (r.previous*3/4 ≤ r.total ∨ r.previousMs + 1950 ≤ r.elapsedMs) := by omega
      cases h1 : currentReached r <;> cases h2 : finishedReached r <;> simp [hr]
      omega

#print axioms gate_bound
#print axioms gate_unique
#print axioms expiry_boundary
#print axioms pointwise
#print axioms signer_bound
#print axioms shared_signer
#print axioms validation_agreement
#print axioms cutoff_iff
#print axioms rounding_bound
#print axioms quorum_bounds
#print axioms quorum_example
#print axioms rational_threshold
#print axioms quorum_floors
#print axioms default_agreement
#print axioms sufficient_overlap
#print axioms publisher_disabled
#print axioms mul_four_fifths_integer
#print axioms four_fifths_exact
#print axioms rounding_requires
#print axioms reached_iff
#print axioms yes_iff
#print axioms moved_on_iff
#print axioms expired_iff

end XRPL.Consensus
