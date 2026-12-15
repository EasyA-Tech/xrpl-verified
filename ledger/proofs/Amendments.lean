import Std

/-! One known amendment. Local voting decisions and the ledger action
    interpreter are separate. Their composition is conditional on inclusion. -/
namespace XRPL.Amendments

def day : Nat := 86400
def defaultDelay : Nat := 14 * day

/-- One trusted validator, one amendment. A fresh no vote differs from
    no validation. Time arithmetic here is in mathematical seconds. -/
structure Ballot where
  yes : Bool
  timeout : Nat

def refresh (now : Nat) (old : Option Ballot) (incoming : Option Bool) : Option Ballot :=
  let next : Option Ballot := match incoming with
    | some vote => some ⟨vote, now + day⟩
    | none => old
  match next with
  | some b => if now > b.timeout then none else some b
  | none => none

theorem refresh_present (now : Nat) (old : Option Ballot) (vote : Bool) :
    refresh now old (some vote) = some ⟨vote, now + day⟩ := by
  simp [refresh]

theorem refresh_missing (now : Nat) (b : Ballot) :
    (refresh now (some b) none).isSome = true ↔ now ≤ b.timeout := by
  simp [refresh]

theorem timeout32_exact (now : Nat) (fit : now + day < 2^32) :
    (BitVec.ofNat 32 now + BitVec.ofNat 32 day).toNat = now + day := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

def threshold (n : Nat) : Nat := max 1 (n * 4 / 5)

def passes (n yes : Nat) : Bool :=
  if yes = 0 then false
  else if n = 1 then decide (threshold n ≤ yes)
  else decide (threshold n < yes)

theorem passes_iff (n yes : Nat) (counted : yes ≤ n) :
    passes n yes = true ↔ 4 * n < 5 * yes := by
  unfold passes threshold
  repeat' split
  all_goals simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> omega

theorem minimum_votes (n yes : Nat) (counted : yes ≤ n) :
    passes n yes = true ↔ n * 4 / 5 + 1 ≤ yes := by
  rw [passes_iff n yes counted]
  omega

/-- A list with one optional record per trusted ID, already refreshed. -/
abbrev Records := List (Option Ballot)
def available (rs : Records) : List Ballot := rs.filterMap id

def majority (rs : Records) : Bool :=
  passes (available rs).length ((available rs).countP Ballot.yes)

theorem majority_iff (rs : Records) :
    majority rs = true ↔ 4 * (available rs).length < 5 * (available rs).countP Ballot.yes :=
  passes_iff _ _ List.countP_le_length

theorem no_votes_fail (rs : Records) (none : available rs = []) : majority rs = false := by
  simp [majority, none, passes]

structure Round where
  records : Records
  up : Bool
  observed : Nat
  recorded : Nat

def Supported (r : Round) : Prop :=
  4 * (available r.records).length < 5 * (available r.records).countP Ballot.yes

inductive Phase where
  | idle
  | holding (since : Nat)
  | enabled
  deriving DecidableEq

inductive Action where
  | skip | gain | lose | enable
  deriving DecidableEq

/-- Local proposal. A failed tally takes precedence over elapsed time. -/
def propose (delay : Nat) (s : Phase) (r : Round) : Action :=
  match s with
  | .enabled => .skip
  | .idle => if majority r.records && r.up then .gain else .skip
  | .holding since =>
    if !majority r.records then .lose
    else if since + delay ≤ r.observed ∧ r.up then .enable
    else .skip

theorem enable_iff (delay : Nat) (s : Phase) (r : Round) :
    propose delay s r = .enable ↔
    ∃ t, s = .holding t ∧ Supported r ∧ r.up = true ∧ t + delay ≤ r.observed := by
  cases s <;> simp [propose, Supported, ← majority_iff]
  all_goals split <;> simp_all
  all_goals exact and_comm

theorem loss_precedes_delay (delay t : Nat) (r : Round) (h : ¬Supported r) :
    propose delay (.holding t) r = .lose := by
  unfold Supported at h
  rw [← majority_iff] at h
  simp [propose, h]

/-- Ledger projection. None indicates rejection. No action is a separate case. -/
def applyFlags (s : Phase) (now : Nat) (gain lose : Bool) : Option Phase :=
  if s = .enabled then none
  else if gain && lose then none
  else if gain then
    match s with
    | .holding _ => none
    | _ => some (.holding now)
  else if lose then
    match s with
    | .holding _ => some .idle
    | _ => none
  else some .enabled

def interpret (s : Phase) (now : Nat) : Action → Option Phase
  | .skip => some s
  | .gain => applyFlags s now true false
  | .lose => applyFlags s now false true
  | .enable => applyFlags s now false false

theorem flag_rules (s : Phase) (now : Nat) :
    applyFlags s now true true = none ∧
    (applyFlags s now false false = some .enabled ↔ s ≠ .enabled) ∧
    (applyFlags s now true false = some (.holding now) ↔ s = .idle) ∧
    (applyFlags s now false true = some .idle ↔ ∃ t, s = .holding t) := by
  cases s <;> simp [applyFlags]

def step (delay : Nat) (s : Phase) (r : Round) : Phase :=
  match s with
  | .enabled => .enabled
  | .idle => if majority r.records && r.up then .holding r.recorded else .idle
  | .holding t =>
    if majority r.records then
      if t + delay ≤ r.observed ∧ r.up then .enabled else .holding t
    else .idle

theorem proposal_interpreted (delay : Nat) (s : Phase) (r : Round) :
    interpret s r.recorded (propose delay s r) = some (step delay s r) := by
  cases s with
  | idle =>
    cases hm : majority r.records <;> cases hu : r.up <;>
      simp [propose, step, hm, hu, interpret, applyFlags]
  | enabled => rfl
  | holding t =>
    by_cases hd : t + delay ≤ r.observed <;>
      cases hm : majority r.records <;> cases hu : r.up <;>
      simp [propose, step, hm, hu, hd, interpret, applyFlags]



def run (delay : Nat) (history : List Round) : Phase :=
  history.foldl (step delay) .idle

theorem run_append (delay : Nat) (past later : List Round) :
    run delay (past ++ later) = later.foldl (step delay) (run delay past) :=
  List.foldl_append

theorem enabled_forever (delay : Nat) (past later : List Round)
    (h : run delay past = .enabled) : run delay (past ++ later) = .enabled := by
  rw [run_append, h]
  induction later with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem reset_on_loss (delay t : Nat) (past later : List Round) (r : Round)
    (h : run delay past = .holding t) (lost : ¬Supported r) :
    run delay (past ++ r :: later) = run delay later := by
  unfold Supported at lost
  rw [← majority_iff] at lost
  rw [run_append, h, List.foldl_cons]
  simp [step, lost, run]

/-- Evidence for the exact suffix which still has a majority. -/
def HoldingProof (delay : Nat) (history : List Round) (t : Nat) : Prop :=
  ∃ past gain middle, history = past ++ gain :: middle ∧
    run delay past = .idle ∧ gain.recorded = t ∧ Supported gain ∧ gain.up = true ∧
    ∀ r ∈ middle, Supported r ∧ ¬ (t + delay ≤ r.observed ∧ r.up = true)

/-- A final active state must have an earlier gain, a contiguous succession
    of supporting observations and a separate qualifying enable round. -/
def EnabledProof (delay : Nat) (history : List Round) : Prop :=
  ∃ before finish later t, history = before ++ finish :: later ∧
    HoldingProof delay before t ∧ Supported finish ∧ finish.up = true ∧
    t + delay ≤ finish.observed

def Tracked (delay : Nat) (history : List Round) : Phase → Prop
  | .idle => True
  | .holding t => HoldingProof delay history t
  | .enabled => EnabledProof delay history

theorem tracked_step (delay : Nat) (history : List Round) (r : Round) (s : Phase)
    (hs : run delay history = s) (track : Tracked delay history s) :
    Tracked delay (history ++ [r]) (step delay s r) := by
  cases s with
  | enabled =>
    obtain ⟨before, finish, later, t, eq, hp⟩ := track
    exact ⟨before, finish, later ++ [r], t, by simp [eq], hp⟩
  | idle =>
    simp only [step]
    split
    · rename_i h
      obtain ⟨hm, hu⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨history, r, [], rfl, hs, rfl, (majority_iff _).mp hm, hu, by simp⟩
    · trivial
  | holding t =>
    simp only [step]
    split
    · rename_i hm
      have support : Supported r := (majority_iff _).mp hm
      split
      · rename_i h
        exact ⟨history, r, [], t, rfl, track, support, h.2, h.1⟩
      · rename_i notReady
        obtain ⟨past, gain, mid, eq, initial, stamp, voted, up, all⟩ := track
        refine ⟨past, gain, mid ++ [r], by simp [eq], initial, stamp, voted, up, ?_⟩
        exact List.forall_mem_append.mpr ⟨all, by simpa using And.intro support notReady⟩
    · trivial

theorem tracked_history (delay : Nat) (history : List Round) :
    Tracked delay history (run delay history) := by
  suffices ∀ past : List Round, Tracked delay past (run delay past) →
      Tracked delay (past ++ history) (run delay (past ++ history)) from
    this [] (by trivial)
  induction history with
  | nil => intro past h; simpa using h
  | cons r rest ih =>
    intro past h
    have next : Tracked delay (past ++ [r]) (run delay (past ++ [r])) := by
      rw [run_append]
      exact tracked_step delay past r _ rfl h
    simpa using ih _ next

theorem activation_necessary (delay : Nat) (history : List Round)
    (h : run delay history = .enabled) : EnabledProof delay history := by
  have tr := tracked_history delay history
  rw [h] at tr
  exact tr

theorem waiting_stays (delay t : Nat) (middle : List Round)
    (h : ∀ r ∈ middle, Supported r ∧ ¬ (t + delay ≤ r.observed ∧ r.up = true)) :
    middle.foldl (step delay) (.holding t) = .holding t := by
  induction middle with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨⟨supported, waiting⟩, rest⟩ := List.forall_mem_cons.mp h
    have yes := (majority_iff r.records).mpr supported
    rw [List.foldl_cons]
    simp only [step, yes, if_true, if_neg waiting]
    exact ih rest

theorem holding_iff (delay t : Nat) (history : List Round) :
    run delay history = .holding t ↔ HoldingProof delay history t := by
  constructor
  · intro h
    have tr := tracked_history delay history
    rw [h] at tr
    exact tr
  · rintro ⟨past, gain, mid, eq, prior, stamp, support, up, all⟩
    have yes := (majority_iff gain.records).mpr support
    rw [eq, run_append, prior, List.foldl_cons]
    simp only [step, yes, up, stamp, Bool.and_self, if_true]
    exact waiting_stays delay t mid all

theorem activation_iff (delay : Nat) (history : List Round) :
    run delay history = .enabled ↔ EnabledProof delay history := by
  refine ⟨activation_necessary delay history, ?_⟩
  rintro ⟨before, finish, later, t, eq, hold, support, up, ready⟩
  rw [eq, ← List.singleton_append, ← List.append_assoc]
  apply enabled_forever
  have yes := (majority_iff finish.records).mpr support
  rw [run_append, (holding_iff _ _ _).mpr hold]
  simp [step, yes, up, ready]

example : passes 35 28 = false ∧ passes 35 29 = true ∧ passes 1 1 = true := by decide

/-- At the previous timer's deadline a failed tally clears the record.
    A new record starts at 21. The next observation at 30 is too early. -/
example :
  let records : Records := [some ⟨true, 100⟩]
  let rounds : List Round :=
    [⟨records, true, 9, 10⟩, ⟨[], true, 20, 20⟩, ⟨records, true, 20, 21⟩,
      ⟨records, true, 30, 31⟩]
  run 10 rounds = .holding 21 ∧
    run 10 (rounds ++ [⟨records, true, 31, 32⟩]) = .enabled := by decide

/-- Per-ID effective vote after applying the 24-hour rule, independently
    of the representation used for cached validation timestamps. -/
structure Input where
  old : Option Ballot
  incoming : Option Bool

def effective (now : Nat) (i : Input) : Option Bool :=
  match i.incoming with
  | some vote => some vote
  | none =>
    match i.old with
    | none => none
    | some b => if now ≤ b.timeout then some b.yes else none

def refreshed (now : Nat) (is : List Input) : Records :=
  is.map (fun i => refresh now i.old i.incoming)

theorem cache_iff (now : Nat) (i : Input) :
    (refresh now i.old i.incoming).map Ballot.yes = effective now i := by
  cases i with
  | mk old incoming =>
    cases incoming with
    | some vote => simp [effective, refresh_present]
    | none =>
      cases old with
      | none => rfl
      | some b =>
        by_cases h : now ≤ b.timeout
        · simp [effective, refresh, h, Nat.not_lt_of_ge h]
        · simp [effective, refresh, h, Nat.lt_of_not_ge h]

theorem counted_cache (now : Nat) (is : List Input) :
    (available (refreshed now is)).map Ballot.yes = is.filterMap (effective now) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have yes := cache_iff now i
    cases he : refresh now i.old i.incoming <;>
      simp [available, refreshed, he, ← yes] at ih ⊢ <;> exact ih

theorem refreshed_majority_iff (now : Nat) (is : List Input) :
    let votes := is.filterMap (effective now)
    majority (refreshed now is) = true ↔ 4 * votes.length < 5 * votes.countP id := by
  rw [majority_iff, ← counted_cache now is]
  simp [Function.comp_def]

/-- A gain at a later round cannot reuse the pre-loss timestamp. -/
theorem regain_timestamp (delay t : Nat) (past : List Round) (loss gain : Round)
    (h : run delay past = .holding t) (lost : ¬Supported loss)
    (regained : Supported gain) (yes : gain.up = true) :
    run delay (past ++ [loss, gain]) = .holding gain.recorded := by
  rw [reset_on_loss delay t past [gain] loss h lost]
  simp [run, step, (majority_iff _).mpr regained, yes]

theorem default_activation_window (history : List Round)
    (h : run defaultDelay history = .enabled) :
    ∃ past gain middle finish later,
      history = past ++ gain :: (middle ++ finish :: later) ∧
      Supported gain ∧ gain.up = true ∧
      (∀ r ∈ middle, Supported r) ∧ Supported finish ∧ finish.up = true ∧
      gain.recorded + 1209600 ≤ finish.observed := by
  obtain ⟨before, finish, later, t, eq, hold, support, up, ready⟩ :=
    (activation_iff _ _).mp h
  obtain ⟨past, gain, middle, eq', _, stamp, hg, hu, all⟩ := hold
  exact ⟨past, gain, middle, finish, later, by simp [eq, eq'], hg, hu,
    fun r hr => (all r hr).1, support, up, by rw [stamp]; exact ready⟩

#print axioms refreshed_majority_iff
#print axioms regain_timestamp
#print axioms default_activation_window
#print axioms refresh_missing
#print axioms timeout32_exact
#print axioms passes_iff
#print axioms minimum_votes
#print axioms majority_iff
#print axioms enable_iff
#print axioms flag_rules
#print axioms proposal_interpreted
#print axioms reset_on_loss
#print axioms enabled_forever
#print axioms holding_iff
#print axioms activation_iff

end XRPL.Amendments
