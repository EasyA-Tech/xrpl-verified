import Std

/-!
XRP accounting model for XRPLF/rippled fc46e966d221aea0b78d9d3088c5c0be4151b79f.
All quantities are exact integer drops. See Accounting.md for the source mapping
and the assumptions required to apply these results to an actual ledger.
-/
namespace XRPL.Accounting

abbrev cap : Int := 100000000000000000

/-- The native-value projection. Escrow none represents a non-XRP escrow.
    Sponsorship none means its optional fee field is absent. -/
inductive Entry where
  | account (balance : Int)
  | channel (amount claimed : Int)
  | escrow (xrp : Option Int)
  | sponsorship (prepaid : Option Int)
  | other
  deriving Repr, DecidableEq

open Entry

def held : Entry → Int
  | account b => b
  | channel a b => a - b
  | escrow v | sponsorship v => v.getD 0
  | other => 0

def accountOK : Entry → Bool
  | account b => decide (0 ≤ b ∧ b ≤ cap)
  | _ => true

def total : List Entry → Int
  | [] => 0
  | e :: es => held e + total es

theorem total_append (xs ys : List Entry) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons e es ih => simp only [List.cons_append, total, ih, Int.add_assoc]

theorem total_perm {xs ys : List Entry} (p : xs.Perm ys) : total xs = total ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A deletion carries the final in-memory record, even though the record
    will be absent in the committed ledger. -/
structure Change where
  before : Option Entry
  after : Entry
  deleted : Bool
  deriving Repr

def debit (c : Change) : Int := (c.before.map held).getD 0

/-- XRPNotCreated::visitEntry adds a deleted account's final balance, but
    ignores the final fields of other deleted entries. -/
def credit (c : Change) : Int :=
  match c.after with
  | account b => b
  | e => if c.deleted then 0 else held e

def clean (c : Change) : Bool :=
  match c.after with
  | account b => !c.deleted || decide (b = 0)
  | _ => true

def balancesOK (c : Change) : Bool :=
  (c.before.map accountOK).getD true && accountOK c.after

def liveAfter (c : Change) : Option Entry := if c.deleted then none else some c.after
def oldEntries (cs : List Change) := cs.filterMap Change.before
def newEntries (cs : List Change) := cs.filterMap liveAfter

def visit : Int → List Change → Int
  | acc, [] => acc
  | acc, c :: cs => visit (acc - debit c + credit c) cs

theorem old_cons (c : Change) (cs : List Change) :
    total (oldEntries (c :: cs)) = debit c + total (oldEntries cs) := by
  cases c with
  | mk b a d => cases b <;> simp [oldEntries, debit, total]

theorem new_cons (c : Change) (cs : List Change) (h : clean c = true) :
    total (newEntries (c :: cs)) = credit c + total (newEntries cs) := by
  cases c with
  | mk b a d =>
    cases d <;> cases a <;>
      simp [newEntries, liveAfter, credit, clean, total, held] at h ⊢
    omega

/-- An imperative signed running sum agrees with a difference between
    multisets of live entries. This does not assume that the changes conserve XRP. -/
theorem visit_difference (cs : List Change) (acc : Int) (h : cs.all clean = true) :
    visit acc cs = acc + total (newEntries cs) - total (oldEntries cs) := by
  induction cs generalizing acc with
  | nil => simp [visit, newEntries, oldEntries, total]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [visit, ih _ h.2, new_cons c cs h.1, old_cons]
    omega

/-- Selected invariant checks in the zero-balance-on-deletion regime.
    This tests local fields and an accumulator, not a full ledger total. -/
def accepts (cs : List Change) (fee authorized : Int) : Bool :=
  let net := visit 0 cs
  decide (0 ≤ fee ∧ fee < cap ∧ fee ≤ authorized) &&
    decide (net ≤ 0 ∧ -net = fee) && cs.all balancesOK && cs.all clean

theorem accepts_iff (cs : List Change) (fee authorized : Int) :
    accepts cs fee authorized = true ↔
    0 ≤ fee ∧ fee < cap ∧ fee ≤ authorized ∧
    total (newEntries cs) + fee = total (oldEntries cs) ∧
    cs.all balancesOK = true ∧ cs.all clean = true := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hn, hl, ha⟩, ⟨_, he⟩⟩, hb⟩, hd⟩
    rw [visit_difference _ _ hd] at he
    exact ⟨hn, hl, ha, by omega, hb, hd⟩
  · rintro ⟨hn, hl, ha, he, hb, hd⟩
    refine ⟨⟨⟨⟨hn, hl, ha⟩, ?_⟩, hb⟩, hd⟩
    rw [visit_difference _ _ hd]
    omega

def accountsInRange (es : List Entry) : Prop := ∀ e ∈ es, accountOK e = true

theorem new_in_range {cs : List Change} (h : cs.all balancesOK = true) :
    accountsInRange (newEntries cs) := by
  intro e hem
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hem
  have hh := (List.all_eq_true.mp h) c hc
  unfold liveAfter at he
  split at he
  · contradiction
  · cases he
    simp only [balancesOK, Bool.and_eq_true] at hh
    exact hh.2


structure State where
  entries : List Entry
  headerDrops : Int

/-- A complete transaction journal, an unchanged frame (in any order), and
    the closed-ledger fee burn. The pre/post supply equation is a conclusion. -/
inductive Commit (s t : State) (fee authorized : Int) : Prop where
  | apply (changes : List Change) (frame : List Entry)
      (before : s.entries.Perm (oldEntries changes ++ frame))
      (after : t.entries.Perm (newEntries changes ++ frame))
      (checked : accepts changes fee authorized = true)
      (burn : t.headerDrops = s.headerDrops - fee)

theorem commit_accounting {s t : State} {fee authorized : Int}
    (h : Commit s t fee authorized) :
    0 ≤ fee ∧ fee < cap ∧ fee ≤ authorized ∧ total t.entries + fee = total s.entries ∧
    t.headerDrops + fee = s.headerDrops ∧
    (accountsInRange s.entries → accountsInRange t.entries) := by
  cases h with
  | apply cs frame pb pa hc burn =>
    obtain ⟨hn, hl, ha, he, hb, _⟩ := (accepts_iff _ _ _).mp hc
    refine ⟨hn, hl, ha, ?_, by omega, ?_⟩
    · rw [total_perm pb, total_perm pa, total_append, total_append]
      omega
    · intro hs e he'
      rcases List.mem_append.mp (pa.mem_iff.mp he') with hx | hx
      · exact new_in_range hb e hx
      · exact hs e (pb.mem_iff.mpr (List.mem_append.mpr (.inr hx)))

/-- Every finite sequence of committed transactions. The two indices
    accumulate the actual fees and the fees authorized in the transactions. -/
inductive Trace : State → State → Int → Int → Prop where
  | empty (s : State) : Trace s s 0 0
  | next {s t u : State} {f a g b : Int}
      (head : Commit s t f a) (tail : Trace t u g b) :
      Trace s u (f + g) (a + b)

theorem trace_accounting {s t : State} {fees authorized : Int}
    (h : Trace s t fees authorized) :
    0 ≤ fees ∧ fees ≤ authorized ∧ total t.entries + fees = total s.entries ∧
    t.headerDrops + fees = s.headerDrops ∧
    (accountsInRange s.entries → accountsInRange t.entries) := by
  induction h with
  | empty => simp
  | next head _ ih =>
    obtain ⟨hn, _, ha, hs, hh, hb⟩ := commit_accounting head
    obtain ⟨hn', ha', hs', hh', hb'⟩ := ih
    exact ⟨by omega, by omega, by omega, by omega, fun h => hb' (hb h)⟩

theorem trace_from_consistent_state {s t : State} {fees authorized : Int}
    (h : Trace s t fees authorized) (consistent : s.headerDrops = total s.entries)
    (initial : s.headerDrops ≤ cap) (hb : accountsInRange s.entries) :
    t.headerDrops = total t.entries ∧ t.headerDrops ≤ s.headerDrops ∧
    t.headerDrops ≤ cap ∧ fees ≤ authorized ∧ accountsInRange t.entries := by
  obtain ⟨hn, ha, hs, hh, hk⟩ := trace_accounting h
  exact ⟨by omega, by omega, by omega, ha, hk hb⟩

/-- Exact integer bounds for the running accumulator including each
    intermediate subtraction, before adding the post-image value. -/
def inRange128 (n : Int) : Prop :=
  -170141183460469231731687303715884105727 ≤ n ∧
  n ≤ 170141183460469231731687303715884105727

def intermediatesSafe : Int → List Change → Prop
  | acc, [] => inRange128 acc
  | acc, c :: cs => inRange128 acc ∧ inRange128 (acc - debit c) ∧
      intermediatesSafe (acc - debit c + credit c) cs

def bounded (c : Change) : Prop :=
  -cap ≤ debit c ∧ debit c ≤ cap ∧ -cap ≤ credit c ∧ credit c ≤ cap

theorem accumulator_budget (cs : List Change) (acc : Int)
    (fields : ∀ c ∈ cs, bounded c)
    (lower : -170141183460469231731687303715884105727 + 200000000000000000 * (cs.length : Int) ≤ acc)
    (upper : acc + 200000000000000000 * (cs.length : Int) ≤ 170141183460469231731687303715884105727) :
    intermediatesSafe acc cs := by
  induction cs generalizing acc with
  | nil =>
    simp only [List.length_nil, Int.ofNat_zero] at lower upper
    simp only [intermediatesSafe, inRange128]
    omega
  | cons c cs ih =>
    have h := fields c (List.mem_cons_self ..)
    unfold bounded cap at h
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one] at lower upper
    refine ⟨?_, ?_, ih _ (fun c' hc' => fields c' (List.mem_cons_of_mem c hc')) ?_ ?_⟩
    all_goals first | omega | unfold inRange128; omega

theorem accumulator_safe (cs : List Change) (count : cs.length < 2 ^ 64)
    (fields : ∀ c ∈ cs, bounded c) : intermediatesSafe 0 cs := by
  apply accumulator_budget cs 0 fields <;> omega


/-- Changes on disjoint projected entries compose with a separate fee payer.
    The writer of the journal must account for any aliases before applying this. -/
theorem accepts_with_neutral {charges effects : List Change} {fee auth : Int}
    (p : accepts charges fee auth = true) (q : accepts effects 0 0 = true) :
    accepts (charges ++ effects) fee auth = true := by
  obtain ⟨hn, hl, ha, he, hb, hd⟩ := (accepts_iff _ _ _).mp p
  obtain ⟨_, _, _, he', hb', hd'⟩ := (accepts_iff _ _ _).mp q
  apply (accepts_iff _ _ _).mpr
  refine ⟨hn, hl, ha, ?_, ?_, ?_⟩
  · unfold oldEntries newEntries at *
    rw [List.filterMap_append, List.filterMap_append, total_append, total_append]
    omega
  · simp [hb, hb']
  · simp [hd, hd']

def change (a b : Entry) : Change := ⟨some a, b, false⟩
def insertEntry (a : Entry) : Change := ⟨none, a, false⟩
def erase (a final : Entry) : Change := ⟨some a, final, true⟩

/-- Closed-ledger accounting for a successful direct payment between
    distinct existing accounts with the source paying the entire fee. -/
def direct (src dst amount fee : Int) : List Change :=
  [change (account src) (account (src - fee - amount)),
   change (account dst) (account (dst + amount))]

theorem direct_payment {src dst amount fee reserve : Int}
    (available : amount + max reserve fee ≤ src)
    (positive : 0 < amount) (nonnegative : 0 ≤ fee) (dest : 0 ≤ dst)
    (supply : src + dst ≤ cap) :
    accepts (direct src dst amount fee) fee fee = true ∧
    max 0 (reserve - fee) ≤ src - fee - amount ∧ dst < dst + amount := by
  simp [direct, change, accepts, visit, debit, credit, held, balancesOK, accountOK, clean]
  omega

theorem direct_commit {src dst amount fee reserve : Int} (frame : List Entry) (header : Int)
    (available : amount + max reserve fee ≤ src)
    (positive : 0 < amount) (nonnegative : 0 ≤ fee) (dest : 0 ≤ dst)
    (supply : src + dst ≤ cap) :
    Commit ⟨account src :: account dst :: frame, header⟩
      ⟨account (src - fee - amount) :: account (dst + amount) :: frame, header - fee⟩
      fee fee := by
  exact Commit.apply (direct src dst amount fee) frame (.refl _) (.refl _)
    (direct_payment available positive nonnegative dest supply).1 rfl

/-- The source is not charged the fee in a delegated or sponsored payment. -/
theorem payment_separate_payer {src dst amount reserve fee auth : Int}
    {charges : List Change} (paid : accepts charges fee auth = true)
    (available : amount + reserve ≤ src) (positive : 0 < amount)
    (r : 0 ≤ reserve) (dest : 0 ≤ dst) (supply : src + dst ≤ cap) :
    accepts (charges ++ direct src dst amount 0) fee auth = true ∧ reserve ≤ src - amount := by
  have enough : amount + max reserve 0 ≤ src := by omega
  exact ⟨accepts_with_neutral paid
    (direct_payment enough positive (by omega) dest supply).1, by omega⟩

inductive Payer where
  | ordinary
  | prefunded (feeLimit : Option Int)
  | cosigned (reserve : Int)
  deriving Repr

def policyOK : Payer → Prop
  | .prefunded (some m) => 0 ≤ m
  | .cosigned reserve => 0 ≤ reserve
  | _ => True

def resetFee (payer : Payer) (balance requested : Int) : Int :=
  let limited := match payer with
    | .prefunded (some m) => min requested m
    | _ => requested
  let spendable := match payer with
    | .cosigned r => if balance > r then balance - r else 0
    | _ => balance
  if limited > spendable then spendable else limited

theorem reset_limits {payer : Payer} {balance requested : Int}
    (h : policyOK payer) (hb : 0 ≤ balance) (hf : 0 ≤ requested) :
    0 ≤ resetFee payer balance requested ∧ resetFee payer balance requested ≤ requested ∧
    resetFee payer balance requested ≤ balance := by
  cases payer with
  | prefunded m =>
    cases m <;> simp [policyOK, resetFee] at h ⊢ <;> split <;> omega
  | ordinary =>
    simp [resetFee]; split <;> omega
  | cosigned r =>
    simp [policyOK, resetFee] at h ⊢
    split <;> split <;> omega

theorem reset_sponsor_reserve (balance requested r : Int) :
    min balance r ≤ balance - resetFee (.cosigned r) balance requested := by
  simp [resetFee]
  split <;> split <;> omega

theorem reset_prefund_cap (balance requested m : Int) :
    resetFee (.prefunded (some m)) balance requested ≤ m := by
  simp [resetFee]
  split <;> omega


def feePool (amount : Int) : Entry :=
  sponsorship (if amount = 0 then none else some amount)

theorem feePool_value (n : Int) : held (feePool n) = n := by
  unfold feePool
  split <;> simp_all [held]

def feeChange (payer : Payer) (balance fee : Int) : Change :=
  match payer with
  | .prefunded _ => change (feePool balance) (feePool (balance - fee))
  | _ => change (account balance) (account (balance - fee))

theorem fee_accounting {payer : Payer} {balance fee auth : Int}
    (hb : balance ≤ cap) (low : 0 ≤ fee) (hi : fee < cap)
    (funded : fee ≤ balance) (authorized : fee ≤ auth) :
    accepts [feeChange payer balance fee] fee auth = true := by
  cases payer with
  | prefunded _ =>
    simp [accepts, feeChange, change, debit, credit, visit, balancesOK, clean, feePool,
      accountOK, held]
    split <;> split <;> simp_all <;> omega
  | ordinary | cosigned _ =>
    simp [accepts, feeChange, change, debit, credit, visit, balancesOK, clean, accountOK, held]
    omega

theorem reset_accounting {payer : Payer} {balance requested : Int}
    (h : policyOK payer) (hb : 0 ≤ balance) (upper : balance ≤ cap)
    (hf : 0 ≤ requested) (limit : requested < cap) :
    accepts [feeChange payer balance (resetFee payer balance requested)]
      (resetFee payer balance requested) requested = true := by
  obtain ⟨hn, ha, hbal⟩ := reset_limits h hb hf
  exact fee_accounting upper hn (by omega) hbal ha

/-- The escrow and channel actions below describe the balance effects alone.
    A disjoint fee deduction can be composed using accepts_with_neutral. -/
def lockEscrow (src amount : Int) : List Change :=
  [change (account src) (account (src - amount)), insertEntry (escrow (some amount))]

def freeEscrow (dst amount : Int) : List Change :=
  [erase (escrow (some amount)) (escrow (some amount)),
   change (account dst) (account (dst + amount))]

theorem escrow_lock {src amount reserve : Int} (pos : 0 < amount)
    (afford : amount + reserve ≤ src) (r : 0 ≤ reserve) (s : src ≤ cap) :
    accepts (lockEscrow src amount) 0 0 = true ∧ reserve ≤ src - amount := by
  simp [lockEscrow, change, insertEntry, accepts, visit, debit, credit, held, balancesOK,
    accountOK, clean]
  omega

theorem escrow_release {dst amount : Int} (pos : 0 < amount)
    (s : dst + amount ≤ cap) (d : 0 ≤ dst) :
    accepts (freeEscrow dst amount) 0 0 = true ∧ dst < dst + amount := by
  simp [freeEscrow, change, erase, accepts, visit, debit, credit, held, balancesOK,
    accountOK, clean]
  omega

def openChannel (src amount : Int) : List Change :=
  [change (account src) (account (src - amount)), insertEntry (channel amount 0)]

def fundChannel (src funds paid amount : Int) : List Change :=
  [change (account src) (account (src - amount)),
   change (channel funds paid) (channel (funds + amount) paid)]

def claimChannel (dst funds paid requested : Int) : List Change :=
  [change (channel funds paid) (channel funds requested),
   change (account dst) (account (dst + (requested - paid)))]

def closeChannel (src funds paid : Int) : List Change :=
  [erase (channel funds paid) (channel funds paid),
   change (account src) (account (src + funds - paid))]

theorem channel_create {src amount : Int} (pos : 0 < amount)
    (afford : amount ≤ src) (s : src ≤ cap) :
    accepts (openChannel src amount) 0 0 = true ∧ 0 ≤ src - amount := by
  simp [openChannel, change, insertEntry, accepts, visit, debit, credit, held, balancesOK,
    accountOK, clean]
  omega

theorem channel_fund {src funds paid amount reserve : Int} (pos : 0 < amount)
    (afford : amount + reserve ≤ src) (r : 0 ≤ reserve) (s : src ≤ cap)
    (unspent : paid ≤ funds) :
    accepts (fundChannel src funds paid amount) 0 0 = true ∧
    reserve ≤ src - amount ∧ paid ≤ funds + amount := by
  simp [fundChannel, change, accepts, visit, debit, credit, held, balancesOK, accountOK, clean]
  omega

theorem channel_claim {dst funds paid requested : Int}
    (inc : paid < requested) (funded : requested ≤ funds)
    (d : 0 ≤ dst) (s : dst + (funds - paid) ≤ cap) :
    accepts (claimChannel dst funds paid requested) 0 0 = true ∧
    0 < requested - paid ∧ 0 ≤ funds - requested ∧
    (requested - paid) + (funds - requested) = funds - paid := by
  simp [claimChannel, change, accepts, visit, debit, credit, held, balancesOK, accountOK, clean]
  omega

theorem channel_close {src funds paid : Int} (funded : paid ≤ funds)
    (s : 0 ≤ src) (upper : src + (funds - paid) ≤ cap) :
    accepts (closeChannel src funds paid) 0 0 = true ∧ src ≤ src + funds - paid := by
  simp [closeChannel, change, erase, accepts, visit, debit, credit, held, balancesOK,
    accountOK, clean]
  have cap_pos : 0 < cap := by decide
  omega

theorem account_delete {src dst : Int} (hs : 0 ≤ src) (hd : 0 ≤ dst) (s : src + dst ≤ cap) :
    accepts [erase (account src) (account 0), change (account dst) (account (dst + src))]
      0 0 = true := by
  simp [change, erase, accepts, visit, debit, credit, held, balancesOK, accountOK, clean]
  have cap_pos : 0 < cap := by decide
  omega


/-! Closed-ledger control flow after canApply, in the absence of dry runs.
A false extraChecks flag means a resettable first-pass failure or an
unrecoverable failure on a fee-only attempt. fit is an external observation.
A fee-only attempt rebuilds from the original state, excluding tentative
payments and any tentative fee burn. Zero-value bookkeeping is projected out.
-/

structure Candidate where
  changes : List Change
  frame : List Entry
  fee : Int
  extraChecks : Bool
  fit : Bool

def Candidate.passes (c : Candidate) (auth : Int) : Bool :=
  c.extraChecks && accepts c.changes c.fee auth

def Candidate.basedAt (c : Candidate) (s : State) : Prop :=
  s.entries.Perm (oldEntries c.changes ++ c.frame)

def Candidate.post (c : Candidate) (s : State) : State :=
  ⟨newEntries c.changes ++ c.frame, s.headerDrops - c.fee⟩

structure Retry where
  payer : Payer
  balance : Int
  frame : List Entry
  extraChecks : Int → Bool
  fit : Int → Bool

def Retry.claim (r : Retry) (requested : Int) : Candidate :=
  let f := resetFee r.payer r.balance requested
  ⟨[feeChange r.payer r.balance f], r.frame, f, r.extraChecks f, r.fit f⟩

def choose (primary : Candidate) (r : Retry) (auth : Int) : Option Candidate :=
  if primary.passes auth then some primary
  else
    let c := r.claim primary.fee
    if c.passes auth then some c else none

def resolve (primary : Candidate) (r : Retry) (auth : Int) : Option Candidate :=
  match choose primary r auth with
  | none => none
  | some c =>
    if c.fit then some c
    else
      let fallback := r.claim c.fee
      if fallback.passes auth && fallback.fit then some fallback else none

theorem claim_based_at {s : State} {r : Retry}
    (base : (r.claim 0).basedAt s) (requested : Int) :
    (r.claim requested).basedAt s := by
  unfold Candidate.basedAt Retry.claim at *
  cases h : r.payer <;> simp [h, oldEntries, feeChange, change] at base ⊢ <;> exact base

theorem choose_checked {p c : Candidate} {r : Retry} {auth : Int} {s : State}
    (base : p.basedAt s) (retryBase : (r.claim 0).basedAt s)
    (result : choose p r auth = some c) :
    c.basedAt s ∧ c.passes auth = true := by
  unfold choose at result
  split at result
  · cases result
    exact ⟨base, by assumption⟩
  · dsimp only at result
    split at result
    · cases result
      exact ⟨claim_based_at retryBase _, by assumption⟩
    · contradiction

theorem resolved_checked {p c : Candidate} {r : Retry} {auth : Int} {s : State}
    (base : p.basedAt s) (retryBase : (r.claim 0).basedAt s)
    (result : resolve p r auth = some c) :
    c.basedAt s ∧ c.passes auth = true ∧ c.fit = true := by
  unfold resolve at result
  cases h : choose p r auth with
  | none => simp [h] at result
  | some selected =>
    rw [h] at result
    dsimp only at result
    split at result
    · cases result
      obtain ⟨hc, hp⟩ := choose_checked base retryBase h
      exact ⟨hc, hp, by assumption⟩
    · split at result
      · rename_i hg
        cases result
        simp only [Bool.and_eq_true] at hg
        exact ⟨claim_based_at retryBase _, hg⟩
      · contradiction

def applyResult (s : State) : Option Candidate → State
  | none => s
  | some c => c.post s

def charged : Option Candidate → Int
  | none => 0
  | some c => c.fee

theorem resolve_trace {p : Candidate} {r : Retry} {auth : Int} {s : State}
    (base : p.basedAt s) (retryBase : (r.claim 0).basedAt s) :
    Trace s (applyResult s (resolve p r auth)) (charged (resolve p r auth))
      (if (resolve p r auth).isSome then auth else 0) := by
  cases h : resolve p r auth with
  | none => exact .empty _
  | some c =>
    obtain ⟨hc, hp, _⟩ := resolved_checked base retryBase h
    simp only [Candidate.passes, Bool.and_eq_true] at hp
    have commit : Commit s (c.post s) c.fee auth :=
      .apply c.changes c.frame hc (.refl _) hp.2 rfl
    simpa [charged, applyResult] using Trace.next commit (.empty _)

theorem oversize_fee_only {p selected : Candidate} {r : Retry} {auth : Int}
    (first : choose p r auth = some selected) (tooLarge : selected.fit = false) :
    resolve p r auth = some (r.claim selected.fee) ∨ resolve p r auth = none := by
  simp [resolve, first, tooLarge]


theorem reset_idempotent (payer : Payer) (balance requested : Int) :
    resetFee payer balance (resetFee payer balance requested) =
    resetFee payer balance requested := by
  cases payer with
  | prefunded m =>
    cases m <;> simp [resetFee] <;> (repeat' split) <;> omega
  | ordinary =>
    simp [resetFee]; (repeat' split) <;> omega
  | cosigned r =>
    simp [resetFee]; (repeat' split) <;> omega

theorem oversize_no_double_charge {p selected : Candidate} {r : Retry} {auth : Int}
    (first : choose p r auth = some selected) (tooLarge : selected.fit = false)
    (policy : policyOK r.payer) (balance : 0 ≤ r.balance) (fee : 0 ≤ selected.fee) :
    0 ≤ charged (resolve p r auth) ∧ charged (resolve p r auth) ≤ selected.fee := by
  rcases oversize_fee_only first tooLarge with ho | ho
  · rw [ho]
    have h := reset_limits policy balance fee
    exact ⟨h.1, h.2.1⟩
  · rw [ho]
    exact ⟨by decide, fee⟩

theorem trace_fee_limit {s t : State} {fees auth : Int}
    (h : Trace s t fees auth) (initial : total s.entries ≤ cap)
    (nonnegative : ∀ e ∈ t.entries, 0 ≤ held e) : fees ≤ cap := by
  have allNonnegative (es : List Entry) (hn : ∀ e ∈ es, 0 ≤ held e) : 0 ≤ total es := by
    induction es with
    | nil => exact Int.le_refl _
    | cons e es ih =>
      exact Int.add_nonneg (hn _ (.head _)) (ih (fun x hx => hn x (.tail _ hx)))
  have ht := allNonnegative _ nonnegative
  have he := (trace_accounting h).2.2.1
  omega


-- Non-vacuity and rejection controls evaluated by the kernel.
example : accepts (direct 44 10 30 8) 8 8 = true := by decide
example : accepts [change (account 100) (account 101)] 0 0 = false := by decide
example : accepts [change (account 100) (account 99)] 0 0 = false := by decide
example : accepts [change (account 100) (account 99)] 1 0 = false := by decide
example : accepts [erase (account 100) (account 1)] 99 99 = false := by decide
example : accepts [change (channel 100 20) (channel 100 50),
    change (account 2) (account 32)] 0 0 = true := by decide
example : resetFee (.cosigned 17) 20 10 = 3 := by decide
example : resetFee (.prefunded (some 4)) 10 9 = 4 := by decide

#print axioms visit_difference
#print axioms accepts_iff
#print axioms accumulator_safe
#print axioms commit_accounting
#print axioms trace_accounting
#print axioms trace_from_consistent_state
#print axioms trace_fee_limit
#print axioms direct_commit
#print axioms payment_separate_payer
#print axioms reset_accounting
#print axioms reset_idempotent
#print axioms reset_sponsor_reserve
#print axioms reset_prefund_cap
#print axioms escrow_lock
#print axioms escrow_release
#print axioms channel_create
#print axioms channel_fund
#print axioms channel_claim
#print axioms channel_close
#print axioms account_delete
#print axioms resolve_trace
#print axioms oversize_no_double_charge

end XRPL.Accounting
