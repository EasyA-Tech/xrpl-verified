import Finality

/-!
Conditional cross-height consistency for families of certificate observations.
Each observer can use a different trust set. See Ancestry.md for the premises,
especially checkpoint freshness, availability, and the source correspondence.
-/
namespace XRPL.Ancestry
open XRPL.Consensus XRPL.Finality XRPL.SHAMap

/-! ## Recent ledger hashes, ordered oldest first -/

def pushHash (xs : List Digest) (d : Digest) : List Digest :=
  (if xs.length = 256 then xs.drop 1 else xs) ++ [d]

def recent (hashAtHeight : Nat → Digest) : Nat → List Digest
  | 0 => []
  | n+1 => pushHash (recent hashAtHeight n) (hashAtHeight (n+1))

def hashAt (xs : List Digest) (offset : Nat) : Option Digest :=
  if offset < xs.length then xs[xs.length - offset - 1]? else none

theorem recent_length (f : Nat → Digest) (n : Nat) :
    (recent f n).length = min n 256 := by
  induction n with
  | zero => simp [recent]
  | succ n ih =>
    rw [recent, pushHash]
    split <;> simp only [List.length_append, List.length_drop, List.length_singleton] <;> omega

theorem offset_from_end (xs : List Digest) (d : Nat) :
    hashAt xs d = xs.reverse[d]? := by
  unfold hashAt
  split
  · next h =>
      rw [List.getElem?_reverse h, show xs.length - d - 1 = xs.length - 1 - d by omega]
  · next h => exact (List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)).symm

/-- The ordinary skip entry, starting empty, retains the correct value
for every one of the last 256 insertions, including at eviction. -/
theorem recent_correct (f : Nat → Digest) (n d : Nat) (hn : d < n) (hd : d < 256) :
    hashAt (recent f n) d = some (f (n-d)) := by
  rw [offset_from_end]
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [recent, pushHash, List.reverse_append]
    cases d with
    | zero => simp
    | succ d =>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.getElem?_cons_succ, Nat.succ_sub_succ_eq_sub]
      split
      · next full =>
          rw [List.reverse_drop, List.getElem?_take, if_pos (by omega)]
          exact ih d (by omega) (by omega)
      · exact ih d (by omega) (by omega)

variable {V : Type}

/-- A full observation includes the observer's effective trust set, counted
signers, threshold, tip height, local copy of each ancestor, and the tip's
ordinary skip-list entry. Only headers at indices 1 through height matter. -/
structure Cert (V : Type) where
  height : Nat
  ledger : Nat → Header
  trusted : V → Bool
  votes : V → Bool
  quorum : Nat
  hashes : List Digest

def Cert.tip (c : Cert V) := c.ledger c.height

def Cert.hash (c : Cert V) (h : Hash) (n : Nat) := h (preimage (c.ledger n))

structure WellFormed (h : Hash) (c : Cert V) : Prop where
  positive : 0 < c.height
  numbering : ∀ i, 0 < i → i ≤ c.height → (c.ledger i).seq.val = i
  links : ∀ i, 0 < i → i < c.height → (c.ledger (i+1)).parent = c.hash h i
  rolling : c.hashes = recent (c.hash h) (c.height-1)

/-- Only the strict earlier-height case within 256 is used below.
The distant sparse skip table is deliberately outside this model. -/
def earlierHash (c : Cert V) (i : Nat) : Option Digest :=
  if i + 1 = c.height then some c.tip.parent
  else if i < c.height ∧ c.height - i ≤ 256 then hashAt c.hashes (c.height-i-1)
  else none

/-- The earlier-ledger comparison lets an absent hash pass.
That is why the proof establishes availability first. -/
def comparison (checkpoint : Digest) (found : Option Digest) : Prop :=
  match found with
  | none => True
  | some seen => seen = checkpoint

theorem available {h : Hash} {c : Cert V} (wf : WellFormed h c) {i : Nat}
    (pos : 0 < i) (prior : i < c.height) (fresh : c.height - i ≤ 256) :
    earlierHash c i = some (c.hash h i) := by
  unfold earlierHash
  split
  · next adj =>
      have link := wf.links i pos prior
      rw [adj] at link
      exact congrArg some link
  · rw [if_pos ⟨prior,fresh⟩, wf.rolling, recent_correct _ _ _ (by omega) (by omega)]
    rw [show c.height - 1 - (c.height - i - 1) = i by omega]

def Extends (new old : Cert V) : Prop :=
  old.height ≤ new.height ∧ ∀ j, 0 < j → j ≤ old.height → new.ledger j = old.ledger j

theorem extends_trans {a b c : Cert V} (bc : Extends c b) (ab : Extends b a) : Extends c a := by
  refine ⟨Nat.le_trans ab.1 bc.1, ?_⟩
  intro i pos upper
  exact (bc.2 i pos (Nat.le_trans upper ab.1)).trans (ab.2 i pos upper)

def Free (h : Hash) (x y : Cert V) : Prop :=
  ∀ i, 0 < i → i ≤ x.height → i ≤ y.height →
    x.hash h i = y.hash h i → preimage (x.ledger i) = preimage (y.ledger i)

/-- A single matching header determines all predecessors in two linked
histories, assuming collision freedom only at the heights compared. -/
theorem prefix_of_match {h : Hash} {new old : Cert V}
    (wn : WellFormed h new) (wo : WellFormed h old) (free : Free h new old)
    (le : old.height ≤ new.height) (eq : new.ledger old.height = old.tip) :
    Extends new old := by
  refine ⟨le, ?_⟩
  have back : ∀ d i, 0 < i → i+d = old.height → new.ledger i = old.ledger i := by
    intro d
    induction d with
    | zero =>
      intro i _ hi
      rw [show i = old.height by omega]
      exact eq
    | succ d ih =>
      intro i pos hi
      have next := ih (i+1) (by omega) (by omega)
      have parent : new.hash h i = old.hash h i := by
        rw [← wn.links i pos (by omega), ← wo.links i pos (by omega), next]
      exact header_unique (free i pos (by omega) (by omega) parent)
  intro i pos hi
  exact back (old.height-i) i pos (by omega)

theorem checked_extension {h : Hash} {new old : Cert V}
    (wn : WellFormed h new) (wo : WellFormed h old) (free : Free h new old)
    (prior : old.height < new.height) (fresh : new.height-old.height ≤ 256)
    (gate : comparison (old.hash h old.height) (earlierHash new old.height)) :
    Extends new old := by
  rw [available wn wo.positive prior fresh] at gate
  apply prefix_of_match wn wo free (by omega)
  exact header_unique (free _ wo.positive (by omega) (by omega) gate)

/-! ## Observers and trust-set changes -/

/-- The same identity can be marked faulty at some heights and not others.
For the anchor height the fault label must cover both observations of
every overlap edge. The clock windows and gate histories are per identity. -/
structure Family (V : Type) where
  h : Hash
  u : Roster V
  observed : Cert V → Prop
  faulty : Nat → V → Bool
  history : Nat → V → Gate
  start : Nat → V → Nat
  expiry : Nat
  informed : Cert V → V → Bool
  checkpoint : Cert V → V → Cert V

/-- Observations in the proof family represent genuine full-validation
certificates. Hash collision freedom is restricted to observed histories. -/
structure Evidence (s : Family V) : Prop where
  well : ∀ c, s.observed c → WellFormed s.h c
  free : ∀ c, s.observed c → ∀ d, s.observed d → Free s.h c d
  threshold : ∀ c, s.observed c → Meets s.u c.trusted c.votes c.quorum
  runs : ∀ n, ∀ v ∈ s.u.keys, s.faulty n v = false → Reachable s.expiry (s.history n v)
  authentic : ∀ c, s.observed c → Authentic s.u c.trusted c.votes (s.faulty c.height)
    (s.history c.height) (s.start c.height) s.expiry c.height (ledgerID s.h c.tip)

/-- Edges are comparisons of cardinalities, never comparisons of ledger IDs.
Every link uses an actual observed certificate at the anchor height. -/
inductive Connected (s : Family V) (a : Cert V) : Cert V → Prop where
  | here : s.observed a → Connected s a a
  | via {b c : Cert V} : Connected s a b → s.observed c → b.height = c.height →
      Overlap s.u b.trusted c.trusted (s.faulty b.height) b.quorum c.quorum →
      Connected s a c

theorem connected_agreement {s : Family V} (ev : Evidence s) {a b : Cert V}
    (path : Connected s a b) : s.observed b ∧ a.height = b.height ∧ a.tip = b.tip := by
  induction path with
  | here oa => exact ⟨oa,rfl,rfl⟩
  | @via b c _ oc same overlap ih =>
    obtain ⟨ob, height, ids⟩ := ih
    have authC := ev.authentic c oc
    rw [← same] at authC
    have idEq := validation_agreement overlap (ev.threshold b ob) (ev.threshold c oc)
      (ev.runs b.height) (ev.authentic b ob) authC
    have digestFree : s.h (preimage b.tip) = s.h (preimage c.tip) →
        preimage b.tip = preimage c.tip := by
      unfold Cert.tip
      rw [← same]
      exact ev.free b ob c oc b.height (ev.well b ob).positive (by omega) (by omega)
    exact ⟨oc, height.trans same, ids.trans (id_binding idEq digestFree)⟩

theorem connected_prefix {s : Family V} (ev : Evidence s) {a b : Cert V}
    (oa : s.observed a) (path : Connected s a b) : Extends b a := by
  obtain ⟨ob, same, eq⟩ := connected_agreement ev path
  apply prefix_of_match (ev.well b ob) (ev.well a oa) (ev.free b ob a oa) (by omega)
  rw [same]
  exact eq.symm

/-- There must be a counted signer outside an exceptional subset whenever
that subset is smaller than the quorum, even if every exception voted. -/
theorem counted_witness {u : Roster V} {l a bad : V → Bool} {q : Nat}
    (votes : Meets u l a q) (few : u.keys.countP (both l bad) < q) :
    ∃ v ∈ u.keys, l v = true ∧ a v = true ∧ bad v = false := by
  have add : ∀ xs : List V, xs.countP (both l a) ≤
      xs.countP (both l bad) + xs.countP (fun v => l v && a v && !bad v) := by
    intro xs
    induction xs with
    | nil => simp
    | cons v xs ih =>
      simp only [List.countP_cons, both] at *
      have cell : ∀ l a b : Bool,
          (if l && a then 1 else 0) ≤
          (if l && b then 1 else 0) + (if l && a && !b then 1 else 0) := by
        intro t u w
        cases t <;> cases u <;> cases w <;> decide
      have := cell (l v) (a v) (bad v)
      omega
  have bound := add u.keys
  unfold Meets at votes
  have pos : 0 < u.keys.countP (fun v => l v && a v && !bad v) := by omega
  obtain ⟨v,hv,h⟩ := List.countP_pos_iff.mp pos
  exact ⟨v,hv,by simpa [and_assoc] using h⟩

def exceptional (s : Family V) (c : Cert V) (v : V) : Bool :=
  s.faulty c.height v || !s.informed c v

/-- Per-height premises. The checkpoint at the moment of signing must be
a genuine observed certificate at a strictly smaller height in the interval.
Its identifier is unrestricted. Informed honest signers must have passed the
release's earlier-checkpoint comparison. -/
structure Conditions (s : Family V) (a : Cert V) : Prop where
  anchor : s.observed a
  connected : ∀ c, s.observed c → c.height = a.height → Connected s a c
  budget : ∀ c, s.observed c → a.height < c.height →
    s.u.keys.countP (both c.trusted (exceptional s c)) < c.quorum
  localGate : ∀ c, s.observed c → a.height < c.height →
    ∀ v ∈ s.u.keys, c.trusted v = true → c.votes v = true →
      s.faulty c.height v = false → s.informed c v = true →
      let p := s.checkpoint c v
      s.observed p ∧ a.height ≤ p.height ∧ p.height < c.height ∧
      c.height - p.height ≤ 256 ∧
      comparison (p.hash s.h p.height) (earlierHash c p.height)

/-- Extract an earlier checkpoint from a later certificate without assuming
an intersection of the two heights' trust lists or a shared signing key. -/
theorem certificate_step {s : Family V} {a c : Cert V} (ev : Evidence s)
    (rules : Conditions s a) (oc : s.observed c) (later : a.height < c.height) :
    ∃ p, s.observed p ∧ a.height ≤ p.height ∧ p.height < c.height ∧ Extends c p := by
  obtain ⟨v,hv,trusted,voted,good⟩ := counted_witness (ev.threshold c oc) (rules.budget c oc later)
  simp [exceptional] at good
  obtain ⟨op,lo,hi,fresh,ok⟩ := rules.localGate c oc later v hv trusted voted good.1 good.2
  exact ⟨_, op, lo, hi, checked_extension (ev.well c oc) (ev.well _ op)
    (ev.free c oc _ op) hi fresh ok⟩

/-- Arbitrary height differences are permitted. Each induction step only
needs an earlier certificate inside one ordinary skip window. -/
theorem cross_height {s : Family V} {a c : Cert V} (ev : Evidence s)
    (rules : Conditions s a) (oc : s.observed c) (later : a.height ≤ c.height) :
    Extends c a := by
  have aux : ∀ n, ∀ b : Cert V, b.height = n → s.observed b → a.height ≤ b.height →
      Extends b a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b hn ob above
      by_cases eq : b.height = a.height
      · exact connected_prefix ev rules.anchor (rules.connected b ob eq)
      obtain ⟨p,op,lo,hi,edge⟩ := certificate_step ev rules ob (by omega)
      exact extends_trans edge (ih p.height (by omega) p rfl op lo)
  exact aux c.height c rfl oc later

/-- The state rooted at the earlier height is bound across the two
histories. This concerns the historical state, not the later state. -/
theorem historical_lookup {s : Family V} {a c : Cert V} (ev : Evidence s)
    (rules : Conditions s a) (oc : s.observed c) (later : a.height ≤ c.height)
    {k : Key} {x y : Tree} {i : Nat} (pos : 0 < i) (le : i ≤ a.height)
    (left : (a.ledger i).state = root s.h x) (right : (c.ledger i).state = root s.h y)
    (nodes : NoCollision s.h (walk s.h k 0 x) (walk s.h k 0 y)) :
    lookup k 0 x = lookup k 0 y := by
  have eq := (cross_height ev rules oc later).2 i pos le
  exact lookup_binding nodes (by rw [← left, ← right, eq])

/-! ## A witness that the premises allow a complete change of trust

An abstract two-height instance, parameterized by the hash function.
No statement about production validator configurations is intended.
-/

def firstHeader : Header :=
  ⟨⟨1, by decide⟩, 0, zeroDigest, zeroDigest, zeroDigest, 0, 10, 10, 0⟩

def secondHeader (h : Hash) : Header :=
  ⟨⟨2, by decide⟩, 0, h (preimage firstHeader), zeroDigest, zeroDigest, 10, 20, 10, 0⟩

def demoChain (h : Hash) (i : Nat) : Header :=
  if i = 1 then firstHeader else secondHeader h

def demoCert (h : Hash) (who : Bool) : Cert Bool :=
  ⟨if who then 2 else 1, demoChain h, (· == who), (· == who), 1,
    if who then [h (preimage firstHeader)] else []⟩

def demo (h : Hash) : Family Bool where
  h := h
  u := ⟨[false, true], by decide⟩
  observed c := ∃ who, c = demoCert h who
  faulty _ _ := false
  history n v :=
    if n = (demoCert h v).height then step 600 initial ⟨n,n,ledgerID h (demoCert h v).tip⟩
    else initial
  start n _ := n
  expiry := 600
  informed _ _ := true
  checkpoint _ _ := demoCert h false

theorem demo_well (h : Hash) (who : Bool) : WellFormed h (demoCert h who) := by
  constructor
  · cases who <;> simp only [demoCert] <;> decide
  · intro i lo hi
    have h₂ : (demoCert h who).height ≤ 2 := by cases who <;> simp only [demoCert] <;> decide
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> rfl
  · intro i lo hi
    have h₂ : (demoCert h who).height ≤ 2 := by cases who <;> simp only [demoCert] <;> decide
    rw [show i = 1 by omega]
    rfl
  · cases who <;> rfl

theorem demo_evidence (h : Hash) : Evidence (demo h) := by
  constructor
  · rintro _ ⟨who, rfl⟩
    exact demo_well h who
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ i _ _ _ _
    rfl
  · rintro _ ⟨who, rfl⟩
    cases who <;> simp only [demoCert,demo,Meets] <;> decide
  · intro n v _ _
    simp only [demo]
    split
    · exact Reachable.next _ Reachable.start (Nat.zero_le _)
    · exact Reachable.start
  · rintro _ ⟨who, rfl⟩ v _ hv _ _
    change (v == who) = true at hv
    have e := of_decide_eq_true (show decide (v = who) = true from by simpa using hv)
    subst v
    let c := demoCert h who
    have pos := (demo_well h who).positive
    refine ⟨⟨c.height, c.height, ledgerID h c.tip⟩, ?_, rfl, rfl, Nat.le_refl _, ?_⟩
    · change _ ∈ (if c.height = c.height then
          step 600 initial ⟨c.height, c.height, ledgerID h c.tip⟩ else initial).issued
      rw [if_pos rfl]
      have hp : ¬c.height ≤ 0 := Nat.not_le_of_lt pos
      simp [step, baseline, initial, hp]
    · change c.height ≤ c.height + 600
      omega

theorem demo_conditions (h : Hash) : Conditions (demo h) (demoCert h false) := by
  constructor
  · exact ⟨false,rfl⟩
  · rintro _ ⟨who, rfl⟩ same
    cases who with
    | false => exact .here ⟨false,rfl⟩
    | true => simp [demoCert] at same
  · rintro _ ⟨who, rfl⟩ _
    cases who <;> change 0 < 1 <;> decide
  · rintro _ ⟨who, rfl⟩ above _ _ _ _ _ _
    cases who with
    | false => exact False.elim (Nat.lt_irrefl _ above)
    | true => exact ⟨⟨false,rfl⟩, Nat.le_refl _, by change 1 < 2; decide, by change 2-1 ≤ 256; decide, rfl⟩

theorem disjoint_witness (h : Hash) :
    Evidence (demo h) ∧ Conditions (demo h) (demoCert h false) ∧
    (demo h).observed (demoCert h true) ∧
    (∀ v, (demoCert h false).trusted v = true → (demoCert h true).trusted v = false) ∧
    Extends (demoCert h true) (demoCert h false) := by
  refine ⟨demo_evidence h, demo_conditions h, ⟨true,rfl⟩, ?_,
    cross_height (demo_evidence h) (demo_conditions h) ⟨true,rfl⟩ ?_⟩
  · intro v
    cases v <;> simp only [demoCert] <;> decide
  · change 1 ≤ 2
    decide

/-! ## One fork in the preferred-ledger walk

These independent lemmas concern an already ranked set of siblings. They
do not require a global ordering of two observers' preferred-ledger walks.
-/

structure Choice where
  support : Nat
  startID : Nat

def Ahead (x y : Choice) : Prop :=
  y.support < x.support ∨ (x.support = y.support ∧ y.startID < x.startID)

def RankedAtLeast (x y : Choice) : Prop :=
  y.support < x.support ∨ (x.support = y.support ∧ y.startID ≤ x.startID)

def award (c : Choice) (n : Nat) : Choice := {c with support := c.support + n}

def margin (winner runner : Choice) : Nat :=
  winner.support - runner.support + (if winner.startID > runner.startID then 1 else 0)

def descend (winner runner : Choice) (uncommitted : Nat) : Prop :=
  margin winner runner > uncommitted ∨ uncommitted = 0

/-- The source's bonus for holding the ID tie-breaker makes the test
exactly equivalent to enduring all outstanding support going to second. -/
theorem margin_iff {winner runner : Choice} (rank : Ahead winner runner) (u : Nat) :
    descend winner runner u ↔ Ahead winner (award runner u) := by
  unfold descend margin
  unfold Ahead at *
  simp only [award]
  split <;> omega

/-- The preferred child stays strictly ahead of any known competitor
after any assignment of the outstanding votes, holding prior support fixed. -/
theorem stable_choice {winner runner other : Choice} {u : Nat}
    (rank : Ahead winner runner) (order : RankedAtLeast runner other)
    (go : descend winner runner u) (a b : Nat) (budget : a + b ≤ u) :
    Ahead (award winner a) (award other b) := by
  have stable := (margin_iff rank u).mp go
  unfold RankedAtLeast at order
  unfold Ahead at stable ⊢
  simp only [award] at stable ⊢
  omega

theorem against_new_branch {winner runner : Choice} {u : Nat}
    (rank : Ahead winner runner) (positive : 0 < runner.support)
    (go : descend winner runner u) : u < winner.support := by
  have stable := (margin_iff rank u).mp go
  unfold Ahead at stable
  simp only [award] at stable
  omega

/-- When the margin is insufficient, the runner can at least prevent
a strict win if all uncommitted support goes to that runner. -/
theorem pause_witness {winner runner : Choice} {u : Nat}
    (rank : Ahead winner runner) (stop : ¬descend winner runner u) :
    ¬Ahead winner (award runner u) := fun h => stop ((margin_iff rank u).mpr h)

theorem sole_child_margin (winner : Choice) (u : Nat) (hp : 0 < winner.support) :
    (winner.support > u ∨ u = 0) ↔ u < winner.support := by omega

#print axioms recent_length
#print axioms offset_from_end
#print axioms recent_correct
#print axioms available
#print axioms extends_trans
#print axioms prefix_of_match
#print axioms checked_extension
#print axioms connected_agreement
#print axioms connected_prefix
#print axioms counted_witness
#print axioms certificate_step
#print axioms cross_height
#print axioms historical_lookup
#print axioms demo_well
#print axioms demo_evidence
#print axioms demo_conditions
#print axioms disjoint_witness
#print axioms margin_iff
#print axioms stable_choice
#print axioms against_new_branch
#print axioms pause_witness
#print axioms sole_child_margin

end XRPL.Ancestry
