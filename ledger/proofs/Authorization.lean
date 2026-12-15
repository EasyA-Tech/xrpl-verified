import Std

/-!
Authorization of an existing initiator and one-account replay protection.
Source map and assumptions in ../Authorization.md. All predicates on keys
start after public key decoding and account-ID derivation.
-/
namespace XRPL.Authorization


structure Root where
  disabled : Bool
  regular : Option Nat

def single (account signer : Nat) (r : Root) : Bool :=
  if r.regular = some signer then true
  else if !r.disabled && account == signer then true
  else false

theorem single_iff (a k : Nat) (r : Root) :
    single a k r = true ↔ r.regular = some k ∨ (r.disabled = false ∧ a = k) := by
  simp [single]

structure Signer where
  id : Nat
  key : Nat
  verified : Bool

structure Entry where
  id : Nat
  weight : Fin 65536

abbrev Roots := Nat → Option Root

def keyOK (roots : Roots) (s : Signer) : Bool :=
  if s.key = s.id then
    match roots s.id with
    | none => true
    | some r => !r.disabled
  else
    match roots s.id with
    | none => false
    | some r => r.regular == some s.key

theorem keyOK_iff (roots : Roots) (s : Signer) :
    keyOK roots s = true ↔
      (s.key = s.id ∧ (roots s.id = none ∨
        ∃ r, roots s.id = some r ∧ r.disabled = false)) ∨
      (s.key ≠ s.id ∧ ∃ r, roots s.id = some r ∧ r.regular = some s.key) := by
  by_cases eq : s.key = s.id <;> cases h : roots s.id <;> simp [keyOK, h, eq]

/-- The helper compares each signer with its predecessor, starting at zero. -/
def checkOrder (owner last : Nat) : List Signer → Bool
  | [] => true
  | s :: ss => s.id != owner && last < s.id && s.verified && checkOrder owner s.id ss

def Ordered (ss : List Signer) := ss.Pairwise (fun a b => a.id < b.id)

theorem order_iff (owner last : Nat) (ss : List Signer) :
    checkOrder owner last ss = true ↔
      Ordered ss ∧ ∀ s ∈ ss, s.id ≠ owner ∧ last < s.id ∧ s.verified = true := by
  induction ss generalizing last with
  | nil => simp [Ordered, checkOrder]
  | cons s ss ih =>
    simp only [checkOrder, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ih,
      Ordered, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨⟨hne, hlt⟩, hv⟩, hp, hall⟩
      refine ⟨⟨fun a ha => (hall a ha).2.1, hp⟩, ⟨hne, hlt, hv⟩, ?_⟩
      intro a ha
      obtain ⟨ho, hs, hv'⟩ := hall a ha
      exact ⟨ho, Nat.lt_trans hlt hs, hv'⟩
    · rintro ⟨⟨hfirst, hp⟩, ⟨hne, hlt, hv⟩, hall⟩
      exact ⟨⟨⟨hne, hlt⟩, hv⟩, hp, fun a ha =>
        ⟨(hall a ha).1, hfirst a ha, (hall a ha).2.2⟩⟩

theorem no_duplicate_weight {owner last : Nat} {ss : List Signer}
    (h : checkOrder owner last ss = true) : (ss.map Signer.id).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {_ _} ht => Nat.ne_of_lt ht) ((order_iff _ _ _).mp h).1

/-- The cursor retains the current entry after a match. -/
def seek (id : Nat) (es : List Entry) : List Entry :=
  es.dropWhile (fun e => decide (e.id < id))

def lookup (id : Nat) (es : List Entry) : Option Entry :=
  es.find? (fun e => e.id == id)

def Sorted (es : List Entry) := es.Pairwise (fun a b => a.id < b.id)

theorem seek_sublist (id : Nat) (es : List Entry) : (seek id es).Sublist es := by
  exact List.dropWhile_sublist _

theorem seek_preserves {lo id : Nat} (h : lo ≤ id) (es : List Entry) :
    lookup id (seek lo es) = lookup id es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases lt : e.id < lo
    · have ne : e.id ≠ id := by omega
      simp [seek, lookup, lt, ne] at ih ⊢
      exact ih
    · simp [seek, lt]

theorem head_lower (id : Nat) (es : List Entry) (e : Entry) (rest : List Entry)
    (he : seek id es = e :: rest) : id ≤ e.id := by
  induction es with
  | nil => simp [seek] at he
  | cons a xs ih =>
    by_cases ha : a.id < id
    · apply ih
      simpa [seek, ha] using he
    · simp [seek, ha] at he
      exact he.1 ▸ Nat.le_of_not_lt ha

theorem seek_matches (id : Nat) (es : List Entry) (hs : Sorted es) :
    (match seek id es with
    | [] => none
    | e :: _ => if e.id = id then some e else none) = lookup id es := by
  rw [← seek_preserves (Nat.le_refl id) es]
  have sorted := List.Pairwise.sublist (seek_sublist id es) hs
  cases hc : seek id es with
  | nil => rfl
  | cons e rest =>
    have lower := head_lower id es e rest hc
    rw [hc] at sorted
    by_cases he : e.id = id
    · simp [lookup, he]
    · have none : lookup id rest = none := by
        apply List.find?_eq_none.mpr
        intro a ha
        have := (List.pairwise_cons.mp sorted).1 a ha
        simp [show a.id ≠ id by omega]
      simp [lookup, he]
      exact none.symm


def walk (roots : Roots) (es : List Entry) : List Signer → Option Nat
  | [] => some 0
  | s :: ss =>
    match seek s.id es with
    | [] => none
    | e :: more =>
      if e.id = s.id ∧ keyOK roots s then
        (walk roots (e :: more) ss).map (fun n => e.weight.val + n)
      else none

def Valid (roots : Roots) (es : List Entry) (s : Signer) : Prop :=
  keyOK roots s = true ∧ (lookup s.id es).isSome = true

def weight (es : List Entry) (s : Signer) : Nat :=
  match lookup s.id es with
  | none => 0
  | some e => e.weight.val

def total (es : List Entry) (ss : List Signer) : Nat := (ss.map (weight es)).sum

/-- The cursor implementation agrees with independently looking up each ID in
    the entire list. Neither membership nor the total is assumed. -/
theorem walk_iff (roots : Roots) (es : List Entry) (ss : List Signer) (n : Nat)
    (hes : Sorted es) (hss : Ordered ss) :
    walk roots es ss = some n ↔
    (∀ s ∈ ss, Valid roots es s) ∧ total es ss = n := by
  induction ss generalizing es n with
  | nil => simp [walk, total]
  | cons s ss ih =>
    obtain ⟨greater, ordered⟩ := List.pairwise_cons.mp hss
    have hs : Sorted (seek s.id es) := List.Pairwise.sublist (seek_sublist _ _) hes
    have keep (t) (ht : t ∈ ss) := seek_preserves (Nat.le_of_lt (greater t ht)) es
    have all : (∀ t ∈ ss, Valid roots (seek s.id es) t) ↔
        (∀ t ∈ ss, Valid roots es t) := by
      constructor
      · intro h t ht
        simpa [Valid, keep t ht] using h t ht
      · intro h t ht
        simpa [Valid, keep t ht] using h t ht
    have sum : total (seek s.id es) ss = total es ss := by
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      simp [weight, keep t ht]
    have tail (k) : walk roots (seek s.id es) ss = some k ↔
        (∀ t ∈ ss, Valid roots es t) ∧ total es ss = k := by
      rw [ih _ _ hs ordered, all, sum]
    have hm := seek_matches s.id es hes
    rw [walk, List.forall_mem_cons]
    have tsum : total es (s :: ss) = weight es s + total es ss := by simp [total]
    rw [tsum]
    cases hc : seek s.id es with
    | nil =>
      rw [hc] at hm
      simp [Valid, ← hm]
    | cons e rest =>
      rw [hc] at hm tail
      by_cases he : e.id = s.id
      · have found : lookup s.id es = some e := by simpa [he] using hm.symm
        by_cases key : keyOK roots s = true
        · simp [he, Valid, key, weight, found, tail, and_assoc]
        · simp [he, Valid, key]
      · have miss : lookup s.id es = none := by simpa [he] using hm.symm
        simp [he, Valid, miss]

def approve (owner quorum : Nat) (roots : Roots) (es : List Entry) (ss : List Signer) : Bool :=
  if 1 ≤ ss.length ∧ ss.length ≤ 32 ∧ checkOrder owner 0 ss then
    match walk roots es ss with
    | none => false
    | some n => decide (quorum ≤ n)
  else false

theorem approve_iff (owner quorum : Nat) (roots : Roots) (es : List Entry)
    (ss : List Signer) (hes : Sorted es) :
    approve owner quorum roots es ss = true ↔
      1 ≤ ss.length ∧ ss.length ≤ 32 ∧ Ordered ss ∧
      (∀ s ∈ ss, s.id ≠ owner ∧ 0 < s.id ∧ s.verified = true) ∧
      (∀ s ∈ ss, Valid roots es s) ∧ quorum ≤ total es ss := by
  unfold approve
  split
  · rename_i guard
    obtain ⟨hmin, hmax, horder⟩ := guard
    obtain ⟨hordered, hall⟩ := (order_iff _ _ _).mp horder
    simp only [hmin, hmax, hordered, hall, true_and]
    cases hw : walk roots es ss with
    | none =>
      have hn : ¬(∀ s ∈ ss, Valid roots es s) := by
        intro hv
        have := (walk_iff roots es ss (total es ss) hes hordered).mpr ⟨hv, rfl⟩
        simp [hw] at this
      simp [hn]
    | some n =>
      obtain ⟨hv, ht⟩ := (walk_iff _ _ _ _ hes hordered).mp hw
      simp only [ht, decide_eq_true_eq]
      exact ⟨fun h => ⟨hall, hv, h⟩, fun h => h.2.2⟩
  · rename_i guard
    rw [order_iff] at guard
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => guard ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem total_bound (es : List Entry) (ss : List Signer) :
    total es ss ≤ ss.length * 65535 := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    have bound : weight es s ≤ 65535 := by
      unfold weight
      split
      · omega
      · rename_i e _
        have := e.weight.isLt
        omega
    simp [total] at ih ⊢
    omega

theorem sum_exact (es : List Entry) (ss : List Signer) (hlen : ss.length ≤ 32) :
    total es ss ≤ 2097120 ∧ (BitVec.ofNat 32 (total es ss)).toNat = total es ss := by
  have := total_bound es ss
  constructor
  · omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The same cursor, now with a left-to-right, wrapping 32-bit accumulator. -/
def walk32 (roots : Roots) (es : List Entry) (acc : BitVec 32) :
    List Signer → Option (BitVec 32)
  | [] => some acc
  | s :: ss =>
    match seek s.id es with
    | [] => none
    | e :: more =>
      if e.id = s.id ∧ keyOK roots s then
        walk32 roots (e :: more) (acc + BitVec.ofNat 32 e.weight.val) ss
      else none

theorem walk32_exact (roots : Roots) (es : List Entry) (acc : BitVec 32)
    (ss : List Signer) (room : acc.toNat + ss.length * 65535 < 2^32) :
    (walk32 roots es acc ss).map BitVec.toNat =
      (walk roots es ss).map (fun n => acc.toNat + n) := by
  induction ss generalizing es acc with
  | nil => simp [walk32, walk]
  | cons s ss ih =>
    rw [walk32, walk]
    cases seek s.id es with
    | nil => rfl
    | cons e rest =>
      simp only
      split
      · have lt : e.weight.val < 65536 := e.weight.isLt
        simp only [List.length_cons] at room
        have sum : (acc + BitVec.ofNat 32 e.weight.val).toNat =
            acc.toNat + e.weight.val := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show e.weight.val < 2^32 by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [ih _ _ (by rw [sum]; omega), sum]
        cases walk roots (e :: rest) ss <;> simp [Nat.add_assoc]
      · rfl

theorem walk32_iff (roots : Roots) (es : List Entry) (ss : List Signer) (n : Nat)
    (hes : Sorted es) (hss : Ordered ss) (hlen : ss.length ≤ 32) :
    (walk32 roots es 0 ss).map BitVec.toNat = some n ↔
      (∀ s ∈ ss, Valid roots es s) ∧ total es ss = n := by
  have room : (0 : BitVec 32).toNat + ss.length * 65535 < 2^32 := by
    change 0 + _ < _
    omega
  rw [walk32_exact roots es _ ss room, ← walk_iff roots es ss n hes hss]
  cases walk roots es ss <;> simp

/-- Ordinary primary signatures, with Signers present, no TxnSignature,
    and a decoded signer list. No dry run or batch shortcut. -/
def approve32 (owner : Nat) (quorum : BitVec 32) (roots : Roots)
    (es : List Entry) (ss : List Signer) : Bool :=
  if 1 ≤ ss.length ∧ ss.length ≤ 32 ∧ checkOrder owner 0 ss then
    match walk32 roots es 0 ss with
    | none => false
    | some n => decide (quorum.toNat ≤ n.toNat)
  else false

theorem approve32_eq (owner : Nat) (quorum : BitVec 32) (roots : Roots)
    (es : List Entry) (ss : List Signer) :
    approve32 owner quorum roots es ss = approve owner quorum.toNat roots es ss := by
  unfold approve32 approve
  split
  · rename_i h
    have room : (0 : BitVec 32).toNat + ss.length * 65535 < 2^32 := by
      change 0 + _ < _
      have := h.2.1
      omega
    have hw := walk32_exact roots es 0 ss room
    cases h32 : walk32 roots es 0 ss <;> cases hw' : walk roots es ss <;>
      simp [h32, hw'] at hw ⊢
    all_goals simp_all
  · rfl

theorem approve32_iff (owner : Nat) (quorum : BitVec 32) (roots : Roots)
    (es : List Entry) (ss : List Signer) (hes : Sorted es) :
    approve32 owner quorum roots es ss = true ↔
      1 ≤ ss.length ∧ ss.length ≤ 32 ∧ Ordered ss ∧
      (∀ s ∈ ss, s.id ≠ owner ∧ 0 < s.id ∧ s.verified = true) ∧
      (∀ s ∈ ss, Valid roots es s) ∧ quorum.toNat ≤ total es ss := by
  rw [approve32_eq, approve_iff owner _ roots es ss hes]


/-! One continuous account history, projected onto Sequence and live Tickets. -/
inductive Proxy where
  | seq (n : Nat)
  | ticket (n : Nat)
  deriving DecidableEq

def Proxy.number : Proxy → Nat
  | .seq n | .ticket n => n

structure Counter where
  next : Nat
  live : Nat → Bool

/-- The reservation predicate abstracts the enabled amendment and the lookup
    of a matching transaction proposal. -/
def eligible (s : Counter) (allowed : Bool) : Proxy → Bool
  | .seq n => n == s.next
  | .ticket n => n < s.next && s.live n && allowed

def decode (n : Nat) (ticket : Option Nat) : Proxy :=
  if n ≠ 0 then .seq n else
    match ticket with
    | none => .seq n
    | some k => .ticket k

def check (s : Counter) (allowed : Bool) (n : Nat) (ticket : Option Nat) : Bool :=
  match decode n ticket with
  | .seq x => ticket.isNone && eligible s allowed (.seq x)
  | .ticket k => eligible s allowed (.ticket k)

theorem check_iff (s : Counter) (allowed : Bool) (n : Nat) (ticket : Option Nat) :
    check s allowed n ticket = true ↔
    (ticket = none ∧ n = s.next) ∨
    (n = 0 ∧ ∃ k, ticket = some k ∧ k < s.next ∧ s.live k = true ∧ allowed = true) := by
  cases ticket <;> by_cases hn : n = 0 <;>
    simp [check, decode, eligible, hn, and_assoc]

theorem check_eligible {s : Counter} {allowed : Bool} {n : Nat} {ticket : Option Nat}
    (h : check s allowed n ticket = true) : eligible s allowed (decode n ticket) = true := by
  unfold check at h
  cases hx : decode n ticket <;> simp [hx] at h <;> simp_all

/-- After consumption, before allocating any requested tickets. -/
def first (s : Counter) : Proxy → Nat
  | .seq n => n + 1
  | .ticket _ => s.next

def retained (s : Counter) (p : Proxy) (k : Nat) : Bool :=
  match p with
  | .seq _ => s.live k
  | .ticket n => s.live k && k != n

def advance (s : Counter) (p : Proxy) (count : Nat) : Counter :=
  let start := first s p
  ⟨start + count, fun k =>
    retained s p k || (start ≤ k && k < start + count)⟩

/-- Unsigned arithmetic on the account sequence, each ticket ID in the
    creation loop, and the final sequence. Count zero means no issuance. -/
def advance32 (s : Counter) (p : Proxy) (count : Nat) : Counter :=
  let start := first s p % 2^32
  ⟨(start + count) % 2^32, fun k =>
    retained s p k || (List.range count).any (fun i => k == (start + i) % 2^32)⟩

def Fits (s : Counter) (p : Proxy) (count : Nat) : Prop :=
  first s p + count < 2^32

theorem advance32_eq (s : Counter) (p : Proxy) (count : Nat) (h : Fits s p count) :
    advance32 s p count = advance s p count := by
  unfold Fits at h
  unfold advance32 advance
  rw [Nat.mod_eq_of_lt (show first s p < 2^32 by omega)]
  simp only [Nat.mod_eq_of_lt h, Counter.mk.injEq, true_and]
  funext k
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hk⟩
    rw [Nat.mod_eq_of_lt (show first s p + i < 2^32 by omega)] at hk
    omega
  · rintro ⟨lo, hi⟩
    refine ⟨k - first s p, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

def WellFormed (s : Counter) := ∀ k, s.live k = true → k < s.next

def Spent (s : Counter) (k : Nat) := k < s.next ∧ s.live k = false

theorem first_mono {s : Counter} {p : Proxy} {allowed : Bool}
    (hp : eligible s allowed p = true) :
    s.next ≤ first s p ∧ p.number < first s p := by
  cases p <;> simp [first, eligible, Proxy.number] at hp ⊢ <;> omega

theorem wellFormed_after {s : Counter} {p : Proxy} {allowed : Bool} {count : Nat}
    (hs : WellFormed s) (hp : eligible s allowed p = true) (hfit : Fits s p count) :
    WellFormed (advance32 s p count) := by
  rw [advance32_eq _ _ _ hfit]
  intro k hk
  have hmono := (first_mono hp).1
  simp [advance] at hk ⊢
  rcases hk with old | fresh
  · have live : s.live k = true := by
      cases p <;> simp [retained] at old <;> simp_all
    have := hs k live
    omega
  · exact fresh.2

theorem spent_after {s : Counter} {p : Proxy} {allowed : Bool} {count : Nat}
    (hs : WellFormed s) (hp : eligible s allowed p = true) (hfit : Fits s p count) :
    Spent (advance32 s p count) p.number := by
  rw [advance32_eq _ _ _ hfit]
  have lt := (first_mono hp).2
  have del : retained s p p.number = false := by
    cases p with
    | seq n =>
      have eq : n = s.next := by simpa [eligible] using hp
      have h := hs n
      simp [retained, Proxy.number, show s.live n = false by
        cases e : s.live n <;> simp_all]
    | ticket n => simp [retained, Proxy.number]
  simp [Spent, advance, del, Nat.not_le_of_lt lt]
  omega

theorem spent_stays {s : Counter} {p : Proxy} {allowed : Bool} {count k : Nat}
    (hk : Spent s k) (hp : eligible s allowed p = true) (hfit : Fits s p count) :
    Spent (advance32 s p count) k := by
  rw [advance32_eq _ _ _ hfit]
  have lt := Nat.lt_of_lt_of_le hk.1 (first_mono hp).1
  have del : retained s p k = false := by cases p <;> simp [retained, hk.2]
  simp [Spent, advance, del, Nat.not_le_of_lt lt]
  omega

theorem spent_ineligible {s : Counter} {p : Proxy} {allowed : Bool}
    (hk : Spent s p.number) : eligible s allowed p = false := by
  cases p <;> simp [Spent, Proxy.number, eligible] at hk ⊢ <;> simp [hk.2, Nat.ne_of_lt hk.1]

/-- Histories of committed effects for one account. The ID in the trace
    deliberately forgets whether consumption used Sequence or TicketSequence.
    Admission, rollback and count limits beyond these gates are abstracted. -/
inductive Trace : Counter → List Nat → Counter → Prop
  | done (s : Counter) : Trace s [] s
  | commit {s t : Counter} {ids : List Nat} {n : Nat} {ticket : Option Nat}
      {allowed : Bool} {count : Nat}
      (ok : check s allowed n ticket = true)
      (fits : Fits s (decode n ticket) count)
      (tail : Trace (advance32 s (decode n ticket) count) ids t) :
      Trace s ((decode n ticket).number :: ids) t

theorem trace_spent {s t : Counter} {ids : List Nat} (run : Trace s ids t)
    (k : Nat) (hk : Spent s k) : k ∉ ids ∧ Spent t k := by
  induction run with
  | done s => exact ⟨List.not_mem_nil, hk⟩
  | @commit s t ids n ticket allowed count ok fits tail ih =>
    have hp := check_eligible ok
    obtain ⟨absent, remains⟩ := ih (spent_stays hk hp fits)
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with heq | h
      · rw [heq] at hk
        have bad := spent_ineligible (allowed := allowed) hk
        rw [hp] at bad
        contradiction
      · exact absent h
    · exact remains

/-- Arbitrarily many interleaved sequence and ticket consumptions, including
    ticket issuance paid for with a ticket, cannot repeat a numeric ID. -/
theorem trace_no_replay {s t : Counter} {ids : List Nat} (run : Trace s ids t)
    (hs : WellFormed s) :
    ids.Nodup ∧ WellFormed t ∧ ∀ k ∈ ids, Spent t k := by
  induction run with
  | done s => simp [hs]
  | @commit s t ids n ticket allowed count ok fits tail ih =>
    have hp := check_eligible ok
    have hspent := spent_after hs hp fits
    obtain ⟨absent, remains⟩ := trace_spent tail _ hspent
    obtain ⟨nd, ht, all⟩ := ih (wellFormed_after hs hp fits)
    exact ⟨List.nodup_cons.mpr ⟨absent, nd⟩, ht,
      List.forall_mem_cons.mpr ⟨remains, all⟩⟩

theorem trace_rejects_old_ids {s t : Counter} {ids : List Nat} (run : Trace s ids t)
    (hs : WellFormed s) (n : Nat) (ticket : Option Nat) (allowed : Bool)
    (used : (decode n ticket).number ∈ ids) :
    check t allowed n ticket = false := by
  have hk := (trace_no_replay run hs).2.2 _ used
  have bad := spent_ineligible (allowed := allowed) hk
  cases result : check t allowed n ticket with
  | false => rfl
  | true => rw [check_eligible result] at bad; contradiction

/-- Count arithmetic used in TicketCreate preclaim, independently of live keys. -/
theorem ticket_count_exact (old added consumed : Nat)
    (oldCap : old ≤ 250) (lo : 1 ≤ added) (hi : added ≤ 250) (one : consumed ≤ 1) :
    ((BitVec.ofNat 32 old + BitVec.ofNat 32 added) - BitVec.ofNat 32 consumed).toNat =
      old + added - consumed := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- Positive control with a skipped entry, a phantom signer and a regular key. -/
example : approve32 100 5
    (fun x => if x = 7 then some ⟨true, some 8⟩ else none)
    [⟨1, 2⟩, ⟨4, 9⟩, ⟨7, 3⟩] [⟨1, 1, true⟩, ⟨7, 8, true⟩] = true := by decide

example : approve32 100 4 (fun _ => none)
    [⟨1, 2⟩] [⟨1, 1, true⟩, ⟨1, 1, true⟩] = false := by decide

/-- Sequence 10 creates tickets 11 and 12. Ticket 12 creates ticket 13,
    which is spent before 11. The account then consumes sequence 14. -/
example : ∃ t, Trace ⟨10, fun _ => false⟩ [10, 12, 13, 11, 14] t := by
  exact ⟨_, .commit (n := 10) (ticket := none) (allowed := true) (count := 2)
    (by decide) (by unfold Fits; decide) (
  .commit (n := 0) (ticket := some 12) (allowed := true) (count := 1)
    (by decide) (by unfold Fits; decide) (
  .commit (n := 0) (ticket := some 13) (allowed := true) (count := 0)
    (by decide) (by unfold Fits; decide) (
  .commit (n := 0) (ticket := some 11) (allowed := true) (count := 0)
    (by decide) (by unfold Fits; decide) (
  .commit (n := 14) (ticket := none) (allowed := true) (count := 0)
    (by decide) (by unfold Fits; decide) (.done _)))))⟩

#print axioms single_iff
#print axioms keyOK_iff
#print axioms no_duplicate_weight
#print axioms walk_iff
#print axioms sum_exact
#print axioms walk32_iff
#print axioms approve32_iff
#print axioms check_iff
#print axioms advance32_eq
#print axioms trace_no_replay
#print axioms trace_rejects_old_ids
#print axioms ticket_count_exact

end XRPL.Authorization
