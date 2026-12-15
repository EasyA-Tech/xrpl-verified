import Std

/-! AccountDelete owner directory, for the finite entry traces returned
    by the read and mutation iterators. -/
namespace XRPL.DeleteDirectory

inductive Handler where
  | offer | signers | ticket | preauth | nftOffer | did | oracle | credential | delegate
  deriving DecidableEq, Repr

def handler (kind : BitVec 16) : Option Handler :=
  match kind.toNat with
  | 0x006f => some .offer
  | 0x0053 => some .signers
  | 0x0054 => some .ticket
  | 0x0070 => some .preauth
  | 0x0037 => some .nftOffer
  | 0x0049 => some .did
  | 0x0080 => some .oracle
  | 0x0081 => some .credential
  | 0x0083 => some .delegate
  | _ => none

theorem handler_iff (kind : BitVec 16) : (handler kind).isSome = true ↔
    kind.toNat ∈ [0x37,0x49,0x53,0x54,0x6f,0x70,0x80,0x81,0x83] := by
  unfold handler
  split <;> simp_all

structure Entry where
  key : BitVec 256
  kind : Option (BitVec 16)
  -- Return value of the associated object-specific deleter, if called.
  deletion : Int := 0
  -- The mutable iterator's index after retrieval, before rewinding.
  index : Nat := 1
  deriving Repr

def classify (e : Entry) : Int :=
  match e.kind with
  | none => -195
  | some k => if (handler k).isNone then 151 else 0

def Removable (e : Entry) : Prop := ∃ k h, e.kind = some k ∧ handler k = some h

theorem classify_iff (e : Entry) : classify e = 0 ↔ Removable e := by
  cases he : e.kind with
  | none => simp [classify,he,Removable]
  | some k => cases hh : handler k <;> simp [classify,he,hh,Removable]

def scan : Nat → List Entry → Int
  | _, [] => 0
  | n, e :: es =>
    if classify e ≠ 0 then classify e
    else if n + 1 > 1000 then -181 else scan (n + 1) es

def Eligible (es : List Entry) : Prop :=
  (∀ e ∈ es, Removable e) ∧ es.length ≤ 1000

theorem scan_iff (n : Nat) (es : List Entry) (small : n ≤ 1000) :
    scan n es = 0 ↔ (∀ e ∈ es, Removable e) ∧ n + es.length ≤ 1000 := by
  induction es generalizing n with
  | nil => simp [scan,small]
  | cons e es ih =>
    rw [scan,List.forall_mem_cons,List.length_cons,← classify_iff]
    by_cases h : classify e = 0
    · by_cases room : n + 1 ≤ 1000
      · simp [h, Nat.not_lt.mpr room,ih _ room, Nat.add_right_comm n 1]
        omega
      · have large : 1000 < n + 1 := by omega
        have too : 1000 < n + (es.length + 1) := by omega
        simp [h,large,Nat.not_le.mpr too]
    · simp [h]

theorem eligible_iff (es : List Entry) : scan 0 es = 0 ↔ Eligible es := by
  simpa [Eligible] using scan_iff 0 es (by decide)

theorem prefix_scan (xs ys : List Entry) (n : Nat)
    (ok : ∀ e ∈ xs, Removable e) (small : n + xs.length ≤ 1000) :
    scan n (xs ++ ys) = scan (n + xs.length) ys := by
  induction xs generalizing n with
  | nil => simp
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [List.cons_append,scan,if_neg (fun ne => ne ((classify_iff e).mpr head))]
    rw [List.length_cons] at small ⊢
    rw [if_neg (by omega),ih _ tail (by omega),show n + 1 + es.length = n + (es.length + 1) by omega]

theorem at_limit (xs ys : List Entry) (e : Entry) (ok : ∀ x ∈ xs, Removable x)
    (size : xs.length = 1000) : scan 0 (xs ++ e :: ys) =
      if classify e ≠ 0 then classify e else -181 := by
  rw [prefix_scan _ _ _ ok (by omega),size,scan]
  simp

def clean : List Entry → Int
  | [] => 0
  | e :: es =>
    if classify e ≠ 0 then classify e
    else if e.deletion ≠ 0 then e.deletion
    else if e.index = 0 then -195 else clean es

def Erasable (e : Entry) : Prop := Removable e ∧ e.deletion = 0 ∧ 0 < e.index

theorem clean_iff (es : List Entry) : clean es = 0 ↔ ∀ e ∈ es, Erasable e := by
  induction es with
  | nil => simp [clean]
  | cons e es ih =>
    rw [clean,List.forall_mem_cons]
    unfold Erasable at *
    rw [← classify_iff]
    by_cases a : classify e = 0
    · by_cases b : e.deletion = 0
      · by_cases c : e.index = 0 <;> simp [a,b,c,ih,Nat.pos_iff_ne_zero]
      · simp [a,b]
    · simp [a]

def Observed (before after : List Entry) : Prop :=
  ∀ e ∈ after, ∃ x ∈ before, x.key = e.key ∧ x.kind = e.kind

theorem clean_after_scan {before after : List Entry}
    (claim : scan 0 before = 0) (obs : Observed before after) :
    clean after = 0 ↔ ∀ e ∈ after, e.deletion = 0 ∧ 0 < e.index := by
  rw [clean_iff]
  constructor
  · exact fun ok e he => (ok e he).2
  intro ok e he
  obtain ⟨x,mem,_,kind⟩ := obs e he
  obtain ⟨k,h,hk,hh⟩ := ((eligible_iff _).mp claim).1 x mem
  exact ⟨⟨k,h,kind.symm.trans hk,hh⟩,ok e he⟩

/-- Project the final exists(), root peek/type/index validation, empty indexes,
    chain links and (only when needed) last page peek/emptiness. -/
structure Root where
  valid : Bool
  count : Nat
  prev : BitVec 64
  next : BitVec 64
  last : Option Nat

inductive Finish where
  | removed | retained | obligations | broken
  deriving DecidableEq, Repr

def finish : Option Root → Finish
  | none => .removed
  | some p =>
    if !p.valid || p.count ≠ 0 then .obligations
    else if p.next = 0 ∧ p.prev ≠ 0 then .broken
    else if p.prev = 0 ∧ p.next ≠ 0 then .broken
    else if p.next = p.prev ∧ p.next ≠ 0 then
      match p.last with
      | none => .broken
      | some n => if n ≠ 0 then .obligations else .removed
    else if p.next = 0 ∧ p.prev = 0 then .removed else .retained

def Finishable (p : Root) : Prop :=
  p.valid = true ∧ p.count = 0 ∧
    ((p.next = 0 ∧ p.prev = 0) ∨ (p.next ≠ 0 ∧ p.prev ≠ 0 ∧
      (p.next = p.prev → p.last = some 0)))

theorem finish_iff (p : Root) :
    (finish (some p) = .removed ∨ finish (some p) = .retained) ↔ Finishable p := by
  unfold Finishable
  rw [finish]
  by_cases v : p.valid = true <;> by_cases c : p.count = 0 <;> simp [v,c]
  by_cases n : p.next = 0#64 <;> by_cases b : p.prev = 0#64 <;> simp [n,b]
  by_cases eq : p.next = p.prev
  · cases last : p.last <;> simp [eq,last,b] <;> split <;> simp_all
  simp [eq]

theorem retained_iff (p : Root) :
    finish (some p) = .retained ↔
    p.valid = true ∧ p.count = 0 ∧ p.next ≠ 0 ∧ p.prev ≠ 0 ∧ p.next ≠ p.prev := by
  rw [finish]
  by_cases v : p.valid = true <;> by_cases c : p.count = 0 <;> simp [v,c]
  by_cases n : p.next = 0#64 <;> by_cases b : p.prev = 0#64 <;> simp [n,b]
  by_cases eq : p.next = p.prev
  · cases last : p.last <;> simp [eq,last,b] <;> split <;> simp
  simp [eq]

theorem removes_simple (p : Option Root) (simple : ∀ r, p = some r → r.prev = r.next)
    (ok : finish p = .removed ∨ finish p = .retained) : finish p = .removed := by
  rcases ok with good|bad
  · exact good
  cases p with
  | none => contradiction
  | some p => exact False.elim (((retained_iff p).mp bad).2.2.2.2 (simple p rfl).symm)

end XRPL.DeleteDirectory

