import CommonFlight
import CommonStages

/-! Batch base fee on nonnegative amount observations. -/
namespace XRPL.BatchCosts
open CommonFlight (Sig)
open CommonStages (ite_eq_iff)
abbrev limit : Nat := 2^63-1

def count (s : Sig) := if s.signature.isSome then 1 else (s.signers.getD []).length

def charge (fee : Nat) (outer : Nat) (inner : List (Option Nat)) (signers : List Sig) :=
  fee + outer + (inner.filterMap id).sum + (signers.map count).sum * fee

def addFees : List (Option Nat) → Nat → Option Nat
  | [], total => some total
  | none :: _, _ => none
  | some fee :: xs, total =>
    if total + fee > limit then none else addFees xs (total+fee)

def total (fee outer : Nat) (inner : List (Option Nat)) (ss : List Sig) : Option Nat := do
  if outer + fee > limit then none else
  let tx ← addFees inner 0
  if ss.length > 24 || ss.any (fun s => decide (count s > 32)) then none else
  let n := (ss.map count).sum
  if n > 0 ∧ fee > limit / n then none else
  let extra := n * fee
  if extra + tx > limit then none else
  if tx + extra + (fee + outer) > limit then none else
  some (tx + extra + (fee + outer))

def quote (fee outer : Nat) (inner : List (Option Nat)) (ss : List Sig) :=
  (total fee outer inner ss).getD fee

def preclaim (fee outer : Nat) (inner : List (Option Nat)) (ss : List Sig) : Int :=
  if (total fee outer inner ss).isSome then 0 else 136

structure Enough (fee outer : Nat) (inner : List (Option Nat)) (ss : List Sig) : Prop where
  valid : none ∉ inner
  size : ss.length ≤ 24
  counts : ∀ s ∈ ss, count s ≤ 32
  fit : charge fee outer inner ss ≤ limit

variable {inner : List (Option Nat)} {ss : List Sig} {fee outer n acc : Nat}

theorem add_iff (ok : acc ≤ limit) : addFees inner acc = some n ↔
    none ∉ inner ∧ acc + (inner.filterMap id).sum ≤ limit ∧ n = acc + (inner.filterMap id).sum := by
  induction inner generalizing acc with
  | nil => simp [addFees,ok,eq_comm]
  | cons opt inner ih =>
    cases opt with
    | none => simp [addFees]
    | some val =>
      by_cases enough : acc + val ≤ limit
      · simp [addFees,Nat.not_lt.mpr enough,ih enough,← Nat.add_assoc]
      simp [addFees,Nat.lt_of_not_ge enough]
      unfold limit at enough
      omega

theorem dimensions (ss : List Sig) (size : ss.length ≤ 24) (ok : ∀ s ∈ ss, count s ≤ 32) :
    (ss.map count).sum ≤ 768 := by
  have bound (l : List Sig) (fits : ∀ s ∈ l, count s ≤ 32) : (l.map count).sum ≤ l.length * 32 := by
    induction l with
    | nil => simp
    | cons head tail ih =>
      rw [List.forall_mem_cons] at fits
      simp
      have := ih fits.2
      omega
  have := bound ss ok
  omega

theorem division (n fee : Nat) : ¬(n > 0 ∧ fee > limit / n) ↔ n*fee ≤ limit := by
  cases n with
  | zero => simp
  | succ n => simp [Nat.le_div_iff_mul_le (Nat.succ_pos n),Nat.mul_comm]

theorem total_iff :
    total fee outer inner ss = some n ↔ Enough fee outer inner ss ∧ n = charge fee outer inner ss := by
  constructor
  · intro hit
    unfold total at hit
    split at hit
    · contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some] at hit
    obtain ⟨a,g,ok⟩ := hit
    obtain ⟨valid,_,rfl⟩ := (add_iff (by decide : 0 ≤ limit)).mp g
    split at ok
    · contradiction
    rename_i widths
    simp at widths
    try dsimp only at ok
    split at ok
    · contradiction
    try dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    exact ⟨⟨valid,widths.1,widths.2,by unfold charge; omega⟩,by unfold charge; omega⟩
  rintro ⟨h,rfl⟩
  have bound := h.fit
  unfold charge at bound
  have pass : addFees inner 0 = some (0 + (inner.filterMap id).sum) :=
    (add_iff (by decide)).mpr ⟨h.valid,by omega,rfl⟩
  have enough := (division (ss.map count).sum fee).mpr (by omega)
  have dims : ¬(ss.length > 24 || ss.any (fun s => decide (count s > 32))) = true := by
    simp [h.size,h.counts]
    exact h.counts
  simp only [total,if_neg (show ¬outer+fee > limit by omega),pass,Option.bind_eq_bind,Option.some_bind,
    if_neg dims,if_neg enough]
  unfold charge
  split <;> try omega
  split <;> try omega
  congr 1
  omega

theorem possible : (total fee outer inner ss).isSome = true ↔ Enough fee outer inner ss := by
  rw [Option.isSome_iff_exists]
  simp only [total_iff]
  exact ⟨fun ⟨_,ok,_⟩ => ok,fun ok => ⟨_,ok,rfl⟩⟩

theorem success : preclaim fee outer inner ss = 0 ↔ Enough fee outer inner ss := by
  simp [preclaim,possible,ite_eq_iff]

theorem exact_quote (ok : Enough fee outer inner ss) :
    quote fee outer inner ss = charge fee outer inner ss := by
  rw [quote,total_iff.mpr ⟨ok,rfl⟩]
  rfl

theorem fallback (bad : ¬Enough fee outer inner ss) :
    quote fee outer inner ss = fee ∧ preclaim fee outer inner ss = 136 := by
  have none : total fee outer inner ss = Option.none := by
    cases h : total fee outer inner ss with
    | none => rfl
    | some e => exact (bad (total_iff.mp h).1).elim
  simp [preclaim,quote,none]

theorem limits :
    total 1 1 [some (limit-2)] [] = some limit ∧
    total 1 1 [some (limit-1)] [] = none ∧
    quote 1 1 [some (limit-1)] [] = 1 ∧
    preclaim 1 1 [some (limit-1)] [] = 136 := by decide

end XRPL.BatchCosts
