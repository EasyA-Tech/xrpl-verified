import StrandSelectLimit
import StrandSelectFold

/-! QualityFunction.cpp projections. Arithmetic operators are observations
of normally returning Number operations, with separate upward rounding. -/
namespace XRPL.StrandSelectCurve
open StrandSelectLimit (Curve Target convert limitOut)

structure Math (α : Type) where
  zero : α
  one : α
  neg : α → α
  add : α → α → α
  mul : α → α → α
  div : α → α → α
  upDiv : α → α → α
  upSub : α → α → α
  le : α → α → Bool
  isZero : α → Bool
  rate : Nat → α
  fee : Nat → α

structure Conversion (α : Type) where
  rounded : α → Nat
  downward : α → Nat
  number : Nat → α
  within : Nat → Nat → Bool

structure Line (α : Type) where
  slope : α
  intercept : α
  quality : Option Nat

variable {α : Type}

/-- Absence here represents a rejected constructor. -/
def clob (m : Math α) (q : Nat) : Option (Line α) :=
  if m.le (m.rate q) m.zero then none
  else some ⟨m.zero,m.div m.one (m.rate q),some q⟩

def amm (m : Math α) (input output : α) (fee : Nat) : Option (Line α) :=
  if m.le input m.zero || m.le output m.zero then none
  else some ⟨m.div (m.neg (m.fee fee)) input,m.div (m.mul output (m.fee fee)) input,none⟩

def combine (m : Math α) (p q : Line α) : Line α :=
  let next := m.add p.slope (m.mul p.intercept q.slope)
  ⟨next,m.mul p.intercept q.intercept,if m.isZero next then p.quality else none⟩

def target (m : Math α) (p : Line α) (q : Nat) :=
  m.upDiv (m.upSub (m.upDiv m.one (m.rate q)) p.intercept) p.slope

def out (m : Math α) (p : Line α) (q : Nat) : Option α :=
  if m.isZero p.slope || m.isZero (m.rate q) then none
  else if m.le (target m p q) m.zero then none else some (target m p q)

def satisfies (m : Math α) (p : Line α) (q : Nat) (x : α) : Bool :=
  !m.isZero (m.rate q) &&
    m.le (m.div m.one (m.rate q)) (m.add (m.mul p.slope x) p.intercept)

def observe (m : Math α) (c : Conversion α) (p : Line α) (q : Nat) (x : α) : Target :=
  let n := c.rounded x
  ⟨n,c.downward x,!m.le (c.number n) x,satisfies m p q (c.number n)⟩

def project (m : Math α) (c : Conversion α) (p : Line α) : Curve :=
  ⟨p.quality.isSome,fun q => (out m p q).map (observe m c p q),c.within⟩

def composed (m : Math α) (c : Conversion α) (xs : List (StrandSelectFold.Step (Line α))) :
    Option Curve := (StrandSelectFold.curve (combine m) xs).map (project m c)

variable {m : Math α} {c : Conversion α} {p r : Line α} {x y : α} {q fee : Nat}

theorem clob_iff : clob m q = some p ↔ m.le (m.rate q) m.zero = false ∧
    p = ⟨m.zero,m.div m.one (m.rate q),some q⟩ := by
  cases h : m.le (m.rate q) m.zero <;> simp [clob,h,eq_comm]

theorem amm_iff : amm m x y fee = some p ↔ m.le x m.zero = false ∧ m.le y m.zero = false ∧
    p = ⟨m.div (m.neg (m.fee fee)) x,m.div (m.mul y (m.fee fee)) x,none⟩ := by
  cases h : m.le x m.zero <;> cases k : m.le y m.zero <;> simp [amm,h,k,eq_comm]

theorem remains_constant :
    (combine m p r).quality = some q ↔
    m.isZero (m.add p.slope (m.mul p.intercept r.slope)) = true ∧ p.quality = some q := by
  unfold combine
  simp only
  split <;> simp_all

theorem stays_variable (off : p.quality = none) (xs : List (Line α)) :
    (xs.foldl (combine m) p).quality = none := by
  induction xs generalizing p with
  | nil => exact off
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    simp [combine,off]

theorem out_iff : out m p q = some x ↔
    m.isZero p.slope = false ∧ m.isZero (m.rate q) = false ∧
    m.le (target m p q) m.zero = false ∧ target m p q = x := by
  cases a : m.isZero p.slope <;> cases b : m.isZero (m.rate q) <;>
    cases d : m.le (target m p q) m.zero <;> simp [out,a,b,d]

theorem meets (hit : out m p q = some x) :
    (observe m c p q x).meets = true ↔ m.le (m.div m.one (m.rate q))
      (m.add (m.mul p.slope (c.number (c.rounded x))) p.intercept) = true := by
  simp [observe,satisfies,(out_iff.mp hit).2.1]

theorem choose_down (hit : out m p q = some x)
    (above : m.le (c.number (c.rounded x)) x = false)
    (miss : m.le (m.div m.one (m.rate q))
      (m.add (m.mul p.slope (c.number (c.rounded x))) p.intercept) = false) :
    convert true true (observe m c p q x) = c.downward x := by
  simp [convert,observe,above,satisfies,(out_iff.mp hit).2.1,miss]

theorem reduced_iff {v2 integral : Bool} {remaining : Nat} :
    limitOut v2 integral (some (project m c p)) remaining q < remaining ↔
      p.quality = none ∧ ∃ x, out m p q = some x ∧
        c.within (convert v2 integral (observe m c p q x)) remaining = false ∧
        convert v2 integral (observe m c p q x) < remaining := by
  rw [StrandSelectLimit.reduced_iff]
  cases h : out m p q <;> simp [project,h]

theorem all_steps {v2 integral : Bool} {remaining : Nat}
    {xs : List (StrandSelectFold.Step (Line α))}
    (change : limitOut v2 integral (composed m c xs) remaining q < remaining) :
    ∃ first rest d x, StrandSelectFold.read .issues xs = some (first :: rest,d) ∧
      (rest.foldl (combine m) first).quality = none ∧
      out m (rest.foldl (combine m) first) q = some x := by
  unfold composed at change
  cases h : StrandSelectFold.curve (combine m) xs with
  | none => simp [h,limitOut] at change
  | some line =>
    rw [h] at change
    change limitOut v2 integral (some (project m c line)) remaining q < remaining at change
    obtain ⟨first,rest,d,read,same⟩ := StrandSelectFold.curve_iff.mp h
    obtain ⟨dynamic,x,hit,_⟩ := reduced_iff.mp change
    exact ⟨first,rest,d,x,read,by rw [same,dynamic],by rw [same,hit]⟩

end XRPL.StrandSelectCurve
