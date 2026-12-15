import MPTCipher

/-! Confidential balance collector. Each typed callback expands to
    independent observations keyed by the ID on that side of the entry. -/
namespace XRPL.MPTSecretScan
open MPTFacts
open MPTCipher (encrypted inconsistent modified stale)
open InvariantMPTBalance (Word top cap makeID)
open MPTIndex (Issue)
open Activation (Rules)

inductive Phase where
  | oldHolding | newHolding | oldIssuance | newIssuance
  deriving Repr, DecidableEq

inductive Metric where
  | publicValue | confidentialValue | outstanding
  deriving Repr, DecidableEq

inductive Flag where
  | deletedFunded | deletedCipher | malformed | inflated | altered | badVersion
  deriving Repr, DecidableEq

open Phase Metric Flag
abbrev Item := Phase × Row

def active (v : Row) : Phase → Bool
  | oldHolding => oldToken v
  | newHolding => newToken v
  | oldIssuance => oldIssue v
  | newIssuance => newIssue v

def phases : List Phase := [oldHolding,newHolding,oldIssuance,newIssuance]

def expand (v : Row) : List Item := ((phases.filter (active v)).map fun p => (p,v))
def items (rs : List Row) := rs.flatMap expand

def id (i : Item) : Issue :=
  match i.1 with
  | oldHolding => (prior i.2).side.issuanceID
  | newHolding => (post i.2).side.issuanceID
  | oldIssuance => makeID (prior i.2).side
  | newIssuance => makeID (post i.2).side

def debit (i : Item) := i.1 == oldHolding || i.1 == oldIssuance

def field (i : Item) (m : Metric) : Word :=
  match i.1,m with
  | oldHolding,publicValue => (prior i.2).side.amount
  | newHolding,publicValue => (post i.2).side.amount
  | oldIssuance,confidentialValue => held (old i.2).toIssuance
  | newIssuance,confidentialValue => held (new i.2).toIssuance
  | oldIssuance,outstanding => (prior i.2).side.outstanding
  | newIssuance,outstanding => (post i.2).side.outstanding
  | _,_ => 0

def warning (r : Rules) (i : Item) (f : Flag) : Bool :=
  let v := i.2
  match i.1,f with
  | oldHolding,deletedFunded => deleted v && !modern r && (prior v).side.amount != 0
  | oldHolding,deletedCipher => deleted v && encrypted (old v).cipher
  | newHolding,malformed => inconsistent (new v).cipher
  | newHolding,altered => modified v
  | newHolding,badVersion => stale v
  | newIssuance,inflated => decide ((post v).side.outstanding < held (new v).toIssuance)
  | _,_ => false

def issue (i : Item) : Option Issuance :=
  if i.1 == newIssuance then some (new i.2).toIssuance else none

def clamp (w : Word) : Int := (if w ≤ top then w else top).toInt

structure Change where
  amount : Metric → Int := fun _ => 0
  flags : Flag → Bool := fun _ => false
  issuance : Option Issuance := none

structure Cursor where
  touched : List Issue := []
  entry : Issue → Change := fun _ => {}

def step (r : Rules) (d : Change) (i : Item) : Change :=
  {amount := fun m => if debit i then d.amount m - clamp (field i m)
                        else d.amount m + clamp (field i m)
   flags := fun f => d.flags f || warning r i f
   issuance := (issue i).or d.issuance}

def record (r : Rules) (s : Cursor) (i : Item) : Cursor :=
  ⟨id i :: s.touched,fun k => if id i == k then step r (s.entry k) i else s.entry k⟩

def scan (r : Rules) (xs : List Item) (s : Cursor := {}) := xs.foldl (record r) s

def piece (k : Issue) (m : Metric) (i : Item) : Int :=
  if id i == k then
    let n := clamp (field i m)
    if debit i then -n else n
  else 0

def net (k : Issue) (m : Metric) (xs : List Item) := (xs.map (piece k m)).sum
def alarm (r : Rules) (k : Issue) (f : Flag) (i : Item) := id i == k && warning r i f
def Recorded (r : Rules) (k : Issue) (xs : List Item) (f : Flag) :=
  ∃ i ∈ xs, id i = k ∧ warning r i f = true

def write (k : Issue) (i : Item) : Option Issuance :=
  if id i == k then issue i else none
def latest (k : Issue) (xs : List Item) (start : Option Issuance := none) :=
  xs.foldl (fun s i => (write k i).or s) start

variable {xs ys : List Item} {rs : List Row} {p : Phase} {v : Row}
  {k : Issue} {r : Rules} {m : Metric} {i : Item} {f : Flag}

theorem membership : (p,v) ∈ items rs ↔ v ∈ rs ∧ active v p = true := by
  have all (y : Phase) : y ∈ phases := by cases y <;> decide
  rw [items,List.mem_flatMap]
  simp only [expand,List.mem_map,List.mem_filter,all,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨z,h,a,e,rfl,rfl⟩; exact ⟨h,e⟩
  · rintro ⟨h,e⟩; exact ⟨v,h,p,e,rfl,rfl⟩

theorem clamped (w : Word) : clamp w = (min w.toNat cap : Nat) := by
  have eq : (if w ≤ top then w else top).toNat = min w.toNat cap := by
    by_cases h : w.toNat ≤ cap
    · have yes : w ≤ top := by rw [BitVec.le_def,InvariantMPTBalance.top_nat]; exact h
      rw [if_pos yes,Nat.min_eq_left h]
    · have yes : ¬ w ≤ top := by rw [BitVec.le_def,InvariantMPTBalance.top_nat]; exact h
      rw [if_neg yes,Nat.min_eq_right (by omega),InvariantMPTBalance.top_nat]
  have le : (if w ≤ top then w else top).toNat ≤ cap := by rw [eq]; exact Nat.min_le_right .. 
  rw [clamp,MPTArithmetic.signed _ le,eq]

theorem unclamped {w : Word} (bounded : w.toNat ≤ cap) : clamp w = w.toNat := by
  rw [clamped,Nat.min_eq_left bounded]

theorem clamp_range (w : Word) : 0 ≤ clamp w ∧ clamp w ≤ (cap : Int) := by
  rw [clamped]; omega

theorem net_nil (k : Issue) (m : Metric) : net k m [] = 0 := rfl

theorem net_cons (k : Issue) (m : Metric) (i : Item) (xs : List Item) :
    net k m (i :: xs) = piece k m i + net k m xs := by simp [net]

theorem net_append (k : Issue) (m : Metric) (xs ys : List Item) :
    net k m (xs ++ ys) = net k m xs + net k m ys := by
  induction xs with
  | nil => simp [net_nil]
  | cons i xs ih => rw [List.cons_append,net_cons,net_cons,ih,Int.add_assoc]

theorem stored (r : Rules) (s : Cursor) (i : Item) (k : Issue) :
    (record r s i).entry k =
    ⟨fun m => (s.entry k).amount m + piece k m i,
     fun f => (s.entry k).flags f || alarm r k f i,
     (write k i).or (s.entry k).issuance⟩ := by
  by_cases h : id i = k
  · cases b : debit i <;>
      simp [record,step,piece,alarm,write,h,b,Int.sub_eq_add_neg]
  · have b : (id i == k) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp h)
    simp [record,piece,alarm,write,h,b]

theorem scanned (r : Rules) (s : Cursor) (xs : List Item) (k : Issue) :
    (scan r xs s).entry k =
    ⟨fun m => (s.entry k).amount m + net k m xs,
     fun f => (s.entry k).flags f || xs.any (alarm r k f),
     latest k xs (s.entry k).issuance⟩ := by
  induction xs generalizing s with
  | nil => simp [scan,net_nil,latest]
  | cons i xs ih =>
    change (scan r xs (record r s i)).entry k = _
    rw [ih,stored]
    simp only [net_cons,latest,List.foldl_cons,List.any_cons,Int.add_assoc,Bool.or_assoc]

theorem scanned_zero (r : Rules) (xs : List Item) (k : Issue) :
    (scan r xs).entry k =
      ⟨fun m => net k m xs,fun f => xs.any (alarm r k f),latest k xs⟩ := by
  rw [scanned]; simp

theorem marked : ((scan r xs).entry k).flags f = true ↔ Recorded r k xs f := by
  rw [scanned_zero]; simp [alarm,Recorded]

theorem unchanged (s : Cursor) (absent : k ∉ (scan r xs s).touched) :
    (scan r xs s).entry k = s.entry k ∧ k ∉ s.touched := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,absent⟩
  | cons i xs ih =>
    obtain ⟨eq,no⟩ := ih (record r s i) absent
    simp only [record,List.mem_cons,not_or] at no
    exact ⟨eq.trans (by simp [record,Ne.symm no.1]),no.2⟩

theorem touched (r : Rules) (xs : List Item) (s : Cursor) :
    (scan r xs s).touched = (xs.map id).reverse ++ s.touched := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons i xs ih =>
    change (scan r xs (record r s i)).touched = _
    rw [ih]; simp [record]

theorem write_iff {a : Issuance} :
    write k i = some a ↔ id i = k ∧ i.1 = newIssuance ∧ (new i.2).toIssuance = a := by
  simp [write,issue]

theorem latest_none : latest k xs = none ↔ ∀ i ∈ xs, write k i = none := by
  have aux (initial : Option Issuance) :
      latest k xs initial = none ↔ initial = none ∧ ∀ i ∈ xs, write k i = none := by
    induction xs generalizing initial with
    | nil => simp [latest]
    | cons i xs ih =>
      change latest k xs ((write k i).or initial) = none ↔ _
      rw [ih]
      cases h : write k i <;> simp [h]
  simpa using aux none

theorem latest_value {a : Issuance} (this : write k i = some a)
    (no : ∀ j ∈ ys, write k j = none) : latest k (xs ++ i :: ys) = some a := by
  have rest (s : Option Issuance) : latest k ys s = s := by
    induction ys generalizing s with
    | nil => rfl
    | cons j js ih =>
      change latest k js ((write k j).or s) = _
      rw [no j List.mem_cons_self]
      exact ih (fun t m => no t (List.mem_cons_of_mem _ m)) s
  rw [latest,List.foldl_append,List.foldl_cons,this]
  exact rest (some a)

end XRPL.MPTSecretScan
