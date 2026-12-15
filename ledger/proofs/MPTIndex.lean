import SHAHalf
import FreezePolicy

/-! ValidMPTTransfer. Finite support, last write per side of each
    (issuance,account), and the two authorization caches. -/
namespace XRPL.MPTIndex
open SHAMap (Key Hash Blob)
open SHAHalf (octets)
open FreezeLines (ID)
open InvariantCleanup (Event source target)
open TreeUpdate (sameKey sameKey_iff)

abbrev Issue := BitVec 192
abbrev Quantity := BitVec 64
abbrev Pair := Issue × ID

def issueInput (j : Issue) : Blob := octets 2 126 ++ octets 24 j.toNat
def holderInput (k : Key) (a : ID) : Blob := octets 2 116 ++ List.ofFn k ++ octets 20 a.toNat
def index (h : Hash) (j : Issue) (a : ID) : Key := h (holderInput (h (issueInput j)) a)

theorem lengths (j : Issue) (k : Key) (a : ID) :
    (issueInput j).length = 26 ∧ (holderInput k a).length = 54 := by
  simp [issueInput,holderInput,SHAHalf.octets_length]

structure Token where
  id : Issue := 0
  owner : ID := 0
  value : Quantity := 0
  authorized : Bool := false

structure Fields where
  prior : Token := {}
  post : Token := {}
  account : ID := 0
  pseudo : Bool := false

abbrev Row := Key × Event × Fields

def before (e : Row) := source e.2.1 == some 127
def after (e : Row) := target e.2.1 == 127
def removed (e : Row) := e.2.1.edit.deleted && before e

def old (e : Row) : Option Pair :=
  if before e then some (e.2.2.prior.id,e.2.2.prior.owner) else none

/-- Deletion does not suppress the after object in this visitor. -/
def new (e : Row) : Option Pair :=
  if after e then some (e.2.2.post.id,e.2.2.post.owner) else none

def last {α : Type} (f : Row → Option α) (rs : List Row) : Option α :=
  rs.foldl (fun a e => (f e).or a) none

theorem update {α : Type} (f : Row → Option α) (xs : List Row) (e : Row) :
    last f (xs ++ [e]) = (f e).or (last f xs) := by simp [last]

theorem forget {α : Type} {f : Row → Option α} {v : α} {e : Row} (xs : List Row)
    (w : f e = some v) {ys : List Row} (tail : ∀ z ∈ ys, f z = none) :
    last f (xs ++ e :: ys) = some v := by
  have stay (l : List Row) (a : Option α) (h : ∀ z ∈ l, f z = none) :
      l.foldl (fun t z => (f z).or t) a = a := by
    induction l with
    | nil => rfl
    | cons k l rest =>
      rw [List.foldl_cons,h k (by simp)]
      exact rest (fun z m => h z (by simp [m]))
  rw [last,List.foldl_append,List.foldl_cons,w,stay _ _ tail]
  rfl

theorem absent {α : Type} {f : Row → Option α} {rs : List Row} :
    last f rs = none ↔ ∀ z ∈ rs, f z = none := by
  have aux (a : Option α) :
      rs.foldl (fun t e => (f e).or t) a = none ↔ a = none ∧ ∀ z ∈ rs, f z = none := by
    induction rs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      cases h : f x <;> simp [h]
  simpa only [true_and,eq_self] using aux none

def hist (p : Pair) (e : Row) :=
  if old e == some p then some e.2.2.prior.value else none
def final (p : Pair) (e : Row) :=
  if new e == some p then some e.2.2.post.value else none

def deleted (k : Key) (e : Row) :=
  if removed e && sameKey e.1 k then some e.2.2.prior.authorized else none
def cached (a : ID) (e : Row) :=
  if source e.2.1 == some 97 && e.2.2.account == a then some e.2.2.pseudo else none

structure Value where
  prior : Option Quantity
  post : Option Quantity

def amounts (rs : List Row) (p : Pair) : Value := ⟨last (hist p) rs,last (final p) rs⟩

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

theorem mem_unique {α : Type} [DecidableEq α] {a : α} {xs : List α} :
    a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp only [unique,h,if_true,ih,List.mem_cons]
      exact ⟨Or.inr,fun m => m.elim (fun e => e.symm ▸ h) id⟩
    simp [unique,h,ih]

theorem nodup {α : Type} [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases h : y ∈ ys <;> simp [unique,h,ih,mem_unique]

def pairs (rs : List Row) := rs.filterMap old ++ rs.filterMap new
def issues (rs : List Row) := unique ((pairs rs).map Prod.fst)
def accounts (rs : List Row) (j : Issue) :=
  unique (((pairs rs).filter fun p => p.1 == j).map Prod.snd)

theorem accounts_iff {a : ID} {j : Issue} {rs : List Row} :
    a ∈ accounts rs j ↔ (j,a) ∈ pairs rs := by
  simp [accounts,mem_unique]

theorem present {a : ID} {j : Issue} {rs : List Row} :
    a ∈ accounts rs j ↔ ∃ e ∈ rs, old e = some (j,a) ∨ new e = some (j,a) := by
  rw [accounts_iff,pairs,List.mem_append,List.mem_filterMap,List.mem_filterMap]
  constructor
  · rintro (⟨e,h,v⟩|⟨e,h,v⟩)
    · exact ⟨e,h,.inl v⟩
    exact ⟨e,h,.inr v⟩
  rintro ⟨e,h,v|v⟩
  · exact .inl ⟨e,h,v⟩
  exact .inr ⟨e,h,v⟩

theorem included {j : Issue} {rs : List Row} :
    j ∈ issues rs ↔ ∃ a, a ∈ accounts rs j := by
  simp [issues,mem_unique,accounts_iff]

theorem absent_deleted {k : Key} {rs : List Row} :
    last (deleted k) rs = none ↔ ∀ e ∈ rs, removed e = true → e.1 ≠ k := by
  rw [absent]
  simp [deleted,sameKey_iff]

theorem empty_deleted {rs : List Row} :
    rs.any removed = false ↔ ∀ k, last (deleted k) rs = none := by
  simp only [List.any_eq_false,absent_deleted]
  constructor
  · intro h k e m d
    simp [h e m] at d
  intro h e m
  cases d : removed e
  · decide
  exact (h e.1 e m d rfl).elim

end XRPL.MPTIndex
