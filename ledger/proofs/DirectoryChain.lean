import OfferPages
import Activation

/-! Ordered chain starting at page zero. Empty non-root legacy pages and
    malformed links are outside the valid input profile. -/
namespace XRPL.DirectoryChain

inductive Dir where
  | owner (account : Nat)
  | book (directory : Nat)
  deriving DecidableEq, Repr

def Dir.ref (d : Dir) (p : Nat) : OfferCancel.Ref :=
  match d with
  | .owner a => .owner a p
  | .book b => .book b p

structure State where
  alive : Bool
  pages : List Nat
  indexes : Nat → List Nat

def empty : State := ⟨false,[],fun _ => []⟩

structure Valid (s : State) : Prop where
  absent : s.alive = false → s.pages = [] ∧ s.indexes 0 = []
  ordered : s.pages.Pairwise (· < ·)
  width : ∀ p ∈ s.pages, 0 < p ∧ p < 2^64
  present : ∀ p, p ≠ 0 → (p ∈ s.pages ↔ s.indexes p ≠ [])
  capacity : ∀ p, (s.indexes p).Nodup ∧ (s.indexes p).length ≤ 32

def Separate (s : State) := ∀ i p q, i ∈ s.indexes p → i ∈ s.indexes q → p = q

def front (xs : List Nat) := xs.head?.getD 0
def back (xs : List Nat) := xs.getLast?.getD 0
def after (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => if p = q then front qs else after p qs

def next (s : State) (p : Nat) := if p = 0 then front s.pages else after p s.pages
def previous (s : State) (p : Nat) := if p = 0 then back s.pages else after p s.pages.reverse

structure Page where
  prev : Nat
  next : Nat
  indexes : List Nat
  deriving DecidableEq, Repr

def read (s : State) (p : Nat) : Option Page :=
  if s.alive = true ∧ (p = 0 ∨ p ∈ s.pages) then
    some ⟨previous s p,next s p,s.indexes p⟩
  else none

def limit (fixed : Bool) : Nat := if fixed then 2^64 else 262144

def choose (fixed : Bool) (s : State) : Option Nat :=
  if !s.alive then some 0 else
  let last := back s.pages
  if (s.indexes last).length < 32 then some last else
  if last+1 < limit fixed then some (last+1) else none

def write (s : State) (p : Nat) (xs : List Nat) : Nat → List Nat :=
  fun q => if q = p then xs else s.indexes q

def insert (d : Dir) (s : State) (p i : Nat) : State :=
  ⟨true, if p = 0 ∨ p ∈ s.pages then s.pages else s.pages ++ [p],
   write s p (OfferPages.put (d.ref p) (s.indexes p) i)⟩

inductive Added where
  | full
  | duplicate
  | ok (page : Nat) (state : State)

def add (fixed : Bool) (d : Dir) (s : State) (i : Nat) : Added :=
  match choose fixed s with
  | none => .full
  | some p =>
    if i ∈ s.indexes p then .duplicate else .ok p (insert d s p i)

def cut (s : State) (p i : Nat) (keepRoot : Bool) : State :=
  let rest := (s.indexes p).erase i
  let pages := if rest.isEmpty then s.pages.erase p else s.pages
  let rows := write s p rest
  let alive := keepRoot || !pages.isEmpty || !(rows 0).isEmpty
  ⟨alive,pages,rows⟩

def remove (s : State) (p i : Nat) (keepRoot : Bool) : State × Bool :=
  if i ∈ s.indexes p then (cut s p i keepRoot,true) else (s,false)

/-- In the multiple-nonroot case the release returns true while retaining
    the root. The sole remaining non-root page here is nonempty. -/
def emptyDirDelete (s : State) : State × Bool :=
  if !s.alive || !(s.indexes 0).isEmpty then (s,false) else
  match s.pages with
  | [] => (empty,true)
  | [_] => (s,false)
  | _ :: _ :: _ => (s,true)

variable {s : State} {p q i : Nat}

theorem initial : Valid empty := by
  constructor <;> simp [empty]

theorem distinct (ok : Valid s) : s.pages.Nodup := ok.ordered.imp Nat.ne_of_lt

theorem positive (ok : Valid s) : 0 ∉ s.pages :=
  fun h => (Nat.lt_irrefl 0) (ok.width _ h).1

theorem alive (ok : Valid s) (mem : p ∈ s.pages) : s.alive = true := by
  cases h : s.alive with
  | true => rfl
  | false => rw [(ok.absent h).1] at mem; contradiction

theorem allocated (ok : Valid s) (hit : i ∈ s.indexes p) :
    s.alive = true ∧ (p = 0 ∨ p ∈ s.pages) := by
  by_cases root : p = 0
  · subst p
    refine ⟨?_,.inl rfl⟩
    cases h : s.alive with
    | true => rfl
    | false => rw [(ok.absent h).2] at hit; contradiction
  · have got : p ∈ s.pages := (ok.present _ root).mpr (by intro eq; rw [eq] at hit; contradiction)
    exact ⟨alive ok got,.inr got⟩

theorem retrieve (ok : Valid s) (p : Nat) :
    ((read s p).map Page.indexes).getD [] = s.indexes p := by
  unfold read
  split
  · rfl
  · next h =>
    cases eq : s.indexes p with
    | nil => rfl
    | cons i xs => exact (h (allocated (i := i) ok (by rw [eq]; simp))).elim


end XRPL.DirectoryChain
