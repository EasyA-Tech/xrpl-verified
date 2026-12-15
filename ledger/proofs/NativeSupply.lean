import NativeExample
import Arithmetic

/-! Accumulation of destroyed drops through nested views and transfer to
    the header, after projection of a covered mixed transaction history. -/
namespace XRPL.NativeSupply
open NativeMix NativeMoves Arithmetic
open EscrowTrace (Roster Scheme)
open Finality (Header)
open Accounting (cap)

def accumulate : Int → List Int → Option Int
  | n,[] => some n
  | n,x::xs => (checkedAdd n x).bind (fun m => accumulate m xs)

def burn (before : Int) (fees : List Int) :=
  (accumulate 0 fees).bind (checkedSub before)

inductive Tree where
  | charge (n : Int)
  | join (a b : Tree)

def fees : Tree → List Int
  | .charge n => [n]
  | .join a b => fees a ++ fees b

def collect : Tree → Option Int
  | .charge n => checkedAdd 0 n
  | .join a b => do
    let x ← collect a
    let y ← collect b
    checkedAdd x y

def Free (r : Roster) (s : World) :=
  (∀ i ∈ r.people, 0 ≤ drops s i) ∧
  (∀ k ∈ r.keys, 0 ≤ EscrowTrace.held (SharedLedger.escrowView s.core) k) ∧
  (∀ k ∈ r.keys, 0 ≤ locked s k)

def Matches (r : Roster) (s : World) (other : Int) (h : Header) :=
  (h.drops.val : Int) = total r s + other

variable {r : Roster} {s t : World} {p : Scheme} {fs : List Int} {n other : Int}
  {parent child : Header}

theorem nonnegative {α : Type} {xs : List α} {f : α → Int} (pos : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at pos
    exact Int.add_nonneg pos.1 (ih pos.2)

theorem positive (ok : Free r s) : 0 ≤ total r s :=
  Int.add_nonneg (Int.add_nonneg (nonnegative ok.1) (nonnegative ok.2.1))
    (nonnegative ok.2.2)

theorem sum_pos (pos : ∀ f ∈ fs, 0 ≤ f) : 0 ≤ fs.sum := by
  have bound := nonnegative (f := fun x : Int => x) pos
  simpa using bound

theorem fits_cap (lo : 0 ≤ n) (hi : n ≤ cap) : fits n := by
  unfold fits
  unfold cap at hi
  unfold Arithmetic.lo Arithmetic.hi
  omega

theorem add {a b : Int} (l : 0 ≤ a) (r : 0 ≤ b) (small : a+b ≤ cap) :
    checkedAdd a b = some (a+b) := by
  rw [checkedAdd_exact (fits_cap l (by omega))]
  exact expected_some.mpr ⟨fits_cap (by omega) small,rfl⟩

theorem accumulate_ok (initial : 0 ≤ n) (pos : ∀ f ∈ fs, 0 ≤ f) (fit : n+fs.sum ≤ cap) :
    accumulate n fs = some (n+fs.sum) := by
  induction fs generalizing n with
  | nil => simp [accumulate]
  | cons f fs ih =>
    rw [List.forall_mem_cons] at pos
    rw [List.sum_cons] at fit
    have safe := sum_pos pos.2
    rw [accumulate,add initial pos.1 (by omega),Option.some_bind,
      ih (by omega) pos.2 (by omega),List.sum_cons,Int.add_assoc]

theorem grouped (v : Tree) (pos : ∀ f ∈ fees v, 0 ≤ f) (fit : (fees v).sum ≤ cap) :
    collect v = some (fees v).sum := by
  induction v with
  | charge f =>
    have low : 0 ≤ f := pos f (by simp [fees])
    simp [fees] at fit
    simpa [collect,fees] using add (a := 0) (by decide) low (by simpa)
  | join a b left right =>
    rw [fees,List.forall_mem_append] at pos
    rw [fees,sum_concat] at fit
    have x := sum_pos pos.1
    have y := sum_pos pos.2
    simp [collect,fees,left pos.1 (by omega),right pos.2 (by omega),sum_concat,add x y fit]

theorem fits_total (path : Path p r s fs t) (ok : Free r t)
    (base : Matches r s other parent) (tail : 0 ≤ other)
    (capOK : (parent.drops.val : Int) ≤ cap) :
    0 ≤ fs.sum ∧ fs.sum ≤ (parent.drops.val : Int) ∧ fs.sum ≤ cap := by
  obtain ⟨_,lo,eq⟩ := accounting path
  have := positive ok
  unfold Matches at base
  omega

theorem header (path : Path p r s fs t) (ok : Free r t)
    (base : Matches r s other parent) (tail : 0 ≤ other)
    (capOK : (parent.drops.val : Int) ≤ cap) :
    burn parent.drops.val fs = some (total r t + other) ∧
    (Matches r t other child ↔ (child.drops.val : Int) + fs.sum = parent.drops.val) := by
  obtain ⟨pos,lo,eq⟩ := accounting path
  obtain ⟨_,upper,fit⟩ := fits_total path ok base tail capOK
  unfold Matches at *
  have before := fits_cap (Int.ofNat_nonneg _) capOK
  rw [burn,accumulate_ok (by omega) pos (by omega),Int.zero_add,Option.some_bind,checkedSub_exact before]
  constructor
  · exact expected_some.mpr ⟨fits_cap (by omega) (by omega),by omega⟩
  · omega

theorem nesting (path : Path p r s fs t) (ok : Free r t)
    (base : Matches r s other parent) (tail : 0 ≤ other)
    (capOK : (parent.drops.val : Int) ≤ cap) (groups : Tree) (same : fees groups = fs) :
    (collect groups).bind (checkedSub parent.drops.val) = some (total r t + other) := by
  have fit := (fits_total path ok base tail capOK).2.2
  have pos := (accounting path).1
  have flat := (header (child := parent) path ok base tail capOK).1
  rw [burn,accumulate_ok (by omega) pos (by omega),Int.zero_add] at flat
  rw [grouped groups (by rw [same]; exact pos) (by rw [same]; exact fit),same]
  exact flat

theorem example_fee : burn 520 [0,0,2,0,0,0,0] = some 518 ∧
    burn 520 [0,0,2,0,0,0,0] = some (total NativeExample.roster NativeExample.s7) := by
  rw [NativeExample.conserved.1]
  decide

end XRPL.NativeSupply
