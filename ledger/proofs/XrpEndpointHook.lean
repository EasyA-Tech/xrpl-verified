import XrpEndpointLiquid

/-! PaymentSandbox XRP observations. Each layer is the adjustment for
the pair (real account, xrpAccount), from innermost to outermost. -/
namespace XRPL.XrpEndpointHook
open XrpEndpointLiquid (View clamp owners liquid reserve)

structure Delta where
  original : Nat
  debits : Nat
  credits : Nat
  deriving DecidableEq, Repr

structure Cursor where
  total : Nat
  last : Nat
  least : Nat
  deriving DecidableEq, Repr

def advance (c : Cursor) (d : Delta) : Cursor :=
  ⟨c.total + d.debits,d.original,min c.least d.original⟩

def walk (balance : Nat) (history : List Delta) :=
  history.foldl advance ⟨0,balance,balance⟩

def hook (balance : Nat) (history : List Delta) :=
  let c := walk balance history
  min balance (min (c.last - c.total) c.least)

def record (incoming : Bool) (n balance : Nat) (old : Option Delta) : Delta :=
  let d := old.getD ⟨balance,0,0⟩
  if incoming then {d with credits := d.credits + n} else {d with debits := d.debits + n}

def peak (current : Nat) (parents : List Nat) := parents.foldl max current

/-- Only the numeric count is observed after max on OwnerCounts. -/
def snapshot (v : View) (history : List Delta) (parentCounts : List Nat) : View :=
  {v with
    owner := peak (owners v) parentCounts
    sponsoredOwner := 0
    sponsoringOwner := 0
    balance := hook v.balance history}

variable {c : Cursor} {d : Delta} {history tail : List Delta} {n balance : Nat}

theorem integer_min (balance : Nat) (history : List Delta) :
    let c := walk balance history
    hook balance history =
      (min (balance : Int) (min ((c.last : Int)-c.total) (c.least : Int))).toNat := by
  unfold hook
  simp only
  omega

theorem spent (c : Cursor) (ds : List Delta) :
    (ds.foldl advance c).total = c.total + (ds.map Delta.debits).sum := by
  induction ds generalizing c with
  | nil => simp
  | cons d ds ih => simp [ih,advance,Nat.add_assoc]

theorem lowest (c : Cursor) (ds : List Delta) :
    (ds.foldl advance c).least ≤ c.least ∧ ∀ x ∈ ds, (ds.foldl advance c).least ≤ x.original := by
  induction ds generalizing c with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨a,b⟩ := ih (advance c d)
    simp only [advance] at a b
    rw [List.foldl_cons]
    constructor
    · exact Nat.le_trans a (Nat.min_le_left _ _)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | inside
    · exact Nat.le_trans a (Nat.min_le_right _ _)
    exact b x inside

theorem bound (balance : Nat) (history : List Delta) : hook balance history ≤ balance :=
  Nat.min_le_left _ _

theorem original_cap (h : d ∈ history) : hook balance history ≤ d.original := by
  have u := (lowest ⟨0,balance,balance⟩ history).2 d h
  unfold hook walk
  simp only
  omega

theorem oldest (balance : Nat) (ds : List Delta) (z : Delta) :
    hook balance (ds ++ [z]) ≤ z.original - ((ds.map Delta.debits).sum + z.debits) := by
  simp only [hook,walk,List.foldl_append,List.foldl_cons,List.foldl_nil,advance,spent,Nat.zero_add]
  omega

theorem without : hook balance [] = balance := by simp [hook,walk]

theorem single : hook balance [d] = min balance (d.original - d.debits) := by
  simp only [hook,walk,List.foldl_cons,List.foldl_nil,advance,Nat.zero_add]
  omega

theorem ignore_credit :
    hook (balance + n) [record true n balance (some d)] = min (balance+n) (d.original-d.debits) := by
  rw [single]
  rfl

theorem first_credit (balance n : Nat) :
    hook (balance+n) [record true n balance none] = balance := by
  simp [single,record]

theorem first_debit (balance n : Nat) :
    hook (balance-n) [record false n balance none] = balance-n := by
  simp [single,record]

theorem cannot_reuse (balance credit debit : Nat) :
    hook (balance+credit-debit) [record false debit (balance+credit)
      (some (record true credit balance none))] = balance-debit := by
  simp only [single,record,Option.getD,Bool.false_eq_true,if_true,if_false,Nat.zero_add]
  omega

theorem peak_bounds (current : Nat) (xs : List Nat) :
    current ≤ peak current xs ∧ ∀ x ∈ xs, x ≤ peak current xs := by
  induction xs generalizing current with
  | nil => simp [peak]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (max current x)
    simp only [peak,List.foldl_cons] at a b ⊢
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) a,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hit
    · exact Nat.le_trans (Nat.le_max_right _ _) a
    exact b _ hit

theorem peak_width {current : Nat} {xs : List Nat} (h : current < 2^32)
    (u : ∀ x ∈ xs, x < 2^32) : peak current xs < 2^32 := by
  induction xs generalizing current with
  | nil => exact h
  | cons x xs ih =>
    exact ih (Nat.max_lt.mpr ⟨h,u x (List.mem_cons_self ..)⟩)
      (fun _ h => u _ (List.mem_cons_of_mem _ h))

theorem count {v : View} {xs : List Nat} (u : ∀ x ∈ xs, x < 2^32) :
    owners (snapshot v history xs) = peak (owners v) xs := by
  have h := peak_width (current := owners v) (XrpEndpointLiquid.clamp_width _) u
  rw [owners]
  simp only [snapshot,Nat.add_zero,Nat.sub_zero,clamp]
  exact Nat.min_eq_left (by omega)

theorem spendable (v : View) (xs : List Nat) (d : Int) :
    liquid (snapshot v history xs) d ≤ v.balance :=
  Nat.le_trans (XrpEndpointLiquid.available _ _) (bound _ _)

end XRPL.XrpEndpointHook
