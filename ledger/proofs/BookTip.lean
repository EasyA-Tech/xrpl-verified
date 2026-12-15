import OfferBookKey

/-! BookTip::step on the successor keys of the view after any requested
    deletion. A failed dirFirst can clear the index or leave it unchanged. -/
namespace XRPL.BookTip

structure Cursor where
  valid : Bool := false
  book : Nat
  limit : Nat
  dir : Nat := 0
  index : Nat := 0
  entry : Bool := false
  quality : Nat := 0
  deriving DecidableEq, Repr

inductive Head
  | absent
  | empty
  | hit (dir index : Nat)
  deriving DecidableEq, Repr

structure View where
  keys : List Nat
  first : Nat → Head
  peek : Nat → Bool

structure Result where
  found : Bool
  tip : Cursor
  tried : List Nat
  erased : Option Nat
  deriving DecidableEq, Repr

def start (base : Nat) : Cursor := {book := base,limit := (base + 2^64) % 2^256}

def openBook (p g : OfferCreate.Asset) (domain : Option Nat) :=
  start (OfferBookKey.base p g domain)

def erase (s : Cursor) : Option Nat := if s.valid && s.entry then some s.index else none
def clear (s : Cursor) : Cursor := if s.valid then {s with entry := false} else s

def eligible (s : Cursor) (k : Nat) : Bool := decide (s.book < k ∧ k < s.limit)
def candidates (s : Cursor) (v : View) := v.keys.filter (eligible s)

def pick (s : Cursor) (v : View) (k dir index : Nat) : Cursor :=
  ⟨true,k-1,s.limit,dir,index,v.peek index,k % 2^64⟩

def advance (s : Cursor) (k : Nat) (h : Head) : Cursor :=
  {s with book := k, index := if h = .empty then 0 else s.index}

def scan (v : View) (request : Option Nat) (s : Cursor) : List Nat → Result
  | [] => ⟨false,s,[],request⟩
  | k::ks =>
    match v.first k with
    | .hit d i => ⟨true,pick s v k d i,[k],request⟩
    | .empty | .absent =>
      let out := scan v request (advance s k (v.first k)) ks
      {out with tried := k::out.tried}

def step (s : Cursor) (v : View) := scan v (erase s) (clear s) (candidates s v)

def Sorted (v : View) := v.keys.Pairwise (· < ·)
def Nonempty (v : View) (k : Nat) := ∃ d i, v.first k = .hit d i

theorem erase_iff {s : Cursor} {i : Nat} :
    erase s = some i ↔ s.valid = true ∧ s.entry = true ∧ s.index = i := by
  simp [erase,and_assoc]

theorem eligible_iff {s : Cursor} {v : View} {k : Nat} :
    k ∈ candidates s v ↔ k ∈ v.keys ∧ s.book < k ∧ k < s.limit := by
  simp [candidates,eligible]

theorem clear_book (s : Cursor) :
    (clear s).book = s.book ∧ (clear s).limit = s.limit := by
  unfold clear
  split <;> exact ⟨rfl,rfl⟩

theorem scan_erased (s : Cursor) (v : View) (r : Option Nat) (ks : List Nat) :
    (scan v r s ks).erased = r := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => cases h : v.first k <;> simp [scan,h,ih]

theorem erased (s : Cursor) (v : View) : (step s v).erased = erase s := scan_erased ..

end XRPL.BookTip
