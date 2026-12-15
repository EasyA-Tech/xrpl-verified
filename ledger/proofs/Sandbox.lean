import Std

/-! Deferred credits as functions of ledger keys. Fields use exact
    integer units with a common scale for each currency. The connection
    to fixed-width balances is conditional on representability. -/
namespace XRPL.Sandbox

structure Counts where
  owner : Nat
  sponsored : Nat
  sponsoring : Nat
  deriving Repr, DecidableEq

def count (x : Counts) := min (2^32-1) (x.owner + x.sponsoring - x.sponsored)

def smaller (x y : Counts) : Prop :=
  count x < count y ∨ (count x = count y ∧
  (x.owner < y.owner ∨ (x.owner = y.owner ∧
  (x.sponsored < y.sponsored ∨ (x.sponsored = y.sponsored ∧ x.sponsoring < y.sponsoring)))))

instance (x y : Counts) : Decidable (smaller x y) := by unfold smaller;infer_instance

def top (x y : Counts) := if smaller x y then y else x

structure Token where
  sequence : Nat
  issuer : Nat
  deriving Repr, DecidableEq

inductive Event
  | iou (sender receiver currency amount : Nat) (original : Int)
  | mpt (sender receiver : Nat) (issue : Token) (amount holder : Nat) (issuer : Int)
  | self (issue : Token) (amount : Nat) (original : Int)
  | owner (account : Nat) (old next : Counts)
  deriving Repr, DecidableEq

structure Pair where
  low : Nat
  high : Nat
  currency : Nat
  deriving Repr, DecidableEq

def key (a b c : Nat) : Pair := if a < b then ⟨a,b,c⟩ else ⟨b,a,c⟩

structure IOU where
  low : Nat
  high : Nat
  original : Int
  deriving Repr, DecidableEq

structure Adjustment where
  debit : Nat
  original : Int
  deriving Repr, DecidableEq

structure Issuer where
  credit : Nat
  selfDebit : Nat
  original : Int
  holders : Nat → Option Adjustment

structure Table where
  lines : Pair → Option IOU := fun _ => none
  tokens : Token → Option Issuer := fun _ => none
  counts : Nat → Option Counts := fun _ => none

def atKey {α β : Type} [DecidableEq α] (k : α) (v : β) (i : α) :=
  if i = k then some v else none

def posting (fromIssuer : Bool) (h n bal : Nat) (original : Int) : Issuer :=
  if fromIssuer then ⟨n,0,original,atKey h ⟨0,bal⟩⟩
  else ⟨0,0,original,atKey h ⟨n,bal⟩⟩

def record : Event → Table
  | .iou a b c n original =>
    {lines := atKey (key a b c) (if a < b then ⟨n,0,original⟩ else ⟨0,n,-original⟩)}
  | .mpt a b issue n bal orig =>
    {tokens := atKey issue (posting (a == issue.issuer) (if a = issue.issuer then b else a) n bal orig)}
  | .self issue n original => {tokens := atKey issue ⟨0,n,original,fun _ => none⟩}
  | .owner a old next => {counts := atKey a (top old next)}

def lift {α : Type} (op : α → α → α) : Option α → Option α → Option α
  | none,y => y
  | some x,none => some x
  | some x,some y => some (op x y)

def line (x y : IOU) : IOU := ⟨x.low+y.low,x.high+y.high,x.original⟩
def holder (x y : Adjustment) : Adjustment := ⟨x.debit+y.debit,x.original⟩

def issuer (x y : Issuer) : Issuer :=
  ⟨x.credit+y.credit,x.selfDebit+y.selfDebit,x.original,
   fun a => lift holder (x.holders a) (y.holders a)⟩

def combine (parent child : Table) : Table :=
  ⟨fun k => lift line (parent.lines k) (child.lines k),
   fun t => lift issuer (parent.tokens t) (child.tokens t),
   fun a => lift top (parent.counts a) (child.counts a)⟩

def layer (xs : List Event) := xs.foldl (fun s x => combine s (record x)) ({} : Table)

def adjust (s : Table) (a b c : Nat) : Option Adjustment :=
  (s.lines (key a b c)).map (fun x =>
    if a < b then ⟨x.low,x.original⟩ else ⟨x.high,-x.original⟩)

def token (s : Table) (a : Nat) (t : Token) : Option Adjustment :=
  (s.tokens t).bind (fun x => if a = t.issuer then some ⟨x.credit,x.original⟩ else x.holders a)

def selfIssue (s : Table) (t : Token) : Option Adjustment :=
  (s.tokens t).map (fun x => ⟨x.selfDebit,x.original⟩)

structure Total where
  delta : Nat
  last : Int
  lowest : Int
  deriving Repr, DecidableEq

def add (z : Total) : Option Adjustment → Total
  | none => z
  | some a => ⟨z.delta+a.debit,a.original,min a.original z.lowest⟩

def total (layers : List Table) (query : Table → Option Adjustment) (amount : Int) :=
  layers.foldl (fun z s => add z (query s)) ⟨0,amount,amount⟩

def available (amount : Int) (z : Total) := min amount (min (z.last - (z.delta : Int)) z.lowest)

def iou (layers : List Table) (a b currency : Nat) (amount : Int) : Int :=
  let v := available amount (total layers (fun s => adjust s a b currency) amount)
  if b = 0 then max 0 v else v

def mpt (layers : List Table) (a : Nat) (issue : Token) (amount : Int) : Nat :=
  (available amount (total layers (fun s => token s a issue) amount)).toNat

def self (layers : List Table) (issue : Token) (amount : Int) : Nat :=
  let z := total layers (fun s => selfIssue s issue) amount
  (z.last - (z.delta : Int)).toNat

def owner (layers : List Table) (a : Nat) (current : Counts) : Counts :=
  layers.foldl (fun c s => match s.counts a with
    | none => c
    | some y => top c y) current

theorem exchanged (a b c : Nat) : key a b c = key b a c := by
  unfold key
  (repeat' split) <;> simp_all <;> omega

theorem hook_bound (amount : Int) (z : Total) :
    available amount z ≤ amount ∧ available amount z ≤ z.last-z.delta ∧
    available amount z ≤ z.lowest := by
  unfold available
  omega

end XRPL.Sandbox
