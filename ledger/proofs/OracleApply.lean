import OracleCheck

/-! Retained effects on the oracle row and the requested owner count adjustment.
    Directory calls and account lookup supply the facts. -/
namespace XRPL.OracleApply

open OracleCheck OracleSeries

structure Facts where
  fixKey : Bool
  fixOrder : Bool
  account : Bool
  page : Option Nat
  removed : Bool
  deriving DecidableEq, Repr

structure Result where
  code : Int
  row : Option Row
  delta : Int
  deriving DecidableEq, Repr

def fail (code : Int) (old : Option Row) : Result := ⟨code, old, 0⟩

def key (x : Packet) (f : Facts) : Option Nat :=
  if f.fixKey then some x.doc else none

def fresh (x : Packet) (f : Facts) (page : Nat) : Row :=
  ⟨x.account, key x f, x.time, x.provider.getD [], x.uri,
    x.assetClass.getD [], create f.fixOrder x.data, page⟩

def changed (x : Packet) (r : Row) (f : Facts) : Row :=
  {r with data := update r.data x.data, uri := (x.uri <|> r.uri), time := x.time, doc := (r.doc <|> key x f)}

def adjustment (x : Packet) (r : Row) : Int :=
  (reserve (update r.data x.data).length : Int) - reserve (start r.data).length

def apply (x : Packet) (old : Option Row) (f : Facts) : Result :=
  match old with
  | some r =>
    let n := adjustment x r
    if n ≠ 0 ∧ !f.account then fail (-192) old
    else ⟨0, some (changed x r f), n⟩
  | none =>
    match f.page with
    | none => fail 121 old
    | some p =>
      if !f.account then fail (-192) old
      else ⟨0, some (fresh x f p), reserve (create f.fixOrder x.data).length⟩

def erase (old : Option Row) (f : Facts) : Result :=
  match old with
  | none => fail 144 old
  | some r =>
    if !f.removed then fail (-195) old
    else if !f.account then fail 144 old
    else ⟨0, none, -(reserve r.data.length : Int)⟩

variable {x : Packet} {r : Row} {old : Option Row} {f : Facts} {p : Nat}

theorem fresh_result (acc : f.account = true) (page : f.page = some p) :
    apply x none f = ⟨0, some (fresh x f p), reserve (fresh x f p).data.length⟩ := by
  simp [apply, page, acc, fresh]

theorem full (page : f.page = none) : apply x none f = fail 121 none := by
  simp [apply, page]

theorem fresh_iff : (apply x none f).code = 0 ↔ f.account = true ∧ f.page ≠ none := by
  cases hf : f.page <;> cases ha : f.account <;> simp [apply, hf, ha, fail]

theorem change_iff : (apply x (some r) f).code = 0 ↔
    adjustment x r = 0 ∨ f.account = true := by
  cases ha : f.account <;> by_cases h : adjustment x r = 0 <;> simp [apply, ha, h, fail]

theorem change_result (h : (apply x (some r) f).code = 0) :
    apply x (some r) f = ⟨0, some (changed x r f), adjustment x r⟩ := by
  rcases change_iff.mp h with a | a <;> simp [apply, a]

theorem erase_iff : (erase old f).code = 0 ↔
    old ≠ none ∧ f.removed = true ∧ f.account = true := by
  cases old <;> cases hr : f.removed <;> cases ha : f.account <;> simp [erase, hr, ha, fail]

theorem erase_result (h : (erase (some r) f).code = 0) :
    erase (some r) f = ⟨0, none, -(reserve r.data.length : Int)⟩ := by
  obtain ⟨_, b, c⟩ := erase_iff.mp h
  simp [erase, b, c]

theorem apply_rollback (h : (apply x old f).code ≠ 0) :
    (apply x old f).row = old ∧ (apply x old f).delta = 0 := by
  cases old with
  | none => cases hp : f.page <;> cases ha : f.account <;> simp_all [apply, fail]
  | some r => by_cases hn : adjustment x r = 0 <;> cases ha : f.account <;> simp_all [apply, fail]

theorem erase_rollback (h : (erase old f).code ≠ 0) :
    (erase old f).row = old ∧ (erase old f).delta = 0 := by
  cases old <;> cases hr : f.removed <;> cases ha : f.account <;> simp_all [erase, fail]

theorem adjustment_bound (x : Packet) (r : Row) : -1 ≤ adjustment x r ∧ adjustment x r ≤ 1 := by
  have := reserve_bound (update r.data x.data).length
  have := reserve_bound (start r.data).length
  unfold adjustment
  omega

end XRPL.OracleApply
