import FeeSettings

/-! Finite comparison with the isolated fee-assignment branch in Ledger::setup. -/
namespace XRPL.FeeFixture
open FeeSettings

def testPrior : Schedule := ⟨17,19,23,29,31,37⟩

def value (k : Nat) (n : Int) : Option Amount :=
  if k % 3 = 0 then none else if k % 3 = 1 then some (.xrp n) else some .nonNative

def fieldsAt (k : Nat) : Fields where
  baseFee := if k.testBit 0 then some 18446744073709551615 else none
  reserveBase := if k.testBit 1 then some 0 else none
  reserveIncrement := if k.testBit 2 then some 4294967295 else none
  baseFeeDrops := value (k/64) 53
  reserveBaseDrops := value (k/192) (-59)
  reserveIncrementDrops := value (k/576) 0
  gasLimit := if k.testBit 3 then some 0 else none
  bytecodeSizeLimit := if k.testBit 4 then some 61 else none
  gasPrice := if k.testBit 5 then some 4294967295 else none

def scenario (i : Nat) :=
  let k := i / 4
  setup (i.testBit 0) (i.testBit 1) testPrior (if k = 1728 then none else some (fieldsAt k))

def row (i : Nat) :=
  match scenario i with
  | none => s!"{i} rejected"
  | some q =>
    s!"{i} {q.base} {q.reserve} {q.increment} {q.gasLimit.val} {q.bytecodeSizeLimit.val} {q.gasPrice.val}"

#eval show IO Unit from do
  for i in [:6916] do IO.println (row i)

end XRPL.FeeFixture
