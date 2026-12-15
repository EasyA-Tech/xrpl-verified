import InvariantLoan

/-! Adapter for the finite fixtures in loan_native.py.
    Negative financial observations use identities above the 32-bit range.
    The fixture applies exact integer subtraction at scale zero. -/
open XRPL
open XRPL.InvariantLoan
open XRPL.LoanSchedule
open XRPL.LoanValues
open XRPL.FixedTable
open XRPL.AmountWalk (Tree)

def node (n : Nat) (i : Int) : Nested.Node :=
  .scalar ⟨n,false,if i < 0 then 2^32 + i.natAbs else i.toNat⟩

def readCase (v : Array Int) : Bool :=
  let oldTree : Tree := {fields := [node sfFlags v[4]!,node sfPaymentRemaining v[11]!,
    node sfTotalValueOutstanding v[15]!,node sfPrincipalOutstanding v[17]!] ++
    (if v[13]! = 0 then [] else [node sfNextPaymentDueDate v[13]!])}
  let newTree : Tree := {fields := [node sfFlags v[5]!,node sfLoanBrokerID 9,
    node sfStartDate v[9]!,node sfPaymentInterval v[10]!,node sfPaymentRemaining v[12]!,
    node sfTotalValueOutstanding v[16]!,node sfPrincipalOutstanding v[18]!,
    node sfManagementFeeOutstanding v[19]!,node sfPeriodicPayment v[20]!,
    node sfLoanServiceFee v[21]!,node sfLatePaymentFee v[22]!,node sfClosePaymentFee v[23]!] ++
    (if v[14]! = 0 then [] else [node sfNextPaymentDueDate v[14]!])}
  let va : Tree := {fields := [node sfRedemptionDate v[8]!,node sfVaultKind (if v[6]! == 3 then 1 else 0)]}
  let asset := if v[7]! == 0 then Asset.xrp else if v[7]! == 1 then Asset.mpt else Asset.iou
  let obs : Fields := ⟨ {decode := fun n => if n < 2^32 then n else -(Int.ofNat (n - 2^32))},
    fun k => if k == 9 && decide (v[6]! >= 1) then some {fields := [node sfVaultID 10]} else none,
    fun k => if k == 10 && decide (v[6]! >= 2) then some ⟨va,asset⟩ else none⟩
  let tag := if v[3]! == 3 then 97 else 137
  let e : InvariantCleanup.Event := ⟨⟨if v[3]! == 0 then none else some .other,.other,v[3]! == 2⟩,
    {oldOther := tag,newOther := tag}⟩
  let x : Row := (fun _ => 0,e,⟨oldTree,newTree⟩,obs)
  let r : Activation.Rules := ⟨[],if v[0]! == 1 then [AmendmentTable.featureLendingProtocolV1_1.id] else []⟩
  check r v[1]!.toNat v[2]! [x]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for s in data.trim.splitOn "\n" do
    let row := ((s.splitOn " ").map (fun a => a.toInt!)).toArray
    if row.size != 24 then throw (IO.userError "bad arity")
    IO.println (if readCase row then "1" else "0")
