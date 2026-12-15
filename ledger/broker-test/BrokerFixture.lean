import InvariantBroker

/-! Adapter for broker_native.py. All numbers use one shared unit.
    Fields above 2^32 encode negative observations. -/
open XRPL
open XRPL.InvariantBroker
open XRPL.BrokerAssets
open XRPL.BrokerScale
open XRPL.FixedTable
open XRPL.AmountWalk (Tree)
open XRPL.AmendmentTable
open XRPL.LoanValues (Asset)
open XRPL.LoanSchedule (Index)

def node (n : Nat) (i : Int) : Nested.Node :=
  .scalar ⟨n,false,if i < 0 then 2^32 + i.natAbs else i.toNat⟩

def optionalNode (n : Nat) (i : Int) := if i < 0 then [] else [node n i]
def decode (n : Nat) := if n < 2^32 then (n : Int) else -((n - 2^32 : Nat) : Int)
def tree (fields : List Nested.Node) : Tree := {fields}
def unitAt (s : Int) : Nat := 10^(s+1).toNat

def arithmetic : Arithmetic :=
  { numbers := {decode}
    ambient := fun _ n => if n = 100 then 1 else 0
    down := fun _ n => if n = 100 then 1 else -2
    cast := fun _ x => ⟨x,-2⟩
    reference := fun s neg => let y : Int := 10^15 * (unitAt s : Int)
                              if neg then -y else y
    add := fun x y => chop (y.natAbs / 10^15) (x+y) }

def directoryData (n : Int) : BrokerPolicy.Directory :=
  let prev := if n == 3 then 1 else if n == 2 then 0 else -1
  let next := if n == 4 then 1 else if n == 2 then 0 else -1
  ⟨tree (optionalNode BrokerPolicy.sfIndexPrevious prev ++ optionalNode BrokerPolicy.sfIndexNext next),
   if n == 5 then [4,5] else if n > 5 then [4] else []⟩

def oldVault (profile : Int) : Tree :=
  let version := min profile 2
  let cached := if profile == 1 then 100 else 1
  let cash := if profile == 3 then 99 else 0
  let deployed := if profile == 3 || profile == 4 then 1 else 0
  tree [node sfLEVersion version,node sfScale 1,node sfAssetsTotal cached,
    node sfAssetsAvailable cash,node sfAssetsDeployed deployed]

def event (kind : Nat) (erased fresh : Bool) (priorKind : Nat := kind) : InvariantCleanup.Event :=
  ⟨⟨if fresh then none else some .other,.other,erased⟩,{oldOther := priorKind,newOther := kind}⟩

def callbackRows (action : Nat) (old b : Tree) : List Row :=
  let zero : SHAMap.Key := fun _ => 0
  let nonzero : SHAMap.Key := fun _ => 1
  let item := fun (t : Nat) (v : Tree) (erased : Bool) =>
    ((nonzero,event t erased false,⟨v,v⟩,⟨1,3⟩) : Row)
  let write : Row := (zero,event 136 false false,⟨old,b⟩,{})
  let erase : Row := (zero,event 136 true false,⟨old,b⟩,{})
  let bad := tree [node sfDebtTotal (-1)]
  let invalid : Row := (zero,event 136 false false,⟨bad,bad⟩,{})
  let line := item 114 {}
  let token := item 127 (tree [node sfAccount 1])
  let named := item 97 (tree [node sfLoanBrokerID 0])
  let other : Row := (nonzero,event 136 false false,⟨b,b⟩,{})
  match action with
  | 0 => [write]
  | 1 => [(zero,event 136 false true,⟨old,b⟩,{})]
  | 2 => [erase]
  | 3 => [erase,(nonzero,event 136 true false,⟨old,b⟩,{})]
  | 4 => [named false]
  | 5 => [line false]
  | 6 => [token false]
  | 7 => [line true]
  | 8 => [token true]
  | 9 => [named false,write]
  | 10 => [write,named false]
  | 11 => [invalid,write]
  | 12 => [write,invalid]
  | 13 => [item 97 {} false]
  | 14 => [named true]
  | 15 => []
  | 16 => [line false,write,token false]
  | 17 => [(zero,event 97 true false 136,⟨old,{}⟩,{})]
  | 18 => [other,named false]
  | _ => []

def readCase (v : Array Int) : Bool :=
  let mode := v[0]!.toNat
  let rules : Activation.Rules := ⟨[], (if mode.testBit 0 then [featureLendingProtocolV1_1.id] else []) ++
      (if mode.testBit 1 then [featureLendingProtocolV1_2.id] else []) ++
      (if mode.testBit 2 then [fixCleanup3_1_3.id] else []) ++
      (if mode.testBit 3 then [featureMPTokensV2.id] else [])⟩
  let status := v[4]!.toNat
  let links := v[5]!.toNat
  let kind := v[6]!
  let asset := if kind == 0 then Asset.xrp else if kind == 3 then Asset.mpt else Asset.iou
  let root := v[7]!
  let old := tree [node sfVaultID 6,node sfLoanSequence v[8]!,node sfOwnerCount v[10]!,
      node sfDebtTotal v[12]!]
  let b := tree ([node sfVaultID 7,node sfAccount 1,node sfLoanSequence v[9]!,
      node sfOwnerCount v[11]!,node sfDebtTotal v[13]!,node sfCoverAvailable v[14]!,
      node sfFlags v[16]!] ++ optionalNode sfDomainID v[17]!)
  let acc := fun (i : Nat) => if links.testBit i then
      some (tree ([node sfBalance v[15]!] ++
        (if links.testBit (i+1) then [node sfLoanBrokerID 0] else []))) else none
  let holdings : Holdings :=
    { account := fun a => if a == 1 then acc 0 else if a == 3 then acc 2 else none
      reserve := fun _ _ => 2
      issuer := fun _ => if kind == 1 then 2 else 0
      line := fun _ _ => some (tree [node sfBalance v[15]!])
      token := fun _ _ => some (tree [node sfMPTAmount v[15]!])
      mptHook := fun _ _ x => max 0 (x-1)
      amount := decode }
  let env : Env :=
    { math := arithmetic
      holdings
      broker := fun k => if k == 0 && status.testBit 0 then some b else none
      vault := fun k => if k == 7 && status.testBit 1 then some ⟨{},asset⟩
        else if k == 6 && status.testBit 2 then some ⟨oldVault v[18]!,asset⟩ else none
      directory := fun a => if a == 1 && root != 0 then some (directoryData root) else none
      tag := fun i => if i == 4 && decide (root ≥ 7) then
          some (if root == 8 then 114 else if root == 9 then 127 else 97)
        else none }
  check rules v[1]!.toNat v[2]! env (callbackRows v[3]!.toNat old b)

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for s in data.trim.splitOn "\n" do
    let row := ((s.splitOn " ").map (fun a => a.toInt!)).toArray
    if row.size != 19 then throw (IO.userError "bad arity")
    IO.println (if readCase row then "1" else "0")
