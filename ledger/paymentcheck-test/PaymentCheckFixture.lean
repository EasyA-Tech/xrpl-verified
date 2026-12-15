import ApplyPaymentClaim

open XRPL
open XRPL.FlowInterface
open XRPL.OfferCreate (Amount Asset)

def n (v : Nat) := Int.ofNat v
def bit (b : Bool) := n b.toNat
def opt (v : Nat) := if v == 0 then none else some v

def asset : Nat → Asset
  | 2 => .issue 3 31
  | 3 => .issue 4 32
  | 4 => .mpt 20 33
  | 5 => .mpt 21 34
  | 6 => .issue 3 32
  | 7 => .mpt 21 33
  | 8 => .mpt 20 34
  | 9 => .mpt 20 11
  | 10 => .mpt 20 30
  | 11 => .issue 0x5852500000000000 31
  | 12 => .mpt 20 0
  | _ => .issue 0 0

def value (a : Asset) (k : Nat) (neg : Bool) (e : Int) : Amount :=
  let iou := kind a == .iou
  ⟨a,k + (if iou && k != 0 then 10^15 else 0),neg,
    if iou then (if k == 0 then -100 else e) else 0⟩

def mk (code v : Int) := value (asset code.toNat) v.natAbs (decide (v < 0)) (-14)
def present (code v : Int) := if code == 0 then none else some (mk code v)
def flag (m : Int) (k : Nat) := m.toNat.testBit k

def rules (g : Int) : Activation.Rules :=
  let which k i := if flag g k then [i] else []
  ⟨which 0 AmendmentTable.featureMPTokensV1.id ++ which 1 AmendmentTable.featureMPTokensV2.id ++
    which 2 AmendmentTable.featureSponsor.id ++ which 3 AmendmentTable.fixCleanup3_2_0.id ++
    which 4 AmendmentTable.fixCleanup3_4_0.id ++ which 5 AmendmentTable.fixCleanup3_5_0.id ++
    which 6 AmendmentTable.featureCredentials.id ++ which 7 AmendmentTable.featurePermissionedDEX.id ++
    which 8 AmendmentTable.featureBatchV1_1.id,[]⟩

def paths (count length bad : Int) : Option (List (List Element)) :=
  if count < 0 then none else
  some ((List.range count.toNat).map fun p =>
    (List.range length.toNat).map fun q =>
      if p+1 == count.toNat && q+1 == length.toNat && bad != 0 then ⟨none,none,none⟩
      else ⟨some (p*100+q+101),none,none⟩)

def credentials : Nat → CredentialPolicy.IDs
  | 1 => some []
  | 2 => some [0]
  | 3 => some [1]
  | 4 => some [1,1]
  | 5 => some [2,0]
  | 6 => some [0,2]
  | 7 => some [1,2,3,4,5,6,7,8]
  | 8 => some [1,2,3,4,5,6,7,8,9]
  | _ => none

def read (k : Nat) (id : CredentialPolicy.Id) : Option CredentialPolicy.Row :=
  let form := if k >= 5 && id != 2 then 3 else k%5
  if form == 0 then none else
  some ⟨if form == 1 then 44 else 11,form != 2,if form == 4 then some 99 else none⟩

def view (owner src dst : Nat) : DomainAdmission.View :=
  let row : Option DomainAdmission.Domain :=
    (opt owner).map fun a => ⟨a,[(70,[1]),(71,[2])]⟩
  ⟨100,row,fun account requirement =>
    let code := if account == 11 then src else dst
    let k := if requirement == (70,[1]) then code%6 else code/6
    if k == 0 then none else
    some ⟨account,decide (k >= 3),
      if k == 2 || k == 3 then some 99 else if k == 4 then some 100 else none⟩⟩

def replay (xs : List Int) : Option (List Int) := do
  let group::dest::target::want::cap::budget::low::minimum::count::length::bad::rest := xs | none
  let [domain,flags,gates,mask,ids,cred,owner,src,dst] := rest | none
  let x : ApplyPayment.Packet := ⟨11,dest.toNat,mk target want,present cap budget,
    present low minimum,paths count length bad,if domain < 0 then none else some domain.toNat,
    flags.toNat,0,11⟩
  let r := rules gates
  let i := credentials ids.toNat
  let f : ApplyPaymentClaim.Inputs := ⟨flag mask 0,10,flag mask 1,flag mask 2,
    flag mask 3,flag mask 4,read cred.toNat,view owner.toNat src.toNat dst.toNat⟩
  return [group,ApplyPaymentFlight.maxSpend x,bit (ApplyPaymentFlight.extra r x i),
    n (ApplyPaymentFlight.mask r x),ApplyPaymentFlight.flight r x i,ApplyPaymentClaim.claim r x i f]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid payment admission case {line}")
    IO.println (String.intercalate " " (result.map toString))

