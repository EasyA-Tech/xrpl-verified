import OfferBuild

/-! Integer observations shared with the isolated C++ adapter. -/
open XRPL

def absentOr (n : Nat) := if n == 0 then none else some (n - 1)
def present (n : Nat) := if n == 0 then none else some n

def asset : Nat → OfferCreate.Asset
  | 0 => .issue 0 0
  | 1 => .issue 7 15
  | 2 => .issue 8 5
  | 3 => .mpt 9 15
  | _ => .mpt 10 5

def rules (bits : Nat) : Activation.Rules :=
  let ids := [AmendmentTable.featureMPTokensV2.id,AmendmentTable.fixCleanup3_2_0.id]
  ⟨[],ids.zipIdx.filterMap (fun p => if bits.testBit p.2 then some p.1 else none)⟩

def describe (x : OfferCreate.Packet) (r : Activation.Rules) (f : OfferDecision.Facts)
    (seq : Nat) : List Nat :=
  let o := OfferBuild.build r x seq f
  let b := o.row
  let second := b.additional.bind List.head?
  let flags := o.passive.toNat + 2*o.sell.toNat + 4*b.hybrid.toNat
  [b.account,b.sequence,b.index,o.pays.mantissa,o.gets.mantissa,b.ownerPage,b.domain.getD 0,
   o.expiration.getD 0,flags,o.quality,b.book.directory,b.book.page,
   (second.map OfferCancel.Book.directory).getD 0,(second.map OfferCancel.Book.page).getD 0]

/-! Collapse repeated evaluations of the same hash under finite-function byte reads.
    The fixture proves it prints exactly the order projection above. -/
def indexQuick (k : OfferCancel.Key) : Nat :=
  Finality.number ((SHAHalf.full (OfferIndex.input k)).take 32)

def directoryQuick (p g : OfferCreate.Asset) (d : Option Nat) (q : Nat) : Nat :=
  let bs := (SHAHalf.full (OfferBookKey.input p g d)).take 32
  Finality.number (bs.take 24 ++ (RootCodec.word 8 (BitVec.ofNat 64 q).toNat).toList)

theorem index_eq (k : OfferCancel.Key) : OfferIndex.number k = indexQuick k := by
  rw [OfferIndex.number,CredDomainKeys.unsigned,OfferIndex.digest,SHAHalf.hash_prefix]
  rfl

theorem directory_eq (p g : OfferCreate.Asset) (d : Option Nat) (q : Nat) :
    OfferBookKey.directory p g d q = directoryQuick p g d q := by
  rw [OfferBookKey.directory,CredDomainKeys.unsigned,OfferBookKey.digest,BookIndex.directory,
    BookIndex.base,BookIndex.overwrite,BookIndex.replace_bytes,BookIndex.first24,SHAHalf.hash_prefix]
  rfl

def describeQuick (x : OfferCreate.Packet) (r : Activation.Rules) (f : OfferDecision.Facts)
    (seq : Nat) : List Nat :=
  let q := (OfferDecision.initial r x f).quality
  let p := x.pays.asset
  let g := x.gets.asset
  let book := directoryQuick p g x.domain q
  let second := if OfferBuild.hybrid x then
      directoryQuick p g none (OfferBookKey.openRate r q f.residualRate) else 0
  let flags := (OfferCreate.flag x 0x10000).toNat + 2*(OfferCreate.flag x 0x80000).toNat +
    4*(OfferBuild.hybrid x).toNat
  [x.account,seq,indexQuick (OfferBuild.key x seq),f.flow.pays.mantissa,f.flow.gets.mantissa,
   f.ownerPage.getD 0,x.domain.getD 0,x.expiration.getD 0,flags,q,book,f.primaryPage.getD 0,second,
   if OfferBuild.hybrid x then f.openPage.getD 0 else 0]

theorem quick_eq (x : OfferCreate.Packet) (r : Activation.Rules) (f : OfferDecision.Facts)
    (seq : Nat) : describeQuick x r f seq = describe x r f seq := by
  cases hy : OfferBuild.hybrid x <;>
    simp [describe,OfferBuild.build,OfferBuild.row,OfferBuild.primary,OfferBuild.secondary,
      OfferBookKey.primary,OfferBookKey.secondary,hy,index_eq,directory_eq,describeQuick]

def process (xs : List Nat) : Option (List Int) := do
  let _::mode::flags::domain::expiration::seq::del::pk::gk::p::g::pt::gt::q::adj::newQ::rest := xs
    | none
  let [code,rp,np,rg,ng,openLedger,rate,creator,balance,owner,book,secondary,residual] := rest | none
  let x : OfferCreate.Packet := ⟨10,flags,⟨asset pk,p,false,0⟩,⟨asset gk,g,false,0⟩,
    present domain,present expiration,if del == 0 then none else some 4⟩
  let r := rules mode
  let deleted : Int := if del == 3 then -195 else 0
  let t : OfferTick.Facts := ⟨absentOr pt,absentOr gt,q,⟨asset 0,adj,false,0⟩,newQ⟩
  let c : OfferDecision.Cross := ⟨code,⟨asset pk,rp,np == 1,0⟩,⟨asset gk,rg,ng == 1,0⟩⟩
  let f : OfferDecision.Facts := ⟨t,c,openLedger == 1,rate,creator == 1,balance,101,
    absentOr owner,absentOr book,absentOr secondary,residual⟩
  let result := OfferDecision.apply r x f 100 deleted
  let enters := !OfferDecision.expired x 100 && deleted == 0
  let (op,w) := if !enters then (0,0) else
    match OfferTick.decision x (OfferDecision.version r) t with
    | .skip => (0,0)
    | .multiply w => (1,w)
    | .divide w => (2,w)
    | .unchanged => (3,OfferQuality.round q (OfferTick.tick x t.paysTick t.getsTick))
  let first := OfferDecision.initial r x f
  let flow := enters && !first.stopped
  let charge := if pk >= 3 && np == 0 then (OfferFee.tryMulRatio rp rate).getD (-1) else -2
  let parts : List Int := [result.code,result.primary.toNat,result.place.toNat,op,w,flow.toNat,
    if flow then first.pays.mantissa else 0,if flow then first.gets.mantissa else 0,charge]
  return parts ++ (if result.place then (describeQuick x r f seq).map Int.ofNat else [])

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := process ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError "bad placement input")
    IO.println (String.intercalate " " (values.map toString))
