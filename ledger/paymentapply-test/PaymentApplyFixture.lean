import PaymentApply

open XRPL.RippleCalculate (Call Input)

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
  | _ => .issue 0 0

def value (a : Asset) (k : Nat) (neg : Bool) (e : Int) : Amount :=
  let iou := kind a == .iou
  ⟨a,k + (if iou && k != 0 then 10^15 else 0),neg,
    if iou then (if k == 0 then -100 else e) else 0⟩

def paths (p : Nat) : List (List Element) :=
  let x : List Element := [⟨some 114,none,none⟩,⟨none,some (.currency 19),some 81⟩]
  let y : List Element := [⟨none,some (.mpt 500),none⟩]
  [x,y].take p

def assetFields : Asset → List Int
  | .issue c i => [if c == 0 then 0 else 1,n c,n i]
  | .mpt s i => [2,n s,n i]

def amountFields (a : Amount) : List Int :=
  assetFields a.asset ++ [n a.mantissa,bit a.negative,a.exponent]

def optionFields {α : Type} (f : α → List Int) : Option α → List Int
  | none => [0]
  | some a => 1::f a

def elementFields (e : Element) : List Int :=
  let code : List Int := match e.asset with
    | none => [0,0]
    | some (.currency i) => [1,n i]
    | some (.mpt i) => [2,n i]
  [n (e.account.getD 0)] ++ code ++ [n (e.issuer.getD 0)]

def how : FlowFinish.Mode → Int
  | .payment => 0
  | .buy => 1
  | .sell => 2

def outputFields (r : Output) : List Int :=
  [r.code] ++ amountFields r.actualIn ++ amountFields r.actualOut ++
    [n r.view,n r.removable.length] ++ r.removable.map n

def capture (x : Packet) : List Int :=
  [17,n x.source,n x.destination] ++ amountFields x.deliver ++
    [bit x.defaultPath,bit x.partialPayment,bit x.ownerPays,how x.mode] ++
    optionFields (fun r => [n r]) x.threshold ++ optionFields amountFields x.sendMax ++
    optionFields (fun r => [n r]) x.domain ++ [n x.paths.length] ++
    x.paths.flatMap (fun p => n p.length :: p.flatMap elementFields)

def nonnegative (v : Int) := if v < 0 then none else some v.toNat
def flag (m : Int) (k : Nat) := m.toNat.testBit k
def rules (g : Int) : Activation.Rules :=
  let which k i := if flag g k then [i] else []
  ⟨which 0 AmendmentTable.fixCleanup3_4_0.id ++ which 1 AmendmentTable.featureMPTokensV2.id ++
    which 2 AmendmentTable.fixCleanup3_5_0.id ++ which 3 AmendmentTable.fixMPTDeliveredAmount.id,[]⟩
def mk (k m : Int) := value (asset k.toNat) m.toNat false (-14)
def present (k m : Int) := if k == 0 then none else some (mk k m)

def account (a : ApplyPayment.Account) :=
  [a.balance,n a.sequence,n (a.sponsor.getD 0),n a.sponsoring,bit a.pseudo,bit a.spent]

def observe (x : ApplyPayment.Packet) (f : PaymentApply.Facts) (z : PaymentApply.Result) : List Int :=
  let p := z.prepared
  let src := (z.native.map ApplyPayment.Result.src).getD p.src
  let dst := (z.native.map ApplyPayment.Result.dst).getD p.dst
  let output := z.ripple.bind PaymentBranch.Result.output
  let sent := z.legacy.bind LegacyMpt.Result.attempted
  let legacy := (z.legacy.map LegacyMpt.Result.applied).getD false
  let raw := (output.map Output.view).getD (if legacy then 902 else 17)
  let checked := (z.native.map ApplyPayment.Result.checked).getD false || z.ripple.isSome ||
    (z.legacy.isSome && f.legacy.sourceAuth == 0 && f.legacy.destinationAuth == 0 &&
      f.legacy.transfer == 0)
  let request := if output.isSome then
    capture (RippleCalculate.packet (PaymentApply.call x f.paths.isOpen) f.paths.rate) else []
  [z.code,bit z.threw,n raw,bit (legacy || output.isSome),bit p.inserted,bit p.updated,
    bit p.sponsored,bit checked,bit sent.isSome,n (sent.getD 0),bit output.isSome] ++
    optionFields amountFields z.delivered ++ [n p.cleanup.length] ++ p.cleanup.map n ++
    optionFields account src ++ optionFields account dst ++ request

def replay (xs : List Int) : Option (List Int) := do
  let group::target::want::maxTag::budget::minTag::low::path::domain::flags::gates::mask::rest := xs | none
  let owner::senderErr::dstErr::pre::base::reserve::fee::sb::db::count::params := rest | none
  let [deposit,srcAuth,dstAuth,transfer,rate,cost,delivery,send,code,actualTag,got,exception] := params | none
  let x : ApplyPayment.Packet := ⟨11,if flag mask 7 then 11 else 30,mk target want,
    present maxTag budget,present minTag low,if path == 0 then none else some (paths (path.toNat-1)),
    opt domain.toNat,flags.toNat,fee,if flag mask 4 then 90 else 11⟩
  let src : Option ApplyPayment.Account := if flag mask 0 then
    some ⟨sb,12,none,count.toNat,false,false⟩ else none
  let dst : Option ApplyPayment.Account := if flag mask 7 then src else if flag mask 1 then
    some ⟨db,15,none,0,flag mask 2,flag mask 3⟩ else none
  let common : ApplyPayment.Facts :=
    ⟨src,dst,19,opt owner.toNat,senderErr,dstErr,pre,reserve,base,deposit⟩
  let legacy : LegacyMpt.Facts :=
    ⟨srcAuth,dstAuth,transfer,deposit,flag mask 6,rate.toNat,nonnegative cost,nonnegative delivery,fun _ => send⟩
  let flow := fun _ : Packet => if exception != 0 then none else
    some (Output.mk code (ApplyPayment.maxSource x) (mk actualTag got) 701 [])
  let f : PaymentApply.Facts := ⟨common,legacy,deposit,flag mask 5,17,42179,flow⟩
  return group :: observe x f (PaymentApply.run (rules gates) x f)

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid payment observation {line}")
    IO.println (String.intercalate " " (result.map toString))

