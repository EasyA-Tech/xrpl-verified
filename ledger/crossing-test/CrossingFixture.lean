import Crossing

/-! Observations for the extracted flowCross method. The engine and STAmount
    primitives are fixtures. Asset IDs are only used for input and output. -/
open XRPL XRPL.Crossing
open XRPL.OfferCreate (Asset Amount Packet)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)

def asset : Nat → Asset
  | 0 => .issue 0 0
  | 1 => .issue 7 15
  | 2 => .issue 8 10
  | 3 => .mpt 9 15
  | 4 => .mpt 10 10
  | _ => .issue 1 1

def code : Asset → Nat
  | .issue 0 _ => 0
  | .issue 7 _ => 1
  | .issue 8 _ => 2
  | .mpt 9 _ => 3
  | .mpt 10 _ => 4
  | _ => 5

def encode (a : Amount) : List Int :=
  [code a.asset,a.mantissa,a.negative.toNat,a.exponent]

def request : Option Request → List Int
  | none => [0]
  | some r => [1] ++ encode r.deliver ++
    [r.source,r.destination,r.viaXRP.toNat,r.defaultPath.toNat,r.partialPayment.toNat,
     r.ownerPays.toNat,r.sell.toNat,r.threshold].map Int.ofNat ++ encode r.sendMax ++ [Int.ofNat (r.domain.getD 0)]

def counted (xs : List Nat) : List Int := (xs.length : Int) :: xs.map Int.ofNat

def describe (r : Result) : List Int :=
  [r.cross.code] ++ encode r.cross.gets ++ encode r.cross.pays ++ request r.request ++
    counted r.targets ++ [Int.ofNat r.attempts.length] ++
    r.attempts.flatMap (fun a => [Int.ofNat a.index,Int.ofNat a.primary.toNat,a.status.getD 999]) ++
    counted (drops r true) ++ counted (drops r false)

def mode : Nat → Removal
  | 0 => .absent
  | 1 => .code 0
  | 2 => .code (-195)
  | 3 => .peekFailure
  | _ => .exception

def stale (index : Nat) : List Nat → List Stale
  | p::c::xs => ⟨index,mode p,mode c⟩ :: stale (index+2) xs
  | _ => []

def rules (bits : Nat) : Activation.Rules :=
  let ids := [featureMPTokensV2.id,fixCleanup3_5_0.id]
  ⟨[],ids.zipIdx.filterMap (fun p => if bits.testBit p.2 then some p.1 else none)⟩

def available (a : Asset) (n : Nat) : Amount :=
  if n == 999 then ⟨a,1,true,0⟩ else ⟨a,n,false,0⟩

def integer (a : Asset) (n : Nat) : Amount :=
  if n == 0 then clear ⟨a,0,false,0⟩ else ⟨a,n,false,0⟩

def subtract (a b : Amount) : Amount :=
  if a.mantissa < b.mantissa then ⟨a.asset,b.mantissa-a.mantissa,true,0⟩
  else integer a.asset (a.mantissa-b.mantissa)

def process (xs : List Nat) : Option (List Int) := do
  let _::bits::flags::domain::ik::ok::start::finish::rate::own::gross::overflow::tail := xs | none
  let q::composed::err::rc::ai::ao::net::fail::n::data := tail | none
  guard (data.length == n*2)
  let i := asset ik
  let o := asset ok
  let x : Packet := ⟨10,flags,⟨o,100,false,0⟩,⟨i,200,false,0⟩,
    if domain == 0 then none else some domain,none,none⟩
  let m : Math := {
    quality := fun _ a => if a == x.gets then own else q
    gross := fun a _ => if fail == 3 then .exception else if overflow == 1 then .overflow
      else .ok ⟨a.asset,gross,false,0⟩
    ratio := fun _ _ => if fail == 4 then none else some ⟨asset 5,gross,false,0⟩
    compose := fun _ _ => if fail == 5 then .exception else if err == 1 then .overflow else .ok composed
    net := fun _ _ => if fail == 8 then none else some ⟨i,net,false,0⟩
    minus := fun a b => if fail == 9 then none else some (subtract a b)
    sell := fun a _ b => if fail == 10 then none else some (integer b (a.mantissa / 2))
    buy := fun a _ b => if fail == 11 then none else some (integer b (a.mantissa * 2)) }
  let reply : Reply := ⟨rc,⟨i,ai,false,0⟩,⟨o,ao,false,0⟩,stale 11 data⟩
  let f : Facts := {
    start := if fail == 1 then none else some (available i start)
    transfer := if fail == 2 then none else some rate
    response := if fail == 6 then none else some reply
    finish := if fail == 7 then none else some (available i finish) }
  return describe (run (rules bits) x m f)

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := process ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError "bad crossing fixture input")
    IO.println (String.intercalate " " (values.map toString))
