import DelegatePayment
import DelegateTrust

/-! Numeric inputs are synthetic observations of one key and one transaction. -/
open XRPL
open DelegateSet

def opt (n : Nat) : Option Nat := if n == 0 then none else some (n-1)
def code (v : Option Nat) : Nat := (v.map Nat.succ).getD 0
def idOpt (n : Nat) : Option Nat := if n == 0 then none else some n

def rules (n : Nat) : Activation.Rules :=
  match n with
  | 1 => ⟨AmendmentTable.gates.map Prod.snd,[]⟩
  | 2 => ⟨[],[AmendmentTable.featureMPTokensV1.id]⟩
  | 3 => ⟨[],[AmendmentTable.featureSponsor.id]⟩
  | _ => ⟨[],[]⟩

def prior (to state sponsor : Nat) (list : List Nat) : Option Row :=
  if state == 0 then none else
  some ⟨10,to,list,7,if state == 2 then some 9 else none,idOpt sponsor⟩

def rowValues : Option Row → List Nat
  | none => [0]
  | some r => [1,r.account,r.authorize,r.ownerPage,code r.destinationPage,
      r.sponsor.getD 0,r.permissions.length] ++ r.permissions

def transaction (mode : String) (xs : List Nat) : Option (List Int) := do
  let active::to::state::s::owner::target::pseudo::reserve::p::q::sponsor::rm::dest::
      count::perms := xs | none
  guard (perms.length == count)
  let x : Packet := ⟨10,to,perms⟩
  let old := prior to state s [1,65537]
  let facts : Facts := ⟨owner == 1,target == 1,pseudo == 1,reserve,opt p,opt q,
    idOpt sponsor,rm == 1,dest == 1⟩
  let f := if mode == "S" then flight (rules active) x else 999
  let c := if f == 0 then claim x old facts else 999
  let out := if mode == "A" then DelegateSet.apply x old facts
    else if mode == "D" then deleteDelegate old facts
    else execute (rules active) x old facts
  let a := if mode == "S" && c != 0 then 999 else out.code
  return [f,c,a,out.delta] ++ (rowValues out.row).map Int.ofNat

def registry (xs : List Nat) : Option (List Int) := do
  let [mode,v] := xs | none
  return [(DelegateRegistry.delegable (rules mode) v).toNat,
    code (DelegateRegistry.decode v),code (DelegateRegistry.target v)]

def query (xs : List Nat) : Option (List Int) := do
  let d::present::kind::flags::bad::n::rest := xs | none
  let count::fields := rest.drop n | none
  guard (count == fields.length)
  let old := prior 20 present 0 (rest.take n)
  let semantic : CommonStages.Early := if bad == 1 then .noDelegate else .success
  let obs := DelegateUtils.observations old kind flags fields
  let held := DelegateUtils.granular old kind
  let (raw,used) := CommonStages.checkPermission (idOpt d) obs
  let full := DelegateUtils.check (idOpt d) old kind flags fields semantic
  return [DelegateUtils.whole old kind,obs.granular.toNat,obs.sandbox.toNat,
    CommonStages.code raw,used.toNat,CommonStages.code full,(used && raw == .success).toNat,
    held.length] ++ held.map Int.ofNat

def decimal : Nat → GranularPayment.Decimal
  | 0 => ⟨false,-100,0,by decide,by decide⟩
  | 1 => ⟨false,-15,3000000000000000,by decide,by decide⟩
  | 2 => ⟨true,-15,3000000000000000,by decide,by decide⟩
  | 3 => ⟨false,-15,2000000000000000,by decide,by decide⟩
  | 4 => ⟨false,-15,4000000000000000,by decide,by decide⟩
  | 5 => ⟨false,-14,3000000000000000,by decide,by decide⟩
  | 6 => ⟨false,-16,3000000000000000,by decide,by decide⟩
  | _ => ⟨false,-15,3000000000000001,by decide,by decide⟩

def money (currency issuer n : Nat) : DelegateTrust.Amount :=
  let a := decimal n
  ⟨currency,issuer,a.negative,a.exponent,a.mantissa⟩

def specific (mode : String) (xs : List Nat) : Option (List Int) := do
  let fix::dst::asset::issuer::cap::n::found::raw::low::high::variant::flags::shape::
      count::perms := xs | none
  guard (count == perms.length)
  let old := prior 20 (!perms.isEmpty).toNat 0 perms
  let bit := fun k => Nat.testBit shape k
  if mode == "P" then
    let r : Activation.Rules :=
      ⟨if fix == 1 then [AmendmentTable.fixCleanup3_4_0.id] else [],[]⟩
    let a : GranularPayment.Asset := if asset == 0 then .xrp
      else if asset == 1 then .mpt 4 issuer else .iou 7 issuer
    let send := if cap == 0 then none else some (if cap == 1 then a else .iou 8 issuer)
    let line : Option GranularPayment.Line :=
      if found == 0 then none else some ⟨decimal raw,decimal low,decimal high⟩
    let x : DelegatePayment.Packet := ⟨⟨10,dst,a,send,decimal n,line⟩,flags,
      bit 0,bit 1,bit 2,bit 3,bit 4,bit 5⟩
    return [CommonStages.code (DelegatePayment.semantic r old x),
      CommonStages.code (DelegatePayment.check 20 old r x)]
  else
    let cur := if variant == 1 then 8 else 7
    let line : Option DelegateTrust.Line := if found == 0 then none else
      some ⟨money cur (min 10 dst) low,money cur (max 10 dst) high⟩
    let x : DelegateTrust.Packet := ⟨10,money 7 dst n,flags,bit 0,bit 1⟩
    return [CommonStages.code (DelegateTrust.semantic x line),
      CommonStages.code (DelegateTrust.check 20 old x line)]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let mode::cells := line.splitOn " " | throw (IO.userError "empty fixture line")
    let xs := cells.map String.toNat!
    let some values := (if mode == "Q" then query xs else if mode == "R" then registry xs
                        else if mode == "P" || mode == "T" then specific mode xs
                        else transaction mode xs) | throw (IO.userError "bad delegate input")
    IO.println (String.intercalate " " (values.map toString))
