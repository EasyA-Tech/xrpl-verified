import OfferCancel
import OfferCreate

/-! Numeric fixtures for offer-specific stages and directory references. -/
open XRPL

def opt (n : Nat) : Option Nat := if n == 0 then none else some (n-1)
def idOpt (n : Nat) : Option Nat := if n == 0 then none else some n

def refs : OfferCancel.Ref → List Nat
  | .owner a p => [0,a,p]
  | .book d p => [1,d,p]

def cancel (mode : String) (xs : List Nat) : Option (List Int) := do
  let offer::seq::found::state::sponsor::n::tail := xs | none
  guard (n == tail.length)
  let x : OfferCancel.Packet := ⟨10,offer⟩
  let books : Option (List OfferCancel.Book) := if state < 3 then none else
    some ((List.range (state-3)).map (fun i => ⟨201+i,11+i⟩))
  let old : Option OfferCancel.Row := if state == 0 then none else
    some ⟨123,10,offer,7,⟨101,9⟩,books,state >= 3,if state >= 2 then some 77 else none,
      idOpt sponsor⟩
  let success := tail.map (· == 1)
  let f := if mode == "C" then OfferCancel.flight x else 999
  let c := if f == 0 then OfferCancel.claim x (opt seq) else 999
  let out := if mode == "A" then OfferCancel.apply (found == 1) old success
    else if mode == "D" then OfferCancel.offerDelete old success
    else OfferCancel.execute x (opt seq) (found == 1) old success
  let a := if mode == "C" && c != 0 then 999 else out.code
  let after := (out.row.bind OfferCancel.Row.sponsor).getD 0
  return [f,c,a,out.delta,out.row.isSome.toNat,after,out.attempts.length] ++
    (out.attempts.flatMap refs).map Int.ofNat

open AmendmentTable

def rules (n : Nat) : Activation.Rules :=
  let ids := [featurePermissionedDEX.id,featureMPTokensV2.id,fixCleanup3_2_0.id,
              fixCleanup3_4_0.id,fixCleanup3_5_0.id]
  ⟨[],ids.zipIdx.filterMap (fun p => if n.testBit p.2 then some p.1 else none)⟩

def amount (xs : List Nat) : Option (OfferCreate.Amount × List Nat) := do
  let mpt::token::issuer::value::neg::tail := xs | none
  let a : OfferCreate.Asset :=
    if mpt == 1 then .mpt token issuer else .issue token issuer
  return (⟨a,value,neg == 1,0⟩,tail)

def flight (xs : List Nat) : Option (List Int) := do
  let mode::flags::domain::expiry::seq::rest := xs | none
  let (pays,rest) ← amount rest
  let (gets,[]) ← amount rest | none
  let r := rules mode
  let x : OfferCreate.Packet := ⟨10,flags,pays,gets,opt domain,opt expiry,opt seq⟩
  return [(OfferCreate.extra r x).toNat,OfferCreate.mask r,OfferCreate.flight r x,
    OfferCreate.maxSpend x]

def claim (xs : List Nat) : Option (List Int) := do
  let mode::domain::expiry::seq::rest := xs | none
  let (pays,rest) ← amount rest
  let (gets,rest) ← amount rest
  let [account,frozenP,frozenG,funded,close,retry,issuer,auth,disallow,amm,lp,line,
    lowAuth,highAuth,lowDeep,highDeep,weak,frozen,owner,valid,member,tradeP,tradeG] := rest | none
  let r := rules mode
  let x : OfferCreate.Packet := ⟨10,0,pays,gets,opt domain,opt expiry,opt seq⟩
  let a : OfferCreate.Accept := ⟨issuer == 1,auth == 1,disallow == 1,amm == 1,lp,
    line == 1,lowAuth == 1,highAuth == 1,lowDeep == 1,highDeep == 1,weak,frozen⟩
  let f : OfferCreate.Facts := ⟨opt account,frozenP,frozenG,funded == 1,close,retry == 1,
    a,opt owner,valid,member == 1,tradeP,tradeG⟩
  let native := match pays.asset with
    | .issue c _ => c == 0
    | .mpt .. => false
  let accept := if native then 999 else OfferCreate.accept r (retry == 1) 10 pays.asset a
  return [accept,OfferCreate.claim r x f]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let mode::cells := line.splitOn " " | throw (IO.userError "empty fixture line")
    let xs := cells.map String.toNat!
    let some values := (if mode == "F" then flight xs else if mode == "P" then claim xs
                        else cancel mode xs) | throw (IO.userError "bad offer input")
    IO.println (String.intercalate " " (values.map toString))
