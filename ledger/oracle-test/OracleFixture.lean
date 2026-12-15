import OracleApply

/-! Differential fixture for decoded OracleSet and OracleDelete observations. -/
open XRPL OracleCheck

def blob (tag : Nat) : Option (List Nat) :=
  if tag == 0 then none else some (List.replicate (tag % 1000) (tag / 1000))

def blobCode (v : Option (List Nat)) : Nat :=
  match v with
  | some xs => 1000 * (xs.headD 0) + xs.length
  | none => 0

def number (n : Nat) : Option Nat :=
  if n == 0 then none else some (n - 1)

def entries : Nat → List Nat → Option (List OracleSeries.Entry × List Nat)
  | 0, xs => some ([],xs)
  | n+1, b::q::priced::price::s::xs => do
    let (data,rest) ← entries n xs
    let e : OracleSeries.Entry :=
      ⟨b,q,if priced == 1 then some price else none, if s == 0 then none else some s⟩
    return (e::data, rest)
  | _, _ => none

def readOld : List Nat → Option (Option Row)
  | [0] => some none
  | 1::owner::doc::page::time::provider::uri::asset::n::xs => do
    let (data,[]) ← entries n xs | none
    return some ⟨owner,number doc,time,← blob provider,blob uri,← blob asset,data,page⟩
  | _ => none

def rowValues : Option Row → List Nat
  | none => [0]
  | some r =>
    [1,r.owner,(r.doc.map Nat.succ).getD 0,r.page,r.time,blobCode (some r.provider),
     blobCode r.uri,blobCode (some r.assetClass),r.data.length] ++
     r.data.flatMap (fun e => [e.base,e.quote,e.price.isSome.toNat,e.price.getD 0,e.scale.getD 0])

def readCase (xs : List Nat) : Option String := do
  let kind::who::doc::key::order::existsAcct::close::balance::page::removed::time::
      provider::uri::asset::n::rest := xs | none
  let (data,prior) ← entries n rest
  let old ← readOld prior
  let x : Packet := ⟨who,doc,time,blob provider,blob uri,blob asset,data⟩
  let facts : OracleApply.Facts :=
    {fixKey := key == 1, fixOrder := order == 1, account := existsAcct == 1,
     page := number page, removed := removed == 1}
  let erase := kind == 1
  let f := if erase then deleteFlight else flight x
  let c := if f != 0 then 999 else if erase then deleteClaim who old facts.account
           else claim x old close (if facts.account then some balance else none)
             (fun d => 100 + 10 * (4+d))
  let q := if !erase && (c == 0 || c == 141) then delta x old else 999
  let r : OracleApply.Result :=
    if c != 0 then ⟨999,old,0⟩ else
    if erase then OracleApply.erase old facts else OracleApply.apply x old facts
  return String.intercalate " " (([f,c,r.code,q,r.delta].map toString) ++
    (rowValues r.row).map toString)

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := readCase ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError "bad oracle fixture row")
    IO.println result
