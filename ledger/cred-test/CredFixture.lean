import CredActions
import CredDomain

/-! Read numeric fixture lines after generic transaction dispatch. -/
open XRPL

def opt (n : Nat) : Option Nat := if n == 0 then none else some (n-1)
def code (v : Option Nat) : Nat := (v.map Nat.succ).getD 0
def idOpt (n : Nat) : Option Nat := if n == 0 then none else some n

def unitValues : Option CredActions.UnitOwner → List Nat
  | none => [0,0]
  | some (a,s) => [a,s.getD 0]

def credValues : Option CredActions.Row → List Nat
  | none => [0]
  | some r =>
    [1,r.subject,r.issuer,code r.expiry,r.accepted.toNat,r.issuerPage,
     code r.subjectPage,r.sponsor.getD 0,r.kind.length] ++ r.kind ++
    match r.uri with
    | none => [0]
    | some u => [1,u.length] ++ u

def credential (mode : String) (xs : List Nat) : Option (List Int) := do
  let [a,s,i,len,uri,endTime,state,prior,mask,fix33,sFound,iFound,pseudo,sponsorCode,
    reserve,sponsor,pageI,pageS,rmI,rmS] := xs | none
  let t := List.replicate len 129
  let u := (opt uri).map (fun n => List.replicate n 231)
  let op : CredActions.Op ← match mode with
    | "C" => some (.create ((opt s).getD 0) u (opt endTime))
    | "A" => some (.accept ((opt i).getD 0))
    | "D" => some (.delete (opt s) (opt i))
    | _ => none
  let x : CredActions.Packet := ⟨a,t,op⟩
  let (subject,issuer,_) := CredActions.key x
  let old : Option CredActions.Row :=
    if state == 0 then none else some ⟨subject,issuer,t,some [11,22],opt endTime,
      state == 2,7,if subject == issuer then none else some 9,idOpt prior⟩
  let facts : CredActions.Facts := ⟨100,fix33 == 1,sFound == 1,iFound == 1,pseudo == 1,
    sponsorCode,reserve,idOpt sponsor,opt pageI,opt pageS,rmI == 1,rmS == 1⟩
  let f := CredActions.flight x
  let c := if f == 0 then CredActions.claim x old facts else 999
  let result := CredActions.execute x old facts
  let applyCode := if c == 0 then result.code else 999
  let effects := unitValues result.released ++ unitValues result.charged ++ credValues result.row
  return [Int.ofNat (CredActions.mask (mask == 1)),f,c,applyCode] ++ effects.map Int.ofNat

def byte (n : Nat) : Fin 256 := ⟨n%256,Nat.mod_lt _ (by decide)⟩

def parsePairs : Nat → List Nat → Option DomainCredentials.Rules
  | 0, [] => some []
  | n+1, i::len::xs => do
    if len > xs.length then none else
    let rest ← parsePairs n (xs.drop len)
    return (⟨i%2^160,Nat.mod_lt _ (by decide)⟩,(xs.take len).map byte)::rest
  | _,_ => none

def domainValues : Option CredDomain.Row → List Nat
  | none => [0]
  | some r =>
    [1,r.owner,r.sequence,r.page,r.sponsor.getD 0,r.accepted.length] ++
      r.accepted.flatMap (fun c => c.1.val :: c.2.length :: c.2.map Fin.val)

def domain (erase : Bool) (xs : List Nat) : Option (List Int) := do
  let seq::ticket::id::owner::fix::feature::ownerPresent::missing::balance::page::
      removed::constant::sponsor::n::rest := xs | none
  let pairs ← parsePairs n rest
  let x : CredDomain.Packet := ⟨7,seq,opt ticket,opt id,pairs⟩
  let old : Option CredDomain.Row :=
    if owner == 0 then none else some ⟨owner,17,[(2,[11,22])],33,idOpt sponsor⟩
  let facts : CredDomain.Facts := ⟨ownerPresent == 1,fix == 1,balance,150,opt page,removed == 1⟩
  let extra := if erase then 999 else (CredDomain.extra (feature == 1)).toNat
  let digest := fun v => if constant == 1 then 1 else pairs.idxOf v
  let issuer := fun a => if a == 7 then facts.ownerPresent else a != missing
  let f := if erase then CredDomain.deleteFlight ((opt id).getD 0) else CredDomain.flight digest x
  let c := if f != 0 then 999 else if erase then CredDomain.deleteClaim 7 old
           else CredDomain.claim x facts.ownerPresent issuer old
  let result ← if c != 0 then some (CredDomain.fail 999 old)
      else if erase then old.map (fun r => CredDomain.erase r facts)
      else some (CredDomain.apply x old facts)
  return [Int.ofNat extra,f,c,result.code,result.delta] ++ (domainValues result.row).map Int.ofNat

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let mode::cells := line.splitOn " " | throw (IO.userError "empty fixture line")
    let xs := cells.map String.toNat!
    let some values := (if mode == "S" || mode == "X" then domain (mode == "X") xs
                        else credential mode xs) | throw (IO.userError "bad credential input")
    IO.println (String.intercalate " " (values.map toString))
