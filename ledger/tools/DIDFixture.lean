import DID

/-! Differential oracle. The C++ driver receives only the inputs preceding '|'. -/
namespace XRPL.DIDFixture
open DID

def b (flag : Bool) := if flag then 1 else 0
def opt (n : Option Nat) : Int := (n.map Int.ofNat).getD (-1)
def bytes (tag n : Nat) : Field :=
  match n with
  | 0 => none
  | 1 => some []
  | 2 => some [UInt8.ofNat tag]
  | 3 => some (List.replicate 256 (UInt8.ofNat tag))
  | 4 => some (List.replicate 255 (UInt8.ofNat tag))
  | _ => some (List.replicate 257 (UInt8.ofNat tag))

def triple (base n radix : Nat) : Fields :=
  ⟨bytes base (n%radix),bytes (base+1) ((n/radix)%radix),bytes (base+2) (n/(radix^2))⟩

def field : Field → Int
  | none => -1
  | some [] => 0
  | some (h::t) => ↑((1+t.length)*100+h.toNat)

def fields (x : Fields) := s!"{field x.uri} {field x.document} {field x.data}"

def record : Option Row → String
  | none => "-1 -1 0 -1 -1 -1"
  | some r => s!"{r.owner} {r.page} {b r.sponsored} {fields r.fields}"

def result (a : Attempt) :=
  let s := a.staged
  s!"{a.code} {record s.row} {opt s.member} {s.owners} {s.sponsored} {s.sponsorCount}"

def emit (name : String) (c : Config) (s : State) (act : Action) : IO Unit := do
  let x := match act with
    | .put f => f
    | .delete => {}
  let pre := match act with
    | .put f => preflight f
    | .delete => 0
  let attempt := match act with
    | .put f => set c s f
    | .delete => erase c s
  let left := s!"{name} {b c.fixEmpty} {b c.fixDirectory} {b c.supportSponsor} " ++
    s!"{c.baseReserve} {c.increment} {opt c.tailPage} {c.occupancy} " ++
    s!"{b s.account} {s.balance} {s.owners} {s.sponsored} {s.sponsoring} " ++
    s!"{b s.accountSponsored} {s.accountsFunded} {s.sponsorCount} " ++
    s!"{record s.row} {opt s.member} {fields x}"
  let need := if s.account then reserve c s else -1
  IO.println s!"{left}|{pre} {(run c s act).code} {need} {result attempt} {b (finalizes act attempt.code)}"

def config : Config := {baseReserve := 100,increment := 10}
def state : State := {owner := 7,owners := 4,balance := 150}
def request : Fields := {uri := some [41]}

def fieldsCases : IO Unit := do
  for fix in [false,true] do
    for i in [:216] do
      emit "C" {config with fixEmpty := fix} state (.put (triple 20 i 6))
  for old in [:64] do
    for i in [:64] do
      let s := {state with row := some ⟨7,0,triple 10 old 4,false⟩,member := some 0,balance := 0}
      emit "U" {config with tailPage := some 0,occupancy := 1} s (.put (triple 20 i 4))

def createCases : IO Unit := do
  for fix in [false,true] do
    for pageNo in [0,1,262142,262143,262144,2^64-2,2^64-1] do
      for size in [31,32] do
        for amount in ([149,150,151] : List Int) do
          let c := {config with fixDirectory := fix,tailPage := some pageNo,occupancy := size}
          emit "I" c {state with balance := amount} (.put request)
  for i in [:64] do
    let c := {config with supportSponsor := i.testBit 0}
    let s := {state with
      owners := if i.testBit 1 then 2^32-1 else 4
      sponsored := if i.testBit 2 then (if i.testBit 1 then 2^32-2 else 3) else 0
      sponsoring := if i.testBit 3 then 2^32-1 else 0
      accountsFunded := if i.testBit 4 then 2^32-1 else 2
      accountSponsored := i.testBit 5}
    for d in ([-1,0,1] : List Int) do
      emit "R" c {s with balance := reserve c s + d} (.put request)
  for x in [request,{uri := some []}] do
    for fix in [false,true] do
      emit "M" {config with fixEmpty := fix} {state with account := false} (.put x)

def removalCases : IO Unit := do
  emit "D" config state .delete
  for p in [0,1,2^64-1] do
    for occupancy in [1,2] do
      for m in [none,some p] do
        for account in [false,true] do
          for mode in [:3] do
            let c := {config with supportSponsor := mode > 0,tailPage := some p,occupancy}
            let s := {state with
              row := some ⟨7,p,request,mode == 2⟩
              member := m,account,sponsored := 1,sponsorCount := 2}
            emit "D" c s .delete

#eval show IO Unit from do
  fieldsCases
  createCases
  removalCases

end XRPL.DIDFixture
