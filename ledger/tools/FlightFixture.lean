import CommonFlight
import Catalog

/-! Executable test oracle for the pinned native slices. No proof relies on #eval. -/
namespace XRPL.FlightFixture
open CommonFlight

def bools := [false,true]
def b (v : Bool) : Nat := if v then 1 else 0
def opt (x : Option Nat) : Int := x.map Int.ofNat |>.getD (-1)

def row0 (group : String) (t n : Nat) (m : Option Nat) (z : Bool) (f mask : Nat) : IO Unit :=
  IO.println s!"{group} {t} {n} {opt m} {b z} {f} {mask} {preflight0 t n m z f mask}"

def networks : IO Unit := do
  for t in [0,71,100,101,102] do
    for n in [0,1,1023,1024,1025,1026,4294967295] do
      for m in [none,some 0,some 1023,some 1024,some 1025,some 4294967295,some n].eraseDups do
        for z in bools do
          for f in [0,1,0x40000000,0x80000000,0xffffffff] do
            for mask in [0,1,0x40000000,0x3ff0ffff,0xffffffff] do
              row0 "N" t n m z f mask
  for t in Catalog.transactions do
    for f in [0,0x40000000] do row0 "T" t 1025 none false f 0
  for i in [:32] do
    for k in [:32] do row0 "F" 0 1024 none false (2^i) (2^k)

def octets (tag n : Nat) := tag :: List.replicate (n - 1) 0
def marked := 237 :: 1 :: List.replicate 31 0
def observedWeak (xs : List Nat) : Bool := xs == marked
def shape : Nat → Option (List Nat)
  | 0 => none
  | 1 => some []
  | 2 => some (octets 2 33)
  | 3 => some (octets 237 33)
  | 4 => some marked
  | 5 => some (octets 4 33)
  | _ => some (octets 3 32)

def sigBytes : Nat → Option (List Nat)
  | 0 => none
  | 1 => some []
  | _ => some [1]

def people (s : Nat) : Option (List Signer) :=
  let first : Signer := ⟨(shape 2).getD [],some []⟩
  match s with
    | 0 => none
    | 1 => some []
    | 2 => some [⟨[],none⟩]
    | _ => some [first,⟨(shape ((s-3)/3+2)).getD [],sigBytes ((s-3)%3)⟩]

def signing (k t s : Nat) : Sig := ⟨shape k,sigBytes t,people s⟩

def signatures : IO Unit := do
  for tag in [:256] do
    for n in [32,33,34] do
      let obj : Sig := {key := some (octets tag n)}
      IO.println s!"P {tag} {n} {keys true false observedWeak obj}"
  for k in [:7] do
    for t in [:3] do
      for s in [:18] do
        let obj := signing k t s
        for cleanup in bools do
          for nested in bools do
            let ret := keys cleanup nested observedWeak obj
            IO.println s!"K {k} {t} {s} {b cleanup} {b nested} {ret}"
        for dry in bools do
          IO.println s!"S {k} {t} {s} {b dry} {(simulation dry obj).getD 999}"

def sponsorRow (g : String) (kind : Nat) (enabled cleanup inBatch : Bool)
    (a f : Option Nat) (k : Nat) : IO Unit := do
  let ctx : Context := {
    sponsor := enabled, cleanup35 := cleanup, weak := observedWeak}
  let tx : Tx := {
    kind, src := 7, flags := if inBatch then 0x40000000 else 0,
    sponsor := a, sponsorFlags := f,
    sponsorSig := if k == 0 then none else some (signing (k-1) 0 1)}
  let args := s!"{g} {kind} {b enabled} {b cleanup} {b inBatch} {opt a} {opt f} {k}"
  IO.println s!"{args} {sponsor ctx tx}"

def sponsors : IO Unit := do
  for t in Catalog.transactions do
    for f in [1,2,3] do sponsorRow "R" t true true false (some 8) (some f) 0
  for t in [0,7] do
    for enabled in bools do
      for cleanup in bools do
        for inBatch in bools do
          for a in [none,some 7,some 8] do
            for f in [none,some 0,some 1,some 2,some 3,some 4,some 0xffffffff] do
              for k in [:8] do sponsorRow "H" t enabled cleanup inBatch a f k

def firstStage : IO Unit := do
  for i in [:8] do
    for d in [none,some 7,some 9] do
      let ctx : Context := {
        permission := i.testBit 0,delegable := i.testBit 1,granular := i.testBit 2}
      let tx : Tx := {
        src := 7,delegate := d}
      IO.println s!"D {i} {opt d} {preflight1 ctx tx}"
  for n in ([-9223372036854775807,-1,0,1,10^17-1,10^17,10^17+1,9223372036854775807] : List Int) do
    for native in bools do
      let tx : Tx := {
        src := 7,fee := if native then some n else none}
      IO.println s!"E {b native} {n} {preflight1 {} tx}"
  for seq in [0,1,4294967295] do
    for t in [none,some 0,some 1,some 4294967295] do
      for prior in bools do
        let tx : Tx := {
          src := 7,ticket := seq == 0 && t.isSome,accountTxnID := prior}
        IO.println s!"Q {seq} {opt t} {b prior} {preflight1 {} tx}"
  for i in [:1024] do
    let hit := i.testBit
    let ctx : Context := {
      network := 1025,permission := !hit 0,delegable := true,
      cleanup35 := true,batch := !hit 6,parent := !hit 7,sponsor := true,weak := observedWeak}
    let tx : Tx := {
      src := if hit 2 then 0 else 7,delegate := some 9,
      txNetwork := some (if hit 1 then 1024 else 1025),fee := some (if hit 3 then -1 else 1),
      sig := signing (if hit 4 then 4 else 2) 0 0,ticket := hit 5,accountTxnID := true,
      flags := 0x40000000,sponsor := some 8,sponsorFlags := some (if hit 8 then 0 else 1),
      arrayOK := !hit 9}
    IO.println s!"A {i} {preflight1 ctx tx}"
  for i in [:32] do
    let ctx : Context := {
      batch := i.testBit 0,parent := i.testBit 1,cleanup35 := i.testBit 2}
    let tx : Tx := {
      src := 7,flags := if i.testBit 3 then 0x40000000 else 0,arrayOK := i.testBit 4}
    IO.println s!"B {i} {preflight1 ctx tx}"

def universalRow (gate : Bool) (depth nest : Nat) (a : Amount) (args : String) : IO Unit := do
  let ctx : Context := {
    cleanup32 := gate}
  let tx : Tx := {
    inspected := [(0,.other),(1,.xrp 1)] ++
      (List.range (depth-1)).map (fun d => (d+1,.other)) ++ [(depth,a)]}
  IO.println s!"U {b gate} {depth} {nest} {args} {preflightUniversal ctx tx}"

def universal : IO Unit := do
  for gate in bools do
    for depth in [1,2,9,10,11,12] do
      for nest in (if depth == 1 then [0] else [0,1,2]) do
        let row := universalRow gate depth nest
        row .other "O"
        for n in ([-10^17-1,-10^17,-1,0,1,10^17,10^17+1] : List Int) do
          row (.xrp n) s!"X {n}"
        for neg in bools do
          for e in ([-1,0,1] : List Int) do
            for m in [0,1,2^63-1,2^63,2^64-1] do
              row (.mpt neg e m) s!"M {b neg} {e} {m}"

def observedValidity : Nat → Validity
  | 0 => .sigBad
  | 1 => .sigGoodOnly
  | _ => .valid

def remaining : IO Unit := do
  for i in [:16] do
    for v in [:3] do
      for k in [0,2] do
        for t in [:3] do
          for s in [0,1,3,5] do
            let ctx : Context := {
              dry := i.testBit 0,batch := i.testBit 1,
              parent := i.testBit 2,validity := observedValidity v}
            let tx : Tx := {
              flags := if i.testBit 3 then 0x40000000 else 0,sig := signing k t s}
            IO.println s!"V {i} {v} {k} {t} {s} {preflight2 ctx tx}"
  for f in [:3] do
    for i in [:64] do
      let hit := i.testBit
      let ctx : Context := {
        txFeature := f != 2,extraFeatures := !hit 0,cleanup32 := true,
        validity := if hit 4 then .sigBad else .valid}
      let tx : Tx := {
        src := if hit 1 then 0 else 7,
        inspected := [(0,.other),(1,.xrp (if hit 2 then 10^17+1 else 0))]}
      let specific := if hit 3 then -297 else 0
      let post := if hit 5 then -282 else 0
      IO.println s!"I {f} {i} {invoke ctx tx specific post}"

#eval show IO Unit from do
  networks
  signatures
  sponsors
  firstStage
  universal
  remaining

end XRPL.FlightFixture
