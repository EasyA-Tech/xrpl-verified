import InvariantAMM

/-! Synthetic normal-return verdicts. The native comparison receives only
    the fields on the left side of each vertical bar. -/
namespace XRPL.AMMFixture
open InvariantAMM
open AmendmentTable

def unit : Int := 1000000000000000

structure Entry where
  prior : Nat := 0
  terminal : Nat := 121
  gone : Bool := false
  old : Int := 0
  value : Int := 0
  flags : Nat := 0
  marker : Bool := false
  currency : Nat := 1

def iou (n : Int) : ClawAmount.Decimal := AMMNumber.toLP .nearest
  {negative := decide (n < 0),mantissa := BitVec.ofNat 64 n.natAbs, exponent := -15}

def row (x : Entry) : Row :=
  (SHAMap.zeroDigest,
   ⟨⟨if x.prior == 0 then none else some .other,.other,x.gone⟩,
    {oldOther := x.prior,newOther := x.terminal}⟩,
   {flags := BitVec.ofNat 32 x.flags,hasAMM := x.marker,account := 7,
    oldLP := ⟨1,iou x.old⟩,newLP := ⟨BitVec.ofNat 160 x.currency,iou x.value⟩})

def rules (n : Nat) : Activation.Rules :=
  let ids := [fixAMMv1_3.id,fixCleanup3_3_0.id,fixCleanup3_5_0.id,featureMPTokensV2.id]
  ⟨[],(ids.zipIdx.filter fun i => n.testBit i.2).map Prod.fst⟩

def config (x y z : Nat) : Env :=
  { hash := fun _ => SHAMap.zeroDigest
    assets := (.xrp,.issued 8 1), amounts := (.xrp,.mpt 2)
    view := {
      root := fun _ => some {drops := x,amm := true},
      reserve := 2, trustLine := fun _ => some (AMMNumber.toLP .nearest (AMMPool.integral y)),
      token := fun _ => some (BitVec.ofNat 64 z)}
    math := {} }

def b (v : Bool) : Nat := if v then 1 else 0
def describe (v : Entry) :=
  s!"{v.prior} {v.terminal} {b v.gone} {v.old} {v.value} {v.flags} {b v.marker} {v.currency}"

def change (x y : Int) : Entry := {prior := 121, old := x*unit,value := y*unit}
def gone (x : Int) : Entry := {prior := 121,gone := true,old := x*unit}
def fresh (x : Int) : Entry := {value := x*unit}

def scenarios : List (List Entry) :=
  [[],[fresh 8],[fresh 6],[fresh 0],[fresh (-1)],[change 8 6],[change 6 8],[change 6 6],
   [change 6 0],[change 0 0],[change 6 (-1)],[gone 0],[gone 1],[gone 1,gone 0],[gone 0,gone 1],
   [fresh 0,gone 1],[gone 0,fresh 8],[change 8 6,gone 0],[gone 0,change 6 8],
   [change 6 8,change 8 6],[change 8 6,fresh 8],[change 6 6,{terminal := 97,marker := true}],
   [change 6 6,{terminal := 114,flags := 16777216}],
   [change 6 6,{terminal := 127,flags := 4}],
   [change 6 6,{terminal := 114,flags := 4},{terminal := 97},{terminal := 127,flags := 16777216}],
   [change 6 6,{terminal := 97,marker := true,gone := true,prior := 97}],
   [{change 6 6 with currency := 2}],[{change 6 6 with terminal := 97}],
   [{change 6 6 with value := 6*unit+40000}],[{change 6 6 with value := 6*unit+80000}],
   [change 8 5],[change 6 5,{terminal := 114,flags := 16777216}],[change 4 5]]

def emit (n x y z : Nat) (events : List Entry) : IO Unit := do
  let rs := events.map row
  let inputs := String.intercalate " " (events.map describe)
  let cfg := config x y z
  let r := rules n
  for tx in [0,7,17,31,35,36,37,38,39,40,1] do
    for rc in ([0,169,104] : List Int) do
      let ok := b (check r tx rc cfg rs)
      IO.println s!"{n} {tx} {rc} {x} {y} {z} {events.length} {inputs}|{ok}"

#eval show IO Unit from do
  for n in [:16] do
    for events in scenarios do
      emit n 4 9 16 events
    for events in [[change 8 6],[change 8 5],[change 4 5],[fresh 5],
        [change 6 5,{terminal := 114,flags := 16777216}]] do
      emit n 40000 90000 16 events
    emit n 0 0 0 [fresh 0]
    emit n 4 0 0 [fresh 0]
    emit n 4 9 3 [{value := 3464101615137754}]
    emit n 4 9 3 [{value := 3464101615137755}]

end XRPL.AMMFixture
