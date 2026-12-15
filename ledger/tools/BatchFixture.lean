import BatchExecution

namespace XRPL.BatchFixture
open BatchExecution

def expand : Nat → Nat → List Int
  | 0, _ => []
  | len+1, index =>
    (if index % 3 = 0 then 0 else if index % 3 = 1 then 104 else -99) ::
      expand len (index/3)

def label : Verdict → Nat
  | .success => 0
  | .fail => 1
  | .retry => 2

def line (bits size index : Nat) (code : Int) (applied batch : Bool) : IO Unit := do
  let some behavior := mode bits | throw (IO.userError "unknown mode")
  let xs := expand size index
  let event := Event.mk code applied
  let hit := applied && tes event && batch
  let out := outer trial behavior 7 batch ⟨event,8⟩ xs
  let audit := if hit then run behavior trial 8 xs else empty 8
  IO.println s!"{bits} {size} {index} {code} {applied.toNat} {batch.toNat} {label out.1} {out.2} {audit.events.length} {(merge audit).toNat}"

#eval show IO Unit from do
  for bits in [65536,131072,262144,524288] do
    for size in [2:9] do
      for ix in [0:3^size] do
        line bits size ix 0 true true
  for applied in [false,true] do
    for code in [0:658] do
      line 65536 2 0 ((code : Int)-400) applied false
  for code in [104,139,148,199,0,-99,-199,-299,-399] do
    for applied in [true,false] do
      if code != 0 || !applied then line 131072 2 1 code applied true

end XRPL.BatchFixture
