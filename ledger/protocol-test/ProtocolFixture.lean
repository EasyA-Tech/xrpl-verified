import GuardExample
import ProtocolHistory
import ProtocolVault

/- Exercise the whole protocol tuple on synthetic journals. -/
namespace XRPL.ProtocolFixture
open GuardExample (original reset)
open ProtocolExecution (Request inputs)
open ProtocolExact (strip)
open AmendmentTable

def given (n : Nat) : ProtocolInputs.Data := {base := {prev := GuardExample.data n}}

def context (tx : Nat) : InvariantView.Context :=
  {GuardExample.x with tx := tx, rules := ⟨[],[fixCleanup3_1_3.id,fixCleanup3_4_0.id,
    featureSingleAssetVault.id,featureMPTokensV1.id,featureLendingProtocol.id,
    featureAMM.id,fixAMMv1_3.id,featureLendingProtocolV1_1.id,featureConfidentialTransfer.id]⟩}

def exampleRequest (large again dry : Bool) : Request :=
  ⟨0,2,false,false,(fun s => strip (if s = .original then original else reset)),
   large,again,dry,InvariantExample.payer 100⟩

def failures (x : InvariantView.Context) (d : ProtocolInputs.Data) (q : Request) :=
  let p := ProtocolExact.pass x d q.payer .original (q.journal .original) 0 2
  InvariantDispatch.protocol.filter (fun k => p.finalize k != some true)

def label (x : InvariantView.Context)
    (plan : InvariantCommit.Plan) (o : InvariantFallback.Outcome) :=
  match o with
  | .exclude code => s!"exclude {code}"
  | .negative => "negative"
  | .dryRun a => s!"dry {a.code} burn {o.burn false}"
  | .applied a =>
    let b := InvariantCommit.target x plan a
    let read := fun k => ((b k).map Accounting.held).getD (-1)
    s!"applied {a.code} burn {o.burn false} sender {read InvariantExample.sender} receiver {read InvariantExample.receiver}"

def trial (tx n : Nat) (large again dry : Bool) : IO Unit := do
  let x := context tx
  let d := given n
  let q := exampleRequest large again dry
  let result := ProtocolExecution.execute x d q
  let checked := InvariantRun.execute x (ProtocolView.compiled x d (inputs q))
  let name := label x (ProtocolView.model x d (inputs q)) result
  if name != label x (InvariantRun.build x (ProtocolView.compiled x d (inputs q))) checked then throw (IO.userError "mixed result")
  let tags := (failures x d q).map fun k => ((reprStr k).splitOn ".").getLast?.getD ""
  let list := String.intercalate "," tags
  IO.println s!"{tx} {n} {large} {again} {dry} [{list}] {name}"

#eval show IO Unit from do
  for (t,_) in gates do
    for n in [1000,1001] do
      for (first,second,dry) in [(false,false,false),(true,false,false),(true,true,false),(false,false,true)] do
        trial t n first second dry

end XRPL.ProtocolFixture
