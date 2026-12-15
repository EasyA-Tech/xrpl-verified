import PaymentInput
import PaymentSettlement
import RootVector

/-! All service results and signature validity in this example are
    observations. Only the path field is decoded from wire bytes. -/
namespace XRPL.PaymentWireCase
open PaymentRouteCase
open PaymentSettlement (ctx)
open RouteSample (services)
open PathExamples (explicitPath)
open InvariantDispatch (standard)
set_option maxRecDepth 8192

def q : GateDispatch.Request :=
  ⟨{sig := {key := some RootVector.pub}},5,true,0,false,false,false⟩

def checks : PaymentAdmission.Checks :=
  ⟨q,.valid,none,⟨.success,.success,.success,.success,.success,.calculated 10,fun _ => 0,0,false⟩,
    {},5,5,.calculated 10,0⟩

def packet (k : Nat) := {request k with paths := none}

def sample (k : Nat) (bs : List Nat) :=
  PaymentInput.evaluate ledger services (packet k) checks facts (ctx k) bs

theorem enters :
    PaymentAdmission.enters rules (request 40) checks false = true ∧
    PaymentAdmission.enters rules (request 41) checks false = true := by decide

theorem decoded (k : Nat) (tail : List Nat) :
    sample k (PathField.encode explicitPath ++ tail) =
    some (PaymentAdmission.run rules (request k) checks (PaymentFlow.factory ledger services facts)
      (ctx k),tail) := by
  rw [sample,PaymentInput.evaluate,PathExamples.decoded]
  rfl

theorem paid (tail : List Nat) :
    sample 40 (PathField.encode explicitPath ++ tail) =
    some (some (.applied ⟨0,10,some .full,standard 4⟩),tail) := by
  rw [decoded,PaymentAdmission.run,show (ctx 40).retry = false from rfl,if_pos enters.1]
  exact congrArg (fun z => some (some z,tail)) PaymentSettlement.paid

theorem fee (tail : List Nat) :
    sample 41 (PathField.encode explicitPath ++ tail) =
    some (some (.applied ⟨101,10,some .full,standard 1⟩),tail) := by
  rw [decoded,PaymentAdmission.run,show (ctx 41).retry = false from rfl,if_pos enters.2]
  exact congrArg (fun z => some (some z,tail)) PaymentSettlement.fee

theorem truncated (k : Nat) : sample k [1,84] = none := rfl

end XRPL.PaymentWireCase
