import DelegateDispatch
import DelegatePolicy
import CredExample

/-! Ordinary fixture with a synthetic common request, verified across two rules inputs. -/
namespace XRPL.DelegateExample
open DelegateSet (Key Packet Row Facts key execute fail)
open DelegateDispatch (run evaluate)
open AmendmentTable (featurePriceOracle featurePermissionDelegationV1_1)

def reduced : Activation.Rules :=
  ⟨[],featurePermissionDelegationV1_1.id :: CredExample.rules.ledger⟩

def rules : Activation.Rules := ⟨[],featurePriceOracle.id :: reduced.ledger⟩

def request := CredExample.request
def facts : Facts := {}
def index : Key := (42,21)
def create : Packet := ⟨42,21,[52,60,65545]⟩
def update : Packet := ⟨42,21,[60,65546]⟩
def delete : Packet := ⟨42,21,[]⟩
def initial : Row := ⟨42,21,[52,60,65545],0,some 0,none⟩
def revised : Row := ⟨42,21,[60,65546],0,some 0,none⟩

theorem keys : key create = index ∧ key update = index ∧ key delete = index := by decide

theorem run_create : run rules request .valid create = 0 := by decide
theorem run_update : run rules request .valid update = 0 := by decide
theorem run_delete : run rules request .valid delete = 0 := by decide

theorem reduced_run : run reduced request .valid create = -299 ∧
    run reduced request .valid update = 0 ∧ run reduced request .valid delete = 0 := by decide

theorem created : execute rules create none facts = ⟨0,some initial,1⟩ := by decide
theorem updated : execute rules update (some initial) facts = ⟨0,some revised,0⟩ := by decide
theorem deleted : execute rules delete (some revised) facts = ⟨0,none,-1⟩ := by decide

theorem reduced_apply :
    evaluate reduced request .valid create (some initial) facts = fail (some initial) (-299) ∧
    evaluate reduced request .valid update (some initial) facts = ⟨0,some revised,0⟩ ∧
    evaluate reduced request .valid delete (some revised) facts = ⟨0,none,-1⟩ := by decide

theorem before :
    DelegateUtils.whole (some initial) 51 = 0 ∧ DelegateUtils.whole (some initial) 59 = 0 ∧
    DelegateUtils.granular (some initial) 0 = [65545] ∧
    DelegateUtils.whole (some initial) 0 = -85 := by decide

theorem after :
    DelegateUtils.whole (some revised) 51 = -85 ∧ DelegateUtils.whole (some revised) 59 = 0 ∧
    DelegateUtils.granular (some revised) 0 = [65546] ∧
    DelegateUtils.whole (some revised) 0 = -85 := by decide

theorem gate_change :
    Activation.typeGate rules 51 = some true ∧ Activation.typeGate reduced 51 = some false ∧
    Activation.typeGate reduced 59 = some true ∧ Activation.typeGate reduced 0 = some true ∧
    DelegatePolicy.eligible reduced (some initial) =
      some {initial with permissions := [60,65545]} := by decide


end XRPL.DelegateExample
