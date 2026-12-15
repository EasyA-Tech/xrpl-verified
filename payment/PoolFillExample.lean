import PoolFillPublish
import PoolPaymentSample

namespace XRPL.PoolFillExample
open PoolFillReplay PoolFillPublish
open PoolPaymentSample (p facts ops)
open PoolSwapSequence (Reserves)

def market : Market := ⟨p,facts,fun _ => none,7⟩
def start : Reserves := ⟨1000,1000⟩
def cfg (target : Nat) : FlowRound.Config := ⟨⟨target,some 200,false,.payment,true,none⟩,true,true⟩
def source (second : Nat) : FlowEngine.Observe :=
  fun serial view => ⟨fun _ => some 1,fun _ => none,fun _ =>
    ⟨true,⟨100,if serial = 1 then 90 else second⟩,view+1,[],1,false,1,false⟩⟩
def run (target second : Nat) := FlowEngine.execute (cfg target) (source second) ops 0 [7]
def result (target second : Nat) :=
  FlowFinish.publish 0 (FlowEngine.output (cfg target).terms (run target second))
def check (target second : Nat) :=
  settle market start (cfg target).terms (run target second)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem paid :
    (run 165 75).state.saved.length = 2 ∧ result 165 75 = ⟨0,⟨200,165⟩,2,[]⟩ ∧
    check 165 75 = some ⟨1200,835⟩ := by decide +kernel

theorem stale :
    (run 180 90).state.saved.length = 2 ∧ result 180 90 = ⟨0,⟨200,180⟩,2,[]⟩ ∧
    check 180 90 = none := by decide +kernel

theorem short :
    (run 166 75).state.saved.length = 2 ∧ result 166 75 = ⟨101,⟨200,165⟩,0,[]⟩ ∧
    check 166 75 = some start := by decide +kernel

theorem continuous :
    PoolFillTotals.Chain market start (run 165 75).state.saved ⟨1200,835⟩ := by
  have h := publish market (cfg 165) (source 75) ops 0 [7] start ⟨1200,835⟩
    ⟨by decide,by decide⟩ paid.2.2
  exact (h.2.2.2 (by decide +kernel)).2.1

end XRPL.PoolFillExample
