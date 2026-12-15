import PoolPostPayment
import PoolFillExample

namespace XRPL.PoolPostExample
open PoolFillExample PoolPostRows PoolPostPayment

def xrp (balance : Nat) : XrpEndpointSend.State :=
  ⟨⟨true,false,false,0,0,0,0,balance,0,0⟩,none,[],[],false⟩

def before : Rows :=
  ⟨xrp 500,xrp 1000,⟨some 2000,1200,some 1000⟩,200⟩

def pay (r : Rows) (target second : Nat) := commit market r (cfg target).terms (run target second)
def attempt (r : Rows) := postResult market r (cfg 165).terms (run 165 75)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem paid_rows :
    let z := pay before 165 75
    attempt before = some z ∧
    z.payer.row.balance = 300 ∧ z.pool.row.balance = 1200 ∧
    z.tokens.balance = some 835 ∧ z.receiver = 365 ∧ z.tokens.outstanding = 1200 := by
  decide +kernel

theorem paid_conserved : Conserved before (pay before 165 75) :=
  conserved market before _ _

theorem insufficient :
    let r := {before with payer := xrp 199}
    attempt r = none ∧ pay r 165 75 = r := by decide +kernel

theorem declined :
    pay before 180 90 = before ∧ pay before 166 75 = before := by decide +kernel

theorem missing :
    let r := {before with tokens := {before.tokens with maximum := none}}
    attempt r = none ∧ pay r 165 75 = r := by decide +kernel

end XRPL.PoolPostExample
