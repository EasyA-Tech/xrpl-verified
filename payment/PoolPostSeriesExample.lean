import PoolPostSeries
import PoolPostExample

namespace XRPL.PoolPostSeriesExample
open PoolPostSeries PoolPostExample PoolFillExample PoolPostWords PoolPostRows

def first : Payment := ⟨market,cfg 165,source 75,PoolPaymentSample.ops,0,[7]⟩
def follow : Payment :=
  ⟨market,⟨⟨63,some 100,false,.payment,true,none⟩,true,true⟩,
    fun _ _ => ⟨fun _ => some 1,fun _ => none,fun _ =>
      ⟨true,⟨100,63⟩,3,[],1,false,1,false⟩⟩,PoolPaymentSample.ops,2,[7]⟩

def payments := [first,first,follow]
def last := finish before payments

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem second : attempt first (step first before) = none := by decide +kernel

theorem net_balance :
    net before payments = ⟨300,228⟩ ∧ last.payer.row.balance = 200 ∧
    last.pool.row.balance = 1300 ∧ last.tokens.balance = some 772 ∧
    last.receiver = 428 ∧ last.tokens.outstanding = 1200 := by decide +kernel

theorem valid : Bounded before := by
  unfold Bounded
  decide +kernel

theorem every : history before payments :=
  (series payments valid ⟨by decide,by decide⟩).2.1

theorem summary : Conserved before last ∧ Words before last 300 228 := by
  have v := cumulative payments valid ⟨by decide,by decide⟩
  exact ⟨v.1,by have eq := v.2.1; rw [net_balance.1] at eq; exact eq⟩

end XRPL.PoolPostSeriesExample
