import PoolPaymentCheck

namespace XRPL.PoolPaymentSample
open PoolFlow PoolCounter PoolOffer PoolOfferProduct PoolPaymentCheck

def p : Pool := ⟨.xrp,.mpt,42,1000,amounts 1000 1000⟩
def facts : Facts :=
  ⟨⟨.large330,.nearest⟩,true,fun _ => 1,fun _ _ => false,fun _ _ _ => none⟩
def start : Context := ⟨7,false,false,0⟩
def o := create p start p.initial (amounts 100000 990) 1
def u : Use := ⟨p,facts,p.initial,none,amounts 100 90⟩
def noCeil : CeilIn := fun _ _ _ _ _ => none

set_option maxHeartbeats 1500000 in
theorem priced : Priced start u := by
  refine ⟨o,1000,1000,100,false,false,noCeil,?_,rfl,.inr rfl,by decide,by decide,rfl,
    by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  all_goals decide +kernel

def ops : FlowCleanup.Query := ⟨fun _ _ => none,fun v _ => v⟩
def cfg : FlowRound.Config := ⟨⟨90,some 100,false,.payment,true,none⟩,true,true⟩
def response : FlowRound.Quote := ⟨true,⟨100,90⟩,1,[],1,false,1,false⟩
def observe (r : FlowRound.Request) : FlowRound.Quote := Id.run do
  let reject : FlowRound.Quote := ⟨false,⟨0,0⟩,r.view,[],0,false,1,false⟩
  let some cap := r.maximum | return reject
  let some (some offer) := PoolFlow.get p {start with multi := r.multi} facts p.initial none | return reject
  let some amount := limitIn facts.config.scale false offer offer.amounts
    (PoolSwap.integral cap) false noCeil | return reject
  return if consume offer amount != some (true,true) then reject
  else if PoolOffer.invariant facts.config offer amount != some true then reject
  else ⟨true,⟨amount.pay.mantissa.toNat,amount.get.mantissa.toNat⟩,
      r.view+1,[],1,false,offer.quality,false⟩

def source : FlowEngine.Observe :=
  fun _ _ => ⟨fun _ => some 1,fun _ => none,observe⟩
def fill : FlowEngine.Fill := ⟨⟨1,0,7,false,some 100,90⟩,response⟩
def evidence : Evidence := fun _ => [u]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem observed : observe fill.request = response := by decide +kernel

theorem saved_fill : (FlowEngine.execute cfg source ops 0 [7]).state.saved = [fill] := by
  decide +kernel

theorem supplied :
    All Priced evidence start (FlowEngine.execute cfg source ops 0 [7]).state.saved := by
  rw [saved_fill]
  refine ⟨True.intro,?_⟩
  intro a h
  have eq : a = u := List.mem_singleton.mp h
  subst a
  exact priced

theorem payment :
    count evidence [fill] = 1 ∧ Checked start u ∧
    (FlowEngine.execute cfg source ops 0 [7]).state.totals = ⟨100,90⟩ ∧
    PoolOffer.changed facts.config o u.amount = some (amounts 1100 910) := by
  have z := (PoolPaymentCheck.payment evidence cfg source ops 0 7 [7] supplied).2
  rw [saved_fill] at z
  exact ⟨rfl,z.2 u (by exact List.mem_singleton.mpr rfl),by decide +kernel,by decide⟩

end XRPL.PoolPaymentSample
