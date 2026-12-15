import LegacyMptPayment
import MptEndpointBalances

/-! Use the same 7 → 8 transfer, issuance 2/84, rate and balances as
the two-step MPTokensV2 example. This instance takes the direct branch. -/
namespace XRPL.LegacyMptExample
open LegacyMpt LegacyMptBridge LegacyMptSend
open AmendmentTable (fixCleanup3_5_0 fixMPTDeliveredAmount)
open MptEndpointExample (token)
open MptEndpointBalances (view ledger)

def rules : Activation.Rules := ⟨[],[fixCleanup3_5_0.id,fixMPTDeliveredAmount.id]⟩
def sheet : Sheet := ⟨some 100,100,some 100,some 0⟩
def t : Context := ⟨view,2,sheet,0,.nearest,none⟩
def packet : ApplyPayment.Packet :=
  {account := 7, destination := 8, amount := ⟨token,60,false,0⟩,
   sendMax := some ⟨token,44,false,0⟩, deliverMin := some ⟨token,40,false,0⟩,
   flags := 0x20000, payer := 7}
def x := PaymentApply.request packet
def charged := actual rules t x
def common : ApplyPayment.Facts := {src := some {},dst := some {}}

theorem bound : LegacyMptPayment.Bound rules packet t := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · unfold LegacyMptPayment.Valid; decide
  · unfold LegacyMptPayment.Valid; decide
  · intro y h
    cases Option.some.inj h
    unfold LegacyMptPayment.Valid; decide
  · unfold Activation.Active; decide
  · unfold Activation.Active; decide

theorem projected : rate x (read rules t x) = 1100000000 ∧ gate x (read rules t x) = 0 ∧
    quote (ofRules rules) x (read rules t x) = .deliver 40 := by decide +kernel

theorem trace : charged =
    ⟨⟨0,false,some 40,true,some 40⟩,⟨some 100,96,some 56,some 40⟩,
      some ⟨0,⟨some 100,96,some 56,some 40⟩,some ⟨40,0,0⟩,some ⟨44,100,-40⟩⟩⟩ := by
  decide +kernel

theorem same_final : charged.state.outstanding = (ledger 4).outstanding ∧
    charged.state.source = some (ledger 4).sender ∧
    charged.state.destination = some (ledger 4).receiver := by rw [trace]; decide

theorem combined (paths : PaymentBranch.Facts) :
    let f := LegacyMptPayment.bind rules t packet ⟨common,{},paths⟩
    let z := PaymentApply.run rules packet f
    PaymentApply.Accepted z ∧ z.delivered = some ⟨token,40,false,0⟩ ∧
      z.legacy = some charged.result ∧ z.native = none ∧ z.ripple = none := by
  let f : PaymentApply.Facts := ⟨common,{},paths⟩
  have p : (ApplyPayment.prepare rules packet f.common).code = 0 := rfl
  have l : PaymentChoice.old rules packet (LegacyMptPayment.bind rules t packet f) = charged.result :=
    LegacyMptPayment.legacy bound f
  dsimp only
  rw [PaymentChoice.legacy_run (f := LegacyMptPayment.bind rules t packet f) p
    (LegacyMptPayment.route bound),l,trace]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem short :
    let poor := {t with state := {sheet with source := some 30, outstanding := 30}}
    let y := actual rules poor x
    y.result = ⟨101,false,some 40,false,none⟩ ∧ y.state = poor.state ∧
    y.sandbox = some ⟨159,⟨some 100,70,some 30,some 40⟩,some ⟨40,0,70⟩,none⟩ := by
  decide +kernel

theorem misses_minimum :
    (actual rules t {x with minimum := some 41}).result = stop 101 := by decide +kernel

theorem issue :
    (actual rules t {x with source := 84}).result = ⟨101,false,some 44,false,none⟩ := by
  decide +kernel

theorem older :
    LegacyMptNumber.divide ⟨⟨.small,.nearest⟩,false⟩ 44 1100000000 = some 40 ∧
    LegacyMptNumber.multiply ⟨⟨.large330,.nearest⟩,false⟩ 40 1100000000 = some 44 ∧
    LegacyMptNumber.divide ⟨⟨.small,.nearest⟩,true⟩ 44 1100000000 = some 40 ∧
    LegacyMptNumber.divide ⟨⟨.small,.nearest⟩,false⟩ (2^63-1) 1100000000 = none := by
  decide +kernel

end XRPL.LegacyMptExample
