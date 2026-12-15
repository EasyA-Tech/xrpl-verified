import PaymentClaim
import PaymentRouteCase

/-! The same path execution followed by outer disposition.
    Successful invariant callbacks and metadata sizes below are fixtures. -/
namespace XRPL.PaymentSettlement
open PaymentDisposition PaymentRouteCase
open InvariantDispatch InvariantFallback

set_option maxRecDepth 8192

def cleanup : ResetSafety.Cleanup :=
  ⟨false,false,false,false,false,⟨none,.empty,0,false⟩,false,false⟩

def payer : ResetSafety.Input :=
  ⟨7,none,none,true,true,some 1000,none,0,.seq 5,cleanup⟩

def context : Context :=
  ⟨10,4,false,false,payer,
    ⟨standard 4,⟨0,0,standard 1⟩,⟨0,0,standard 1⟩,false,false,false,false⟩⟩

def ctx (k : Nat) :=
  if k = 40 then context else
    {context with config := {context.config with tests := standard 1}}

def at40 : PaymentApply.Result :=
  ⟨ApplyPayment.prepare rules (request 40) facts.common,0,false,some (FlowInterfaceIntegral.amount
    MptEndpointExample.token 40),some ⟨0,false,some (FlowInterfaceIntegral.amount
    MptEndpointExample.token 40),some ⟨0,FlowInterfaceIntegral.amount MptEndpointExample.token 44,
    FlowInterfaceIntegral.amount MptEndpointExample.token 40,4,[]⟩⟩,none,none⟩

def at41 : PaymentApply.Result :=
  ⟨ApplyPayment.prepare rules (request 41) facts.common,101,false,none,
    some ⟨101,false,none,some ⟨0,FlowInterfaceIntegral.amount MptEndpointExample.token 44,
      FlowInterfaceIntegral.amount MptEndpointExample.token 40,4,[]⟩⟩,none,none⟩

theorem results : outcome 40 = at40 ∧ outcome 41 = at41 := by
  unfold outcome
  rw [PaymentFlow.branch (apply_ready 40),PaymentFlow.branch (apply_ready 41),output,output]
  exact ⟨rfl,rfl⟩

theorem boundary (c : Context) (k : Nat) (upper : k ≤ 60) :
    Paid c (outcome k) ↔ k ≤ 40 ∧ CanKeep c := by
  rw [iff_paid,exact_threshold k upper]

theorem paid : resolve (ctx 40) (outcome 40) = .applied ⟨0,10,some .full,standard 4⟩ := by
  rw [results.1];rfl

theorem fee : resolve (ctx 41) (outcome 41) = .applied ⟨101,10,some .full,standard 1⟩ := by
  rw [results.2];rfl

theorem attempted (c : Context) (small : c.changes ≤ 5200)
    (drop : c.failHard = true ∨ c.retry = true) :
    resolve c (outcome 41) = .exclude 101 := by
  rw [results.2]
  exact PaymentClaim.exclusion (z:=at41) PaymentClaim.codes.1 small rfl drop

theorem charged : (ResetSafety.reset payer 10).write = some (some 990) ∧
    (resolve (ctx 41) (outcome 41)).burn false = 10 ∧
    (resolve (ctx 41) (outcome 41)).burn true = 0 := by
  rw [fee]
  exact ⟨rfl,rfl,rfl⟩

theorem invariant_replacement :
    let c := {context with config := {context.config with tests := throwing}}
    resolve c (outcome 40) = .applied ⟨147,10,some .protocolOnly,standard 1⟩ := by
  rw [results.1]
  rfl

theorem metadata_replacement :
    let c := {context with config := {context.config with firstLarge := true}}
    resolve c (outcome 40) = .applied ⟨145,10,some .protocolOnly,standard 1⟩ ∧
    resolve {c with config := {c.config with secondLarge := true}} (outcome 40) = .exclude (-181) := by
  rw [results.1]
  exact ⟨rfl,rfl⟩

end XRPL.PaymentSettlement
