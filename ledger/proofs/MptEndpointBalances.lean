import MptEndpointExample
import MptEndpointLedger
import MptEndpointQuality

/-! Reconstruct the two-holder ledger at every call in the payment example. -/
namespace XRPL.MptEndpointBalances
set_option maxRecDepth 8192
open MptEndpointExample
open MptEndpointLedger (State send load)
open MptEndpointStrand (observe)
open FlowInterfaceExample (rules)

structure Balances where
  outstanding : Nat
  sender : Nat
  receiver : Nat
  deriving Repr, DecidableEq

def ledger : Nat → Balances
  | 0 => ⟨100,100,0⟩
  | 1 => ⟨160,100,60⟩
  | 2 => ⟨94,34,60⟩
  | 3 => ⟨56,56,0⟩
  | _ => ⟨96,56,40⟩

def current (i view : Nat) : State :=
  let b := ledger view
  ⟨some 100,b.outstanding,some (if i = 0 then b.sender else b.receiver)⟩

def auth : OfferAuth.View :=
  ⟨fun _ => some {},fun _ _ _ => none,fun _ _ => some ⟨false,none⟩,
   fun _ _ _ => some false,fun _ => none,CredAccess.initial,1000⟩

def rights : StepPolicyTransfer.View :=
  ⟨⟨fun _ => none,fun _ _ => some ⟨false,true,none⟩,fun _ => none⟩,
    fun _ _ => true,fun _ => none,fun _ _ _ => none⟩

def view : MptEndpointGuard.View :=
  ⟨auth,rights,⟨fun _ => none,fun _ _ => some 10000⟩,fun _ _ _ => false,fun _ _ _ => false⟩

def consistent (q : Strand.Request) :=
  let i := q.index
  let a := src i
  let f := a.load q
  let t := current i q.sandbox
  let z := observe src q
  let e := send true (i == 0) t z.amount.get
  let old := ledger q.sandbox
  let next := ledger z.sandbox
  (MptEndpointGuard.project rules view a.endpoint (load rules t id a.endpoint f) == f) &&
    (e.code == 0) && (e.state == current i z.sandbox) &&
    (if i = 0 then old.receiver == next.receiver else old.sender == next.sender) &&
    (next.outstanding == next.sender + next.receiver)

theorem projected : MptEndpointGuard.project rules view before (facts 0) = facts 0 ∧
    MptEndpointGuard.project rules view after (facts 1) = facts 1 := by decide

theorem checks :
    MptEndpoint.check before (facts 0) {} = (0,{direct0 := [token]}) ∧
    MptEndpoint.check after (facts 1) {direct0 := [token]} =
      (0,{direct0 := [token],direct1 := [token]}) := by decide

def calls : List Strand.Request :=
  [⟨1,.reverse,60,0,0,{},0⟩,⟨0,.reverse,66,1,0,{},1⟩,
    ⟨0,.forward,44,0,0,cache 66 66,2⟩,⟨1,.forward,44,3,0,cache 66 60,3⟩,
    ⟨0,.valid,44,0,0,cache 44 44,4⟩,⟨1,.valid,44,3,0,cache 44 40,5⟩]

theorem trace : executed.trace = calls := by rw [complete];rfl

theorem all_calls : ∀ q ∈ executed.trace, consistent q = true := by
  rw [trace,← List.all_eq_true]
  decide

theorem temporary : (ledger 1).outstanding > 100 ∧ (ledger 2).outstanding = 94 ∧
    (ledger 4).outstanding = 96 ∧ (ledger 4).sender = 56 ∧ (ledger 4).receiver = 40 := by decide

theorem receipt : ∃ v, executed.sandbox = some v ∧
    (ledger v).sender + executed.amount.pay = (ledger 0).sender ∧
    (ledger v).receiver = executed.amount.get ∧
    (ledger v).outstanding + (executed.amount.pay - executed.amount.get) =
      (ledger 0).outstanding := by
  rw [complete];exact ⟨4,rfl,rfl,rfl,rfl⟩

end XRPL.MptEndpointBalances
