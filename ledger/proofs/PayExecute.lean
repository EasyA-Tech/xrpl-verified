import PayCertificate

/-! Single transaction executable. All admission gates, the two possible
    metadata measurements and the protocol tuple run before receipt replay. -/
namespace XRPL.PayExecute
open PayInput (Case Ready context load)
open PayDispatch (retained blocked observed data code)
open StoredPayment (Crypto check)
open StoredPolicy (Fees)
open SHAMap (Tree)
open PaymentPacket (Packet)
open Settlement (Receipt)
open Activation (Rules)
open RootCodec (Row)
open InvariantFallback (Candidate)

def id (c : Case) := TxMap.txID SHAHalf.hash (.paid c.p)
def receipt (c : Case) : Receipt := if blocked c then .charged c.p c.p.fee else .paid c.p

def choose (p : Packet) (a : Candidate) : Receipt :=
  if a.code = 0 then .paid p else .charged p a.fee

def route (c : Case) : Option Candidate :=
  match ProtocolExecution.execute (context c) (data c) (observed c (id c) 0 false) with
  | .applied a => some a
  | _ => none

def build (rules : Rules) (e : Crypto) (f : Fees) (parent : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (p,x,y) ← check e f parent t bs
  let a ← route (load (fun _ => none) rules e parent t p x y)
  RootBuilder.build parent clock t [choose p a] (fun _ => a.code.toNat)

variable {c : Case} {e : Crypto} {f : Fees} {rules : Rules} {parent : Finality.Header}
  {clock : Seal.Timing} {t : Tree} {bs : List Nat} {p : Packet} {x y : Row}

theorem route_eq (h : Ready c) : route c = some (retained c) := by
  unfold route
  rw [PayDispatch.measured h]
  have run := PayDispatch.applied h
  unfold PayDispatch.outcome at run
  rw [run]

theorem choose_eq (c : Case) : choose c.p (retained c) = receipt c := by
  simp only [choose,retained,code,receipt]
  cases blocked c <;> rfl

theorem charge (c : Case) : Settlement.fee (receipt c) = c.p.fee := by
  unfold receipt
  split <;> rfl

theorem packet (c : Case) : Settlement.packet (receipt c) = c.p := by
  unfold receipt
  split <;> rfl

theorem txID (c : Case) : TxMap.txID SHAHalf.hash (receipt c) = id c := by
  unfold receipt
  split <;> rfl

theorem reject (no : check e f parent t bs = none) :
    build rules e f parent clock t bs = none := by simp [build,no]

theorem reduce (ok : StoredPayment.Accepted e f parent t bs p x y)
    (other : StateTable.Base) :
    let z := load other rules e parent t p x y
    build rules e f parent clock t bs =
      RootBuilder.build parent clock t [receipt z] (fun _ => (code z).toNat) := by
  have h := PayInput.accepted (fun _ => none) rules ok
  simp only [build,StoredPayment.check_iff.mpr ok,Option.bind_eq_bind,Option.some_bind,
    route_eq h]
  have r : receipt (load (fun _ => none) rules e parent t p x y) =
      receipt (load other rules e parent t p x y) := by
    simp only [receipt,blocked,load]
  have q : (retained (load (fun _ => none) rules e parent t p x y)).code =
      code (load other rules e parent t p x y) := by simp only [retained,code,blocked,load]
  have choose' : choose p (retained (load (fun _ => none) rules e parent t p x y)) =
      receipt (load other rules e parent t p x y) :=
    (choose_eq (load (fun _ => none) rules e parent t p x y)).trans r
  rw [choose',q]
end XRPL.PayExecute
