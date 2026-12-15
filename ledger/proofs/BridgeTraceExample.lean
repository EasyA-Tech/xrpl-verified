import BridgeCrossing

/-! Two ordinary claims across synthetic ledgers. The signature primitive
    returns a test Boolean. This fixture tests accounting and control flow. -/
namespace XRPL.BridgeTraceExample
open BridgeSetup (Spec)
open BridgeSource (Packet)
open BridgeTransfer (Accounts drops)
open BridgeSigned (Item Command run paid)
open BridgeCrossing (reports locked claimed)

def spec : Spec := ⟨1,2,⟨0,0⟩,⟨0,0⟩⟩
def transfer : BridgeTransfer.Env := ⟨20,17,fun _ _ => 10,fun _ _ => false⟩
def witness : BridgeWitness.Env :=
  ⟨2,fun a => if a = 3 ∨ a = 4 then some 1 else none,fun _ => none⟩
def policy : BridgePath.Policy :=
  ⟨false,7,fun _ => .ok witness,transfer,BridgeShare.divide true,
    fun _ => 30,fun _ _ => some 8,fun _ _ _ => true⟩

def oracle (answer : Bool) : SignedClose.Primitives :=
  ⟨fun k => k[1]?.getD 0,fun _ _ _ => false,fun _ _ _ => answer⟩

def initial : Accounts := fun k =>
  if k = 2 then some {balance := 400,sequence := 1}
  else if k = 5 then some {balance := 50,sequence := 1,restricted := true}
  else if k = 3 ∨ k = 4 then some {balance := 10,sequence := 1}
  else none

def origin : Accounts := fun k =>
  if k = 1 then some {balance := 20,sequence := 1}
  else if k = 7 then some {balance := 360,sequence := 1}
  else none

def store := BridgePath.store spec (BridgeSigned.start origin) {policy with localLock := true}
def first : BridgeCommitments.Tx := ⟨1,7,some 6,100,360,transfer,store⟩
def second : BridgeCommitments.Tx := ⟨2,7,some 5,80,260,transfer,store⟩
def remote := BridgeCommitments.run spec origin [first,second]

def packet (k signer : Nat) : Packet :=
  ⟨k,7,signer,0xed :: List.replicate 32 signer,List.replicate 64 0,signer,
    if k = 1 then 100 else 80,true,some (if k = 1 then 6 else 5)⟩
def submit (k signer : Nat) : Item := (policy,.witness false (packet k signer))
def allocate : Item := (policy,.reserve ⟨5,7,7,true,true⟩ 50)
def direct : Item := (policy,.owner ⟨2,5,5,80,false⟩)
def firstSet := [allocate,submit 1 3,submit 1 4]
def secondSet := [allocate,submit 2 3,submit 2 4]
def pending := firstSet ++ secondSet
def items := pending ++ [direct,submit 1 4,direct]
def exec (ins : List Item) := run (oracle true) spec initial ins
def early := exec pending
def final := exec items

theorem commits :
    remote.1 = [reports (packet 1 3),reports (packet 2 4)] ∧
    locked remote.1 = 180 ∧ drops remote.2 1 = 200 ∧ drops remote.2 7 = 180 := by decide

theorem refused :
    ((run (oracle false) spec initial firstSet).1.map BridgePost.Outcome.code) =
      [0,-259,-259] := by decide

theorem waiting :
    early.1.map BridgePost.Outcome.code = [0,0,0,0,0,0] ∧
    early.1.map BridgePost.Outcome.edit =
      [.allocate 1,.amend 1,.consume 1,.allocate 2,.amend 2,.amend 2] ∧
    claimed early.1 = 100 ∧ drops early.2.balances 6 = 100 ∧
    drops early.2.balances 5 = 44 ∧ drops early.2.balances 2 = 300 ∧
    ((early.2.ids.slots 2).map (fun r => r.votes.map BridgeWitness.Vote.signer)) = some [3,4] := by
  decide

theorem complete :
    final.1.map BridgePost.Outcome.code = [0,0,0,0,0,0,0,171,171] ∧
    (paid final.1).map Prod.fst = [1,2] ∧ claimed final.1 = 180 ∧
    drops final.2.balances 2 = 220 ∧ drops final.2.balances 5 = 118 ∧
    drops final.2.balances 3 = 16 ∧ drops final.2.balances 4 = 16 ∧
    final.2.ids.slots 1 = none ∧ final.2.ids.slots 2 = none := by decide

theorem fit : BridgeSigned.Fits spec items := by
  intro d clean x h
  simp [items,pending,firstSet,secondSet,allocate,submit,direct] at h
  rcases h with h|h|h|h|h <;> obtain ⟨_,_,rfl⟩ := h <;>
    simp [packet,BridgeSource.Width,NativeWire.fitsAccount,FlightKey.Bytes,spec]

theorem small : BridgeCrossing.Budget [3] items := by
  intro a h k e hit
  have same : a.1 = policy := by
    simp [items,pending,firstSet,secondSet] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  rw [same] at hit
  change Except.ok witness = Except.ok e at hit
  cases hit
  exact (by decide : (1 : Nat) < 2)

theorem factual : BridgeCrossing.Truthful (oracle true) spec items [3] remote.1 := by
  intro d clean x mem _ _ _ _
  rw [commits.1]
  simp [items,pending,firstSet,secondSet,allocate,submit,direct] at mem
  rcases mem with h|h|h|h|h <;> obtain ⟨_,_,rfl⟩ := h <;>
    first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self

theorem funded : claimed final.1 ≤ locked remote.1 ∧
    ((paid final.1).map Prod.fst).Nodup ∧
    ∀ k i, (k,i) ∈ paid final.1 → ∃ e ∈ remote.1, BridgeCrossing.Matches spec k i e ∧
      ∃ before after, BridgeCommitments.Transfer spec before after e :=
  BridgeCrossing.combined fit
    (show BridgeCommitments.run spec origin [first,second] = (remote.1,remote.2) from rfl)
    (show run (oracle true) spec initial items = (final.1,final.2) from rfl) small factual

end XRPL.BridgeTraceExample
