import PipelineWitness
import Seal

/-! Three alternative runs of the same synthetic Payment. Hashes are
    parameters. The input is a test vector, and metadata is a dummy tag. -/
namespace XRPL.SealWitness
open SHAMap AccountJournal PaymentPacket Pipeline PipelineWitness Settlement
open Routing Closure History TxMap Seal
noncomputable section

def clean : Flags := ⟨false,false,false,false,false,false,false,true⟩
def large : Flags := {clean with firstLarge := true}
def twice : Flags := {large with lastLarge := true}
def item (obs : Flags) : Item := ⟨fixtureBytes,obs⟩
def paid : Receipt := .paid fixture
def charged : Receipt := .charged fixture 12

theorem decisions (f : Flags) :
    dispatch policy initial fixtureBytes f = some (select .success f) := by
  have inputs := inputs_of_payment applied
  have pass := (step_iff_success codec before.1 inputs).mpr ⟨_,successful_step⟩
  exact (dispatch_iff ..).mpr ⟨fixture,sender,receiver,inputs,by rw [pass]⟩

theorem three_routes :
    dispatch policy initial fixtureBytes clean = some .payment ∧
    dispatch policy initial fixtureBytes large = some .oversize ∧
    dispatch policy initial fixtureBytes twice = some (.exclude (-181) 2) :=
  ⟨decisions _,decisions _,decisions _⟩

theorem success :
    run policy initial [item clean] = some ([paid],finalState) := by
  have act : attempt policy initial (routed fixtureBytes .payment initial) =
      some (paid,finalState) := by
    simp [attempt,routed,Decision.route,successful_step,paid]
  rw [included (x := item clean) three_routes.1 act]
  rfl

theorem rejected :
    run policy initial [item twice] = some ([],initial) := by
  rw [excluded (x := item twice) three_routes.2.2]
  rfl

theorem fee_only :
    ∃ u, run policy initial [item large] = some ([charged],u) ∧
      u.supply = 5999988 ∧ readAt policy u (index 1) = some ⟨3999988,2,false⟩ ∧
      readAt policy u (index 2) = some receiver ∧ u.tree ≠ finalState.tree := by
  obtain ⟨out,done,packet,cost,burn,src,dst,_,ne⟩ :=
    FeeOnly.replace_payment codec before.1 applied
  have act : attempt policy initial (routed fixtureBytes .oversize initial) =
      some (charged,out.post) := by
    rw [FeeOnly.discard_independent policy initial finalState initial] at done
    simp [attempt,routed,Decision.route,done,packet,cost,charged]
    rfl
  refine ⟨out.post,?_,burn.trans after_step.2.2.2.1,src,dst,ne⟩
  rw [included (x := item large) three_routes.2.1 act]
  rfl

def parent (h : Hash) : Finality.Header :=
  ⟨100,6000000,zeroDigest,zeroDigest,root h initial.tree,990,1000,10,0⟩

def timing : Timing := ⟨1010,10,true⟩

def metadata : Meta
  | .paid _ => [0]
  | .charged .. => [145]

theorem origin (h : Hash) : Represents h (parent h) initial :=
  ⟨before.1,rfl,rfl⟩

theorem seal_run (h : Hash) {obs : Flags} {rs : List Receipt} {u : State}
    (ran : run policy initial [item obs] = some (rs,u)) (small : rs.length ≤ 1) :
    ∃ b, Sealed policy h metadata (parent h) timing initial [item obs] rs u [] b := by
  have sized : Sized metadata rs := by
    intro r _
    cases r <;> simp [metadata]
  have ids : IDs h rs := by
    intro r hr q hq _
    cases rs with
    | nil => simp at hr
    | cons x xs =>
      have short : xs = [] := by simpa using small
      simp [short] at hr hq
      rw [hr,hq]
  exact construct codec (origin h) (by change 100 + 1 < 256^4; decide) ran sized ids
    (by simp [Mutation.ready]) (by simp [separate]) timing

theorem successful_block (h : Hash) :
    ∃ b, Sealed policy h metadata (parent h) timing initial [item clean] [paid] finalState [] b ∧
      b.state = finalState ∧ b.header.seq.val = 101 ∧ b.header.drops.val = 5999988 ∧
      Finality.linked h b.header [parent h] ∧
      verifyProofPath (txHash h) (txID h paid) b.header.txs
        (proofFor (txHash h) b.tx (txID h paid)) = some (payload metadata paid) ∧
      verifyProofPath h (index 1) b.header.state (proofFor h b.state.tree (index 1)) =
        some (witness (index 1) senderNext) ∧
      verifyProofPath h (index 2) b.header.state (proofFor h b.state.tree (index 2)) =
        some (witness (index 2) receiverNext) := by
  obtain ⟨b,hb⟩ := seal_run h success (by decide)
  have tree : finalState.tree = b.state.tree := Option.some.inj hb.maintenance
  have state : b.state = finalState := (State.mk.injEq ..).mpr ⟨tree.symm,hb.supply⟩
  have eq := hb.represents.supply
  rw [state,after_step.2.2.2.1] at eq
  obtain ⟨tx,ac,_,_⟩ := commitments codec hb
  refine ⟨b,hb,state,hb.seq,by omega,(header_accounting hb).1,tx paid (.head _),?_,?_⟩
  · exact (ac 1).trans ((read_iff codec ..).mp after_step.2.1)
  · exact (ac 2).trans ((read_iff codec ..).mp after_step.2.2.1)

theorem replacement_block (h : Hash) :
    ∃ b u, Sealed policy h metadata (parent h) timing initial [item large] [charged] u [] b ∧
      b.header.drops.val = 5999988 ∧ b.state.tree ≠ finalState.tree ∧
      readAt policy b.state (index 1) = some ⟨3999988,2,false⟩ ∧
      readAt policy b.state (index 2) = some receiver := by
  obtain ⟨u,ran,burn,src,dst,ne⟩ := fee_only
  obtain ⟨b,hb⟩ := seal_run h ran (by decide)
  have tree : u.tree = b.state.tree := Option.some.inj hb.maintenance
  have state : b.state = u := (State.mk.injEq ..).mpr ⟨tree.symm,hb.supply⟩
  have eq := hb.represents.supply
  rw [state,burn] at eq
  refine ⟨b,u,hb,by omega,?_⟩
  rw [state]
  exact ⟨ne,src,dst⟩

theorem exclusion_block (h : Hash) :
    ∃ b, Sealed policy h metadata (parent h) timing initial [item twice] [] initial [] b ∧
      b.header.drops.val = 6000000 ∧ b.state = initial ∧ b.tx = .empty := by
  obtain ⟨b,hb⟩ := seal_run h rejected (by decide)
  have tree : initial.tree = b.state.tree := Option.some.inj hb.maintenance
  have state : b.state = initial := (State.mk.injEq ..).mpr ⟨tree.symm,hb.supply⟩
  have eq := hb.represents.supply
  rw [state] at eq
  change (6000000 : Int) = _ at eq
  have empty : Tree.empty = b.tx := Option.some.inj hb.transactions.done
  exact ⟨b,hb,by omega,state,empty.symm⟩

end

#print axioms three_routes
#print axioms success
#print axioms fee_only
#print axioms rejected
#print axioms successful_block
#print axioms replacement_block
#print axioms exclusion_block

end XRPL.SealWitness
