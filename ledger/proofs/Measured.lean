import Record
import Footprint
import SealWitness

/- The successful synthetic example now has an indexed metadata envelope
   built from two concrete modified account records. -/
namespace XRPL.Measured
open Pipeline PipelineWitness AccountJournal PaymentPacket SHAMap Footprint
open Settlement Seal SealWitness TxMap
open scoped Classical
noncomputable section

def word (width value : Nat) : Word width :=
  let xs := bytes (NativeWire.putBE width value)
  ⟨xs.toArray,by simp [xs,bytes]⟩

def fieldsOf (address : Nat) (a : Account) : Values :=
  ⟨word 4 (if a.passwordSpent then 65536 else 0), word 4 a.sequence,
    word 4 0, word 8 (NativeWire.nativeWord a.balance), word 20 address⟩

def modify (address : Nat) (old cur : Account) : Change :=
  ⟨word 32 address, some ⟨word 4 99, word 32 (address+100)⟩,
    fieldsOf address old, fieldsOf address cur⟩

def src := modify 1 sender senderNext
def dst := modify 2 receiver receiverNext
def replacement := modify 1 sender ⟨3999988,2,false⟩

theorem ordinary : Ordinary src ∧ Ordinary dst ∧ Ordinary replacement := by
  exact ⟨⟨rfl,rfl,Or.inl rfl⟩,⟨rfl,rfl,Or.inr rfl⟩,⟨rfl,rfl,Or.inl rfl⟩⟩

theorem rows (i code : Nat) :
    (Footprint.raw i code [src,dst]).length = 291 ∧ (Footprint.raw i 145 [replacement]).length = 151 := by
  rw [payment_exact i code ordinary.1 ordinary.2.1,reset_exact i 145 ordinary.2.2]
  unfold FullChange
  decide

def input : Record.Candidate :=
  ⟨fixtureBytes,clean,nodes [src,dst],nodes [replacement]⟩

theorem item_eq : Record.item input = item clean := by
  have h := rows 0 0
  simp only [Footprint.raw,Metadata.length_encode] at h
  have a : ¬918733 < (nodes [src,dst]).length := by omega
  have b : ¬918733 < (nodes [replacement]).length := by omega
  simp [input,Record.item,Record.observations,Metadata.measure,a,b,item,clean]

def logMark : Record.Mark := ⟨paid,0,nodes [src,dst]⟩

theorem captured : Record.Log policy initial [input] [logMark] finalState := by
  have h := Routing.inputs_of_payment applied
  have pass := (Routing.step_iff_success codec before.1 h).mpr ⟨_,successful_step⟩
  have measured : Record.observations input = clean := congrArg Closure.Item.observations item_eq
  have eq : Record.mark input (Routing.localResult policy initial fixture sender receiver) paid = logMark := by
    rw [pass,Record.mark,measured]
    have size := (rows 0 0).1
    rw [Footprint.raw,Metadata.length_encode] at size
    have small : ¬918733 < (nodes [src,dst]).length := by omega
    simp only [input,Metadata.selectedNodes,if_neg small]
    rfl
  rw [← eq]
  refine .keep h ?_ (.nil _)
  rw [measured,pass]
  have choice : Routing.select .success clean = .payment := rfl
  rw [choice]
  simp [input,attempt,Routing.routed,Routing.Decision.route,successful_step,paid]

def precise := Record.labels [logMark]

theorem metadata_exact : Metadata.decode (precise paid) = some (0,0,nodes [src,dst]) ∧
    (precise paid).length = 291 := by
  have recorded := Record.index_exact codec before.1 captured (by decide)
    (i := 0) (z := logMark) rfl
  have eq := (Metadata.decode_iff ..).mp (show
    Metadata.decode (precise paid) = some (0,0,nodes [src,dst]) from recorded.1)
  exact ⟨recorded.1,by rw [eq.2.2]; exact (rows 0 0).1⟩

theorem example_block (h : Hash) :
    ∃ b, Sealed policy h precise (parent h) timing initial [Record.item input] [paid] finalState [] b ∧
      Ordered.Faithful precise [paid] ∧
      b.header.drops.val = 5999988 ∧
      verifyProofPath (txHash h) (txID h paid) b.header.txs
        (proofFor (txHash h) b.tx (txID h paid)) = some (payload precise paid) ∧
      Metadata.decode (precise paid) = some (0,0,nodes [src,dst]) ∧
      (precise paid).length = 291 := by
  have data := Record.inputs codec before.1 captured (by decide)
  have hr : Closure.run policy initial [Record.item input] = some ([paid],finalState) :=
    by rw [item_eq]; exact SealWitness.success
  have hist := Closure.checked codec before.1 hr
  have ids : IDs h [paid] := by
    intro r hr q hq _
    simp only [List.mem_singleton] at hr hq
    rw [hr,hq]
  have sized : Sized precise [paid] := (Indexed.chain_metadata codec before.1 hist.chain data).2
  obtain ⟨b,done⟩ := construct codec (origin h) (by change 100+1 < 256^4; decide)
    hr sized ids (edits := []) (by simp [Mutation.ready]) (by simp [separate]) timing
  have supply := done.represents.supply
  rw [done.supply,after_step.2.2.2.1] at supply
  exact ⟨b,done,Ordered.justified hist.distinct data,by omega,
    (commitments codec done).1 _ (.head _),metadata_exact⟩

end
end XRPL.Measured

