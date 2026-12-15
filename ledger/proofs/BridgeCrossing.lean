import BridgeSigned
import BridgeCommitments

/-! Conditional two-chain result for ordinary native claims. The source
    receipts are computed, never supplied as a list of success flags.
    Truthfulness is an explicit assumption over non-faulty signed reports. -/
namespace XRPL.BridgeCrossing
open BridgeSigned (Item Fits From paid)
open BridgePost (Ledger Outcome)
open BridgeSource (Packet Sender envelope)
open BridgeCommitments (Event Tx)
open BridgeSetup (Spec door)
open BridgeTransfer (Accounts)
open BridgeFinalize (Input)
open SignedClose (Primitives)

def reports (x : Packet) : Event := ⟨x.id,x.source,x.dst,x.amount,x.locking⟩

def Budget (bad : List Nat) (ins : List Item) :=
  ∀ a ∈ ins, ∀ k e, a.1.signers k = .ok e → BridgeQuorum.FaultBudget e bad

def Truthful (q : Primitives) (b : Spec) (ins : List Item) (bad : List Nat) (es : List Event) :=
  ∀ d clean x, (d,BridgeSigned.Command.witness clean x) ∈ ins →
    BridgeMessage.Valid (envelope b x).msg →
    BridgeSignature.Accepted clean q (envelope b x) →
    x.signer ∉ bad →
    (∃ a ∈ ins, ∃ e, a.1.signers (door b (!x.locking)) = .ok e ∧
      BridgeWitness.Eligible e (Sender q b x)) → reports x ∈ es

def Matches (b : Spec) (k : Nat) (i : Input) (e : Event) :=
  e.id = k ∧ e.amount = i.amount ∧ i.door = door b (!e.locking) ∧
  (i.bypass = false → e.dst = some i.dst)

def locked (es : List Event) := (es.map (fun e => e.amount.toNat)).sum
def claimed (os : List Outcome) := ((paid os).map (fun p => p.2.amount.toNat)).sum

variable {q : Primitives} {b : Spec} {ins : List Item} {bad : List Nat}
  {start finish dest : Accounts} {u : Ledger} {os : List Outcome} {es : List Event}
  {xs : List Tx} {id : Nat} {i : Input}

theorem link (fit : Fits b ins)
    (h : BridgeSigned.run q b dest ins = (os,u)) (small : Budget bad ins)
    (truth : Truthful q b ins bad es) (mem : (id,i) ∈ paid os) :
    ∃ d clean x, (d,BridgeSigned.Command.witness clean x) ∈ ins ∧
      BridgeMessage.Valid (envelope b x).msg ∧ BridgeSignature.Accepted clean q (envelope b x) ∧
      x.signer ∉ bad ∧ reports x ∈ es ∧ Matches b id i (reports x) := by
  obtain ⟨o,inside,he,hp⟩ := BridgeSigned.listed.mp mem
  obtain ⟨a,here,src,lock,e,vs,cert⟩ := BridgeSigned.signers fit h inside he hp
  have low := small a here i.door e cert.signerList
  obtain ⟨z,voted,good⟩ := BridgeQuorum.honest cert.quorum cert.unique low
  obtain ⟨eligible,origin,amount,dir,_,_,dst⟩ := cert.bound z voted
  obtain ⟨d,clean,x,member,valid,signed,hID,_,rfl⟩ := origin
  have safe : x.signer ∉ bad := good
  have side : i.door = door b (!x.locking) := by
    change x.locking = lock at dir
    rw [dir,cert.side]
  have backed := truth d clean x member valid signed safe
    ⟨a,here,e,side ▸ cert.signerList,eligible⟩
  exact ⟨d,clean,x,member,valid,signed,safe,backed,hID,amount,side,dst⟩

theorem backing (fit : Fits b ins)
    (source : BridgeCommitments.run b start xs = (es,finish))
    (h : BridgeSigned.run q b dest ins = (os,u)) (small : Budget bad ins)
    (truth : Truthful q b ins bad es) (mem : (id,i) ∈ paid os) :
    ∃ e ∈ es, Matches b id i e ∧
      ∃ pre x rest earlier s later, xs = pre ++ x::rest ∧
      BridgeCommitments.run b start pre = (earlier,s) ∧
      BridgeCommitments.emitted b s x = some e ∧
      BridgeCommitments.Transfer b s (BridgeCommitments.result b s x).accounts e ∧
      BridgeCommitments.run b (BridgeCommitments.result b s x).accounts rest = (later,finish) ∧
      es = earlier ++ e::later := by
  obtain ⟨_,_,_,_,_,_,_,found,same⟩ := link fit h small truth mem
  exact ⟨_,found,same,BridgeCommitments.occurrence source found⟩

theorem aggregate (fit : Fits b ins)
    (h : BridgeSigned.run q b dest ins = (os,u)) (small : Budget bad ins)
    (truth : Truthful q b ins bad es) : claimed os ≤ locked es := by
  apply BridgeQuorum.amount_bound _ _ Event.id Prod.fst (BridgeSigned.unique h)
  rintro ⟨k,i⟩ mem
  obtain ⟨_,_,_,_,_,_,_,found,same⟩ := link fit h small truth mem
  exact ⟨_,found,same.1,Nat.le_of_eq (congrArg Int.toNat same.2.1.symm)⟩

theorem combined (fit : Fits b ins)
    (source : BridgeCommitments.run b start xs = (es,finish))
    (destination : BridgeSigned.run q b dest ins = (os,u)) (small : Budget bad ins)
    (truth : Truthful q b ins bad es) :
    claimed os ≤ locked es ∧ ((paid os).map Prod.fst).Nodup ∧
    ∀ k i, (k,i) ∈ paid os → ∃ e ∈ es, Matches b k i e ∧
      ∃ before after, BridgeCommitments.Transfer b before after e := by
  refine ⟨aggregate fit destination small truth,BridgeSigned.unique destination,?_⟩
  intro k i mem
  obtain ⟨e,hit,same,_,_,_,_,_,_,_,_,_,moved,_⟩ := backing fit source destination small truth mem
  exact ⟨e,hit,same,_,_,moved⟩

end XRPL.BridgeCrossing
