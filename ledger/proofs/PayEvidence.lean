import PayMaintenance
import PayEncoding

/-! Independent openings for both stored accounts and the transaction.
    Generated paths only, without a collision-resistance assumption. -/
namespace XRPL.PayEvidence
open SHAMap
open StoredPayment (Accepted Crypto)
open PaySchedule (input Closed)
open PayDispatch (blocked stage code)
open PayExecute (id receipt)
open PayInput (Case Ready context)
open PayFootprint (body)
open PayResult (mark changes)
open PayEffects (sender recipient)
open RootCodec (Row)
open PaymentPacket (Packet)
open SHAHalf (hash)
open AccountJournal (proofFor)

variable {e : Crypto} {f : StoredPolicy.Fees} {par : Finality.Header}
  {t : Tree} {bs : List Nat} {p : Packet} {x y : Row} {clock : Seal.Timing}
  {rules : Activation.Rules} {ms : List Record.Mark} {b : Seal.Block}
  {edits : List Mutation.Edit} {c : Case}

structure Account (t : Tree) (digest : Digest) (k : Key) (r : Row) : Prop where
  raw : lookup k 0 t = some (RootCodec.encode r)
  aligned : PayEncoding.Aligned (RootCodec.encode r) r
  proof : RootView.check hash k digest (proofFor hash t k) = some r

theorem opening {d : Digest} {k : Key} (dig : d = root hash t)
    (read : RootView.read t k = some x) : Account t d k x := by
  obtain ⟨valid,hit⟩ := RootView.read_iff.mp read
  rw [dig]
  exact ⟨hit,PayEncoding.aligned (RootCodec.decode_encode valid),(RootView.opening ..).trans read⟩

def resultA (c : Case) := sender c.a c.p c.height (blocked c)
def resultB (c : Case) := recipient c.b c.p c.height (blocked c)

structure Rows (c : Case) (par : Finality.Header) (t : Tree)
    (edits : List Mutation.Edit) (b : Seal.Block) : Prop where
  source : Account t par.state c.src c.a
  dest : Account t par.state c.dst c.b
  posted : Account b.state.tree b.header.state c.src (resultA c)
  received : Account b.state.tree b.header.state c.dst (resultB c)
  frame : ∀ k, k ≠ c.src → (blocked c = false → k ≠ c.dst) →
    (∀ ed ∈ edits, ed.key ≠ k) → lookup k 0 b.state.tree = lookup k 0 t

theorem accounts (ok : Accepted e f par t bs p x y)
    (cl : Closed rules e f par clock t bs p x y edits ms b) :
    Rows (input rules e par t p x y) par t edits b := by
  obtain ⟨_,v,res,done⟩ := PayResult.effects ok cl
  obtain ⟨_,sealed⟩ := cl
  have preserve (a : Nat) :
      RootView.read b.state.tree (e.index a) = RootView.read v (e.index a) := by
    have eq := Mutation.untouched res.canonical.1 done (q := e.index a)
      (fun ed mem => sealed.maintenance ed mem a)
    simp only [RootView.read,eq]
  exact ⟨opening sealed.origin.digest ok.src,opening sealed.origin.digest ok.dst,
    opening sealed.header.digest ((preserve p.src).trans res.source),
    opening sealed.header.digest ((preserve p.dst).trans res.dest),
    fun k hk hq apart => (Mutation.untouched res.canonical.1 done apart).trans (res.frame k hk hq)⟩

def payload (c : Case) (bs : List Nat) :=
  TxMap.frame (TxMap.bytes bs) ++ TxMap.frame (body c (id c) 0)

structure Transaction (c : Case) (bs : List Nat) (ms : List Record.Mark) (b : Seal.Block) : Prop where
  only : ms = [mark c]
  label : Record.labels ms (receipt c) = body c (id c) 0
  decoded : Metadata.decode (body c (id c) 0) = some (0,(code c).toNat,Footprint.nodes (changes c))
  length : (body c (id c) 0).length = PayFootprint.bytes c (stage c) (id c)
  bounded : (body c (id c) 0).length ≤ if blocked c then 151 else 291
  proof : verifyProofPath (TxMap.txHash hash) (id c) b.header.txs
    (proofFor (TxMap.txHash hash) b.tx (id c)) = some (payload c bs)

theorem tx_bytes (wire : bs = PaymentPacket.encode c.p)
    (one : ms = [mark c]) :
    TxMap.payload (Record.labels ms) (receipt c) = payload c bs := by
  rw [TxMap.payload,TxMap.raw,Settlement.wire,PayExecute.packet,one,PayResult.label,payload,wire]

theorem transaction (ok : Accepted e f par t bs p x y)
    (cl : Closed rules e f par clock t bs p x y edits ms b) :
    Transaction (input rules e par t p x y) bs ms b := by
  let z := input rules e par t p x y
  have h : Ready z := PayInput.accepted _ _ ok
  have one : ms = [mark z] := (PayResult.effects ok cl).1
  obtain ⟨_,closed⟩ := cl
  have hit : ms[0]? = some (mark z) := by rw [one]; rfl
  obtain ⟨_,_,_,_,proof⟩ := RootSeal.committed_transaction (StoredPayment.codec ..) closed hit
  change verifyProofPath _ (TxMap.txID hash (receipt z)) _
    (proofFor _ _ (TxMap.txID hash (receipt z))) =
      some (TxMap.payload (Record.labels ms) (receipt z)) at proof
  rw [PayExecute.txID,tx_bytes (c := z) ok.wire one] at proof
  obtain ⟨dec,len,_⟩ := PayFootprint.stored h (id z) (i := 0) (by decide)
  change Transaction z bs ms b
  have label : Record.labels ms (receipt z) = body z (id z) 0 := by rw [one,PayResult.label]
  refine ⟨one,label,dec,len,?_,proof⟩
  have size := PayFootprint.upper h (stage z) (id z) 0 (code z).toNat
  change (body z (id z) 0).length ≤ if blocked z then 151 else 291
  refine Nat.le_trans size ?_
  unfold stage
  cases blocked z <;> decide

end XRPL.PayEvidence
