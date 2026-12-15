import BookReplay
import BookRead

/-! Every final transaction index opens the exact sent bytes, two posting
    states, eligibility checks, invariant result and affected-node bytes. -/
namespace XRPL.BookResult
open SHAMap (Tree)
open Book (State Step Trace start tip)
open LedgerPayment (Config auth)
open Record (Mark)
open SignedClose (Primitives config Signed)
open BookTx (receipts)
open Settlement (wire packet)
open PaymentPacket (Packet encode)
open PaySchedule (input)
open BookChain (Batch)

def ordered (ms : List Mark) := (receipts ms).map wire

def AtIndex (n : Nat) (c : Config) (par : Finality.Header) (t : Tree) (xs : Batch)
    (ms : List Mark) (b : Seal.Block) (i : Nat) (m : Mark) : Prop :=
  let p := packet m.receipt
  wire m.receipt ∈ xs ∧
  ∃ set ps s u v f x y old hist ct, BookOrder.prepare xs = some (set,ps) ∧
    ps[i]? = some p ∧ BookSet.Certified ps set ∧
    Trace n c par (start par t) ((ordered ms).take i) (ms.take i) s ∧
    Step n c par s (wire m.receipt) m u ∧
    Trace n c par u ((ordered ms).drop (i+1)) (ms.drop (i+1)) v ∧
    BookClose.Result par ct v.tree b.tx v.drops old hist b ∧
    LedgerPayment.Ready c (tip par s) s.tree (wire m.receipt) f p x y ∧
    ValidatedClose.Eligible n c p ∧ PaySigned.Initial n c s.tree f p x y (par.seq.val+1) ∧
    let z := input c.rules (auth c) (tip par s) s.tree p x y
    m = PayResult.mark z ∧ PayBlock.Checks z ∧ BookTx.Payment ms b.tx b.header.txs i z ∧
      RootMachine.effect SHAHalf.accountKey SHAHalf.hash (par.seq.val+1) s.tree m.receipt =
        some (u.tree,PayResult.changes z) ∧
      (u.drops.val : Int) + p.fee = s.drops.val

variable {n : Nat} {c : Config} {par : Finality.Header} {clock : Seal.Timing} {t : Tree}
    {xs : Batch} {ms : List Mark} {b : Seal.Block} {i : Nat} {m : Mark}
    {q : Primitives} {prior : FeeSettings.Schedule} {rules : Activation.Rules}

theorem packets {s v : State} {ps : List Packet}
    (tr : Trace n c par s (ps.map encode) ms v) (val : ∀ p ∈ ps, PaymentPacket.Valid p) :
    (receipts ms).map packet = ps := by
  have all : ∀ p ∈ (receipts ms).map packet, PaymentPacket.Valid p := by
    clear val
    generalize hx : ps.map encode = ys at tr
    clear hx
    induction tr with
    | nil => simp [receipts]
    | cons h _ ih => exact List.forall_mem_cons.mpr ⟨(BookRun.mark h).1,ih⟩
  have eq : ps.map encode = ((receipts ms).map packet).map encode := by
    rw [List.map_map]; exact (BookRun.wires tr).symm
  have same := (BookOrder.decode_iff.mpr ⟨all,eq⟩).symm.trans
    (BookOrder.decode_iff.mpr ⟨val,rfl⟩)
  exact Option.some.inj same

theorem at_index (cert : BookOrdered.Certified n c par clock t xs ms b) (hit : ms[i]? = some m) :
    AtIndex n c par t xs ms b i m := by
  have mem : wire m.receipt ∈ xs :=
    (BookOrdered.exact_wires cert).1.mem_iff.mp
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hit)))
  obtain ⟨ps,set,eq,orig,_,_,_,v,_,tr,tx,res⟩ := cert
  have pre := BookOrder.prepare_iff.mpr ⟨ps,eq,orig,rfl⟩
  have candidate := (BookOrdered.membership pre).1
  have entry : (BookOrder.order set ps)[i]? = some (packet m.receipt) := by
    rw [← packets tr candidate.valid,List.getElem?_map,BookTx.receipt_at hit]; rfl
  have trace : Trace n c par (start par t) (ordered ms) ms v := by
    rw [ordered,BookRun.wires tr]; exact tr
  obtain ⟨bs,s,u,_,pretr,one,tail⟩ := BookRun.prefix_at trace hit
  obtain rfl := (BookRun.mark one).2.2.1
  obtain ⟨f,p,x,y,w,ok,e,block,rfl⟩ := id one
  refine ⟨mem,set,_,s,_,v,f,x,y,_,_,_,pre,entry,candidate,pretr,one,tail,res,?_⟩
  have packet_eq : packet m.receipt = p := by
    rw [BookRun.only block,PayResult.mark,PayExecute.packet]; rfl
  rw [packet_eq]
  have effect := BookPost.effect block
  rw [LedgerPayment.account_index] at effect
  refine ⟨ok,e,PaySigned.initial (par := tip par s) ok e,BookRun.only block,block.protocol,?_,?_,block.header.burn⟩
  · rw [BookRun.only block] at hit
    exact BookTx.payment_header block.protocol.ready tx res.txRoot hit
  rw [BookRun.only block]
  exact effect

theorem signed (cert : BookOrdered.Certified n (config q prior rules) par clock t xs ms b)
    (hit : ms[i]? = some m) :
    let p := packet m.receipt
    AtIndex n (config q prior rules) par t xs ms b i m ∧
    p.src = q.account p.key ∧ Signed q p := by
  have h := at_index cert hit
  refine ⟨h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := h
  have a := ok.packet.admitted
  exact ⟨a.2.2.1,(SignedClose.encoding ok.packet.valid).mp a.1⟩
end XRPL.BookResult
