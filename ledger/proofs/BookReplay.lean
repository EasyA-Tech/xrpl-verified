import BookOrdered
import BookSupply

/-! Re-execute all derived receipts through the independent block replayer.
    No admission flags, end state or result codes need to be supplied by a caller. -/
namespace XRPL.BookReplay
open SHAMap (Tree)
open SHAHalf (accountKey hash)
open Book (State Step Trace start)
open LedgerPayment (Config)
open Record (Mark)
open BookTx (receipts)
open Settlement (Receipt)
open RootMachine (effect execute)

variable {n : Nat} {c : Config} {par : Finality.Header} {clock : Seal.Timing} {t : Tree}
  {s v : State} {xs : List (List Nat)} {ms : List Mark} {b : Seal.Block}
  {bs : List Nat} {m : Mark} {code : Receipt → Nat}

theorem one (step : Step n c par s bs m v) :
    ∃ cs, effect accountKey hash (par.seq.val+1) s.tree m.receipt = some (v.tree,cs) ∧
      m.body = Footprint.nodes cs := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := step
  obtain rfl := BookRun.only res
  have he := BookPost.effect res
  dsimp only at he
  rw [LedgerPayment.account_index] at he
  exact ⟨_,he,rfl⟩

theorem run (tr : Trace n c par s xs ms v) (eq : ∀ m ∈ ms, code m.receipt = m.code) :
    execute accountKey hash (par.seq.val+1) code s.tree (receipts ms) = some (ms,v.tree) := by
  induction tr with
  | nil => rfl
  | @cons s bs m u xs ms v h _ ih =>
    obtain ⟨cs,hit,body⟩ := one h
    have tail := ih (fun a ha => eq _ (List.mem_cons_of_mem _ ha))
    rw [show receipts (m::ms) = m.receipt :: receipts ms from rfl,execute,hit]
    simp only [Option.bind_eq_bind,Option.some_bind,tail,eq _ List.mem_cons_self,← body]

theorem derived (tr : Trace n c par s xs ms v) :
    execute accountKey hash (par.seq.val+1) (Record.result ms) s.tree (receipts ms) =
      some (ms,v.tree) := by
  have nd : ((receipts ms).map Settlement.wire).Nodup := by
    rw [BookRun.wires tr]; exact BookSequence.unique_bytes tr
  apply run tr
  intro z hz
  rw [Record.result,Record.found nd hz]

theorem replay (cert : BookBuild.Certified n c par clock t xs ms b)
    (eq : ∀ m ∈ ms, code m.receipt = m.code) :
    ∃ old hist, HistoryPayment.load hash t par.seq.val = some (old,hist) ∧
      SkipClose.build par clock t (receipts ms) code old hist = some (ms,b) := by
  obtain ⟨_,old,hist,v,seen,tr,tx,res⟩ := cert
  have tree := (BookTx.build_iff tx.valid).mpr tx
  have fees : (par.drops.val : Int) - ((receipts ms).map Settlement.fee).sum =
      (v.drops.val : Int) := by
    have h : (v.drops.val : Int) + ((receipts ms).map Settlement.fee).sum = par.drops.val :=
      BookSupply.supply tr
    omega
  have applied : execute accountKey hash (par.seq.val+1) code t (receipts ms) =
      some (ms,v.tree) := run tr eq
  refine ⟨_,_,HistoryPayment.load_iff.mpr seen,?_⟩
  have finish := BookClose.replay res
  unfold BookClose.finish at finish
  rw [SkipClose.apply_eq,res.maintenance,Option.bind_eq_bind,Option.some_bind] at finish
  unfold BookTx.build at tree
  simp only [SkipClose.build,HistoryPayment.present seen,Bool.not_true,Bool.false_eq_true,
    if_false,applied,Option.bind_eq_bind,Option.some_bind,tree,SkipClose.apply_eq,
    res.maintenance,fees,finish]

theorem rebuild (h : BookOrdered.Certified n c par clock t xs ms b) :
    ∃ old hist, HistoryPayment.load hash t par.seq.val = some (old,hist) ∧
      SkipClose.build par clock t (receipts ms) (Record.result ms) old hist = some (ms,b) := by
  obtain ⟨_,_,_,_,cert⟩ := h
  have nd := cert.2.choose_spec.choose_spec.choose_spec.2.2.1.wires
  exact replay cert (fun _ mem => congrArg Mark.code (Record.found nd mem))

theorem start_eq (hd : par.state = SHAMap.root hash t) : Book.tip par (start par t) = par := by
  simp only [Book.tip,start,DigestBridge.restore_state,← hd]

theorem payment (cert : BookBuild.Certified n c par clock t [bs] ms b) :
    PaySigned.check n c par clock t bs = some (ms,b) := by
  have hd := cert.1.1
  obtain ⟨_,_,_,_,_,tr,_,_⟩ := (show BookBuild.Certified n c par clock t [bs] ms b from cert)
  cases tr with
  | cons step tail =>
    cases tail
    obtain ⟨f,p,x,y,_,ok,elig,res,_⟩ := step
    rw [start_eq hd] at ok res
    obtain rfl := (List.cons.inj res.transaction.only).1
    let z := PaySchedule.input c.rules (LedgerPayment.auth c) par t p x y
    have eq : ∀ a ∈ [PayResult.mark z], (PayDispatch.retained z).code.toNat = a.code := by
      intro a mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
    obtain ⟨old,hist,load,re⟩ := replay cert
      (code := fun _ => (PayDispatch.retained z).code.toNat) eq
    have sel := PaySigned.select_iff.mpr ⟨ok,elig⟩
    have chosen : PayExecute.choose p (PayDispatch.retained z) = PayExecute.receipt z :=
      PayExecute.choose_eq z
    change Validation.select _ _ par t _ = _ at sel
    simp only [PaySigned.check,load,Option.bind_eq_bind,Option.some_bind,sel]
    have go : PayExecute.route z = some (PayDispatch.retained z) :=
      PayExecute.route_eq res.protocol.ready
    unfold z at go
    rw [go,Option.some_bind]
    unfold z at chosen
    rw [chosen]
    exact re

theorem singleton (p : PaymentPacket.Packet) (ok : PaymentPacket.Valid p) :
    ∃ set, BookOrder.prepare [PaymentPacket.encode p] = some (set,[p]) :=
  ⟨_,BookOrder.prepare_iff.mpr ⟨[p],rfl,BookSet.certify
    (by simpa only [List.forall_mem_singleton] using ok) (BookSet.singleton p),
    (List.perm_singleton.mp (BookOrder.perm _ [p])).symm⟩⟩

theorem original (h : BookOrdered.Certified n c par clock t [bs] ms b) :
    PaySigned.check n c par clock t bs = some (ms,b) := by
  obtain ⟨ps,set,eq,_,cert⟩ := h
  have pm := (BookOrder.perm set ps).map PaymentPacket.encode
  rw [← eq] at pm
  rw [List.perm_singleton.mp pm] at cert
  exact payment cert

theorem same (can : Mutation.canonical t) :
    BookOrdered.build n c par clock t [bs] = PaySigned.check n c par clock t bs := by
  apply Option.eq_of_eq_some
  rintro ⟨ms,b⟩
  constructor
  · intro done
    exact original ((BookOrdered.build_iff can).mp done)
  intro done
  have hit := done
  simp only [PaySigned.check,Option.bind_eq_bind,Option.bind_eq_some] at hit
  obtain ⟨⟨old,hist⟩,load,⟨f,p,x,y⟩,sel,_⟩ := hit
  have ok := (PaySigned.select_iff.mp sel).1
  obtain rfl := ok.packet.wire
  have select : BookPost.select n c par (start par t) (PaymentPacket.encode p) =
      some (f,p,x,y) := by
    rw [BookPost.select,start_eq ok.digest]
    exact sel
  obtain ⟨m,v,step,_⟩ := BookPost.total can select 0
  obtain ⟨set,prep⟩ := singleton p ok.packet.valid
  have hd : BookBuild.Header par t [PaymentPacket.encode p] :=
    ⟨ok.digest,ok.packet.limits.width,ok.packet.limits.cap,by simp⟩
  obtain ⟨ms',b',built⟩ := (BookOrdered.possible (clock := clock) (n := n) (c := c)
    (par := par) can prep).mpr ⟨hd,⟨_,_,HistoryPayment.load_iff.mp load⟩,
      ⟨[m],v,.cons step (.nil _)⟩⟩
  exact built.trans ((original ((BookOrdered.build_iff can).mp built)).symm.trans done)
end XRPL.BookReplay
