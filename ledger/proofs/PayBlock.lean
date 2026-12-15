import PayEvidence
import PayLedger

/-! End-to-end consequence for the selected one-transaction profile. -/
namespace XRPL.PayBlock
open SHAMap
open PayDispatch (blocked retained plan data stage code)
open PaySchedule (input Closed)
open PayInput (Case context payer load baseAt)
open PayCertificate (keys commands final)
open PayExecute (receipt)
open LedgerPayment (Config auth)
open StoredPayment (Accepted Crypto)
open RootCodec (Row)
open PaymentPacket (Packet)
open SHAHalf (hash)

structure Checks (z : Case) : Prop where
  ready : PayInput.Ready z
  original : InvariantDispatch.Correct .full (PayDispatch.test z .original) ↔ blocked z = false
  measured : PayExecute.route z = some (retained z)
  posted : InvariantCommit.Posted (context z) (plan z false) (retained z)
  all : ProtocolExact.All (context z) (data z) (payer z) (stage z)
    (PayStage.trial z (stage z)) (code z) z.p.fee
  policy : ProtocolIff.Policy (context z) (data z) (payer z) (stage z)
    (PayStage.trial z (stage z)) (code z) z.p.fee
  once : StateTable.run z.base (commands z) =
      some {PayStage.table z (stage z) with destroyed := z.p.fee} ∧
    StateTable.burns (commands z) = z.p.fee
  compiled : ∀ dry, InvariantRun.execute (context z)
      (ProtocolView.compiled (context z) (data z) (PayCertificate.views z dry)) =
      InvariantFallback.finish dry (retained z)

theorem checks {z : Case} (h : PayInput.Ready z) : Checks z :=
  ⟨h,PayDispatch.candidate_iff h,PayExecute.route_eq h,PayCertificate.posted h,
   (PayCertificate.all h).1,(PayCertificate.all h).2,(PayCertificate.once h).2,
   PayCertificate.compiled h⟩

structure Header (p : Packet) (par : Finality.Header) (b : Seal.Block) : Prop where
  linked : Finality.linked hash b.header [par]
  burn : (b.header.drops.val : Int) + p.fee = (par.drops.val : Int)
  reproduced : History.Represents hash b.header b.state
  txRoot : b.header.txs = root (TxMap.txHash hash) b.tx

variable {e : Crypto} {f : StoredPolicy.Fees} {par : Finality.Header} {t : Tree}
  {bs : List Nat} {p : Packet} {x y : Row} {clock : Seal.Timing} {cfg : Config}
  {rules : Activation.Rules} {ms : List Record.Mark} {b : Seal.Block}
  {edits : List Mutation.Edit} {old hist : Option SkipEntry.Row}

theorem header (cl : Closed rules e f par clock t bs p x y edits ms b) :
    Header p par b := by
  obtain ⟨_,closed⟩ := cl
  obtain ⟨linked,burn,_⟩ := RootSeal.header_accounting closed
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
    PayExecute.charge] at burn
  exact ⟨linked,burn,closed.header,closed.txRoot⟩

def LedgerCommit (z : Case) (other : StateTable.Base) (par : Finality.Header)
    (b : Seal.Block) (extra : List Key) :=
  let roster := StateTable.order (keys z ++ extra)
  Accounting.Commit (StateJournal.state z.base roster par.drops.val)
    (StateJournal.state (baseAt other b.state.tree) roster b.header.drops.val) z.p.fee z.p.fee

theorem commit {z : Case} {other : StateTable.Base} (h : PayInput.Ready z)
    (head : Header z.p par b) (eq : final z = baseAt other b.state.tree) (extra : List Key) :
    LedgerCommit z other par b extra := by
  have step := PayCertificate.commit h extra par.drops.val
  have burn := head.burn
  have same : (par.drops.val : Int) - z.p.fee = b.header.drops.val := by omega
  rw [same,eq] at step
  exact step

structure Result (rules : Activation.Rules) (e : Crypto) (f : StoredPolicy.Fees)
    (par : Finality.Header) (clock : Seal.Timing) (t : Tree) (bs : List Nat)
    (p : Packet) (x y : Row) (edits : List Mutation.Edit)
    (ms : List Record.Mark) (b : Seal.Block) : Prop where
  admission : Accepted e f par t bs p x y
  closed : Closed rules e f par clock t bs p x y edits ms b
  protocol : Checks (input rules e par t p x y)
  header : Header p par b
  rows : PayEvidence.Rows (input rules e par t p x y) par t edits b
  transaction : PayEvidence.Transaction (input rules e par t p x y) bs ms b
  balances : ∀ other, final (load other rules e par t p x y) = baseAt other b.state.tree
  accounting : ∀ other extra, LedgerCommit (load other rules e par t p x y) other par b extra

theorem result (ok : Accepted e f par t bs p x y)
    (cl : Closed rules e f par clock t bs p x y edits ms b)
    (eq : ∀ other, final (load other rules e par t p x y) = baseAt other b.state.tree) :
    Result rules e f par clock t bs p x y edits ms b := by
  have hd := header cl
  exact ⟨ok,cl,checks (PayInput.accepted _ _ ok),hd,PayEvidence.accounts ok cl,
    PayEvidence.transaction ok cl,eq,fun other =>
      commit (PayInput.accepted other rules ok) hd (eq other)⟩

theorem plain_iff (canon : Mutation.canonical t) :
    PayLedger.plain cfg par clock t bs = some (ms,b) ↔
    ∃ f p x y, LedgerPayment.Ready cfg par t bs f p x y ∧
      Result cfg.rules (auth cfg) f par clock t bs p x y [] ms b := by
  rw [PayLedger.plain_iff canon]
  constructor
  · rintro ⟨f,p,x,y,ok,cl⟩
    exact ⟨f,p,x,y,ok,result ok.packet cl (PayResult.plain ok.packet cl)⟩
  rintro ⟨f,p,x,y,ok,res⟩
  exact ⟨f,p,x,y,ok,res.closed⟩

def Certified (cfg : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) (ms : List Record.Mark) (b : Seal.Block) :=
  ∃ old hist f p x y, HistoryPayment.Loaded hash t par.seq.val old hist ∧
    LedgerPayment.Ready cfg par t bs f p x y ∧
    Result cfg.rules (auth cfg) f par clock t bs p x y (SkipClose.plan hash par old hist) ms b ∧
    ∀ ed ∈ SkipClose.plan hash par old hist,
      lookup ed.key 0 b.state.tree = ed.value ∧
      verifyProofPath hash ed.key b.header.state
        (AccountJournal.proofFor hash b.state.tree ed.key) = ed.value

theorem build_iff (canon : Mutation.canonical t)
    (sep : HistoryPayment.Apart hash (auth cfg).index par.seq.val) :
    PayLedger.build cfg par clock t bs = some (ms,b) ↔ Certified cfg par clock t bs ms b := by
  rw [PayLedger.build_iff canon sep]
  constructor
  · rintro ⟨old,hist,f,p,x,y,loaded,ok,cl⟩
    have seen := HistoryPayment.present loaded
    refine ⟨old,hist,f,p,x,y,loaded,ok,result ok.packet cl
      (PayMaintenance.history ok.packet seen cl),?_⟩
    obtain ⟨_,closed⟩ := cl
    exact fun _ mem => SkipClose.inclusion closed seen mem
  rintro ⟨old,hist,f,p,x,y,loaded,ok,res,_⟩
  exact ⟨old,hist,f,p,x,y,loaded,ok,res.closed⟩

theorem construct (canon : Mutation.canonical t)
    (sep : HistoryPayment.Apart hash (auth cfg).index par.seq.val)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist)
    (ok : LedgerPayment.Ready cfg par t bs f p x y) (clock : Seal.Timing) :
    ∃ ms b, PayLedger.build cfg par clock t bs = some (ms,b) ∧
      Result cfg.rules (auth cfg) f par clock t bs p x y
        (SkipClose.plan hash par old hist) ms b ∧ Certified cfg par clock t bs ms b := by
  obtain ⟨marks,child,cl,done⟩ := PayLedger.total canon sep loaded ok clock
  exact ⟨marks,child,done,result ok.packet cl (PayMaintenance.history ok.packet
    (HistoryPayment.present loaded) cl),(build_iff canon sep).mp done⟩

theorem unique {ns : List Record.Mark} {w : Seal.Block}
    (canon : Mutation.canonical t) (sep : HistoryPayment.Apart hash (auth cfg).index par.seq.val)
    (one : Certified cfg par clock t bs ms b) (two : Certified cfg par clock t bs ns w) :
    ms = ns ∧ b = w :=
  Prod.mk.inj (Option.some.inj (((build_iff canon sep).mpr one).symm.trans
    ((build_iff canon sep).mpr two)))
end XRPL.PayBlock
