import PayBlock
import SignedClose

/-! A fresh signature check and all additional validation gates precede
    invariant dispatch. The native transfer may still be rolled back. -/
namespace XRPL.PaySigned
open SHAMap PaymentWord PaymentTerms
open LedgerPayment (Config Ready auth)
open ValidatedClose (profile Eligible)
open StoredPolicy (Fees)
open SHAHalf (hash accountKey)
open PaymentPacket (Packet)
open RootCodec (Row)
open PaySchedule (input)
open PayDispatch (blocked)
open PayEvidence (resultA resultB)
open HistoryPayment (Loaded Apart)
open SignedClose (Primitives Signed config)

def check (network : Nat) (cfg : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (old,hist) ← HistoryPayment.load hash t par.seq.val
  let (_,p,x,y) ← Validation.select (profile network) cfg par t bs
  let a ← PayExecute.route (input cfg.rules (auth cfg) par t p x y)
  SkipClose.build par clock t [PayExecute.choose p a] (fun _ => a.code.toNat) old hist

variable {network : Nat} {cfg : Config} {par : Finality.Header} {clock : Seal.Timing}
  {t : Tree} {bs : List Nat} {f : Fees} {p : Packet} {x y : Row}
  {ms : List Record.Mark} {b : Seal.Block} {old hist : Option SkipEntry.Row}
  {q : Primitives} {prior : FeeSettings.Schedule} {rules : Activation.Rules}

theorem select_iff :
    Validation.select (profile network) cfg par t bs = some (f,p,x,y) ↔
      Ready cfg par t bs f p x y ∧ Eligible network cfg p := by
  rw [Validation.select_iff]
  exact and_congr_right fun h => ValidatedClose.eligible_iff h.packet.valid

theorem decoded (ok : Ready cfg par t bs f p x y) :
    LocalPayment.checked bs = some p :=
  (LocalPayment.checked_iff ..).mpr ⟨ok.packet.valid,ok.packet.wire⟩

theorem eligible (ok : Ready cfg par t bs f p x y)
    (extra : ∃ a, PaymentPacket.Valid a ∧ bs = PaymentPacket.encode a ∧ Eligible network cfg a) :
    Eligible network cfg p := by
  obtain ⟨a,v,w,h⟩ := extra
  have eq : LocalPayment.checked bs = some a := (LocalPayment.checked_iff ..).mpr ⟨v,w⟩
  cases Option.some.inj (eq.symm.trans (decoded ok))
  exact h

theorem refinement :
    check network cfg par clock t bs = some (ms,b) ↔
      PayLedger.build cfg par clock t bs = some (ms,b) ∧
      ∃ p, PaymentPacket.Valid p ∧ bs = PaymentPacket.encode p ∧ Eligible network cfg p := by
  simp only [check,PayLedger.build,PayLedger.run,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨a,d⟩,load,⟨f,p,x,y⟩,select,go⟩
    obtain ⟨ok,e⟩ := select_iff.mp select
    exact ⟨⟨_,load,_,LedgerPayment.prepare_iff.mpr ok,go⟩,
      p,ok.packet.valid,ok.packet.wire,e⟩
  rintro ⟨⟨⟨a,d⟩,load,⟨f,p,x,y⟩,prep,go⟩,extra⟩
  have ok := LedgerPayment.prepare_iff.mp prep
  exact ⟨_,load,_,select_iff.mpr ⟨ok,eligible ok extra⟩,go⟩

theorem check_iff (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val) :
    check network cfg par clock t bs = some (ms,b) ↔
      PayBlock.Certified cfg par clock t bs ms b ∧
      ∃ p, PaymentPacket.Valid p ∧ bs = PaymentPacket.encode p ∧ Eligible network cfg p := by
  rw [refinement,PayBlock.build_iff (cfg := cfg) (par := par) canon
    (by rw [LedgerPayment.account_index]; exact sep)]

theorem separated (c : Config) (h : Apart hash accountKey par.seq.val) :
    Apart hash (auth c).index par.seq.val := by
  rw [LedgerPayment.account_index]
  exact h

theorem exists_iff (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val) :
    (∃ ms b, check network cfg par clock t bs = some (ms,b)) ↔
    ∃ old hist f p x y, Loaded hash t par.seq.val old hist ∧
      Ready cfg par t bs f p x y ∧ Eligible network cfg p := by
  constructor
  · rintro ⟨ms,b,done⟩
    obtain ⟨⟨_,_,_,_,_,_,loaded,ok,_⟩,extra⟩ := (check_iff canon sep).mp done
    exact ⟨_,_,_,_,_,_,loaded,ok,eligible ok extra⟩
  rintro ⟨_,_,_,p,_,_,loaded,ok,extra⟩
  obtain ⟨_,_,_,done⟩ := PayLedger.total canon (separated cfg sep) loaded ok clock
  exact ⟨_,_,refinement.mpr ⟨done,p,ok.packet.valid,ok.packet.wire,extra⟩⟩

theorem rejected (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val) :
    check network cfg par clock t bs = none ↔ HistoryPayment.load hash t par.seq.val = none ∨
      Validation.select (profile network) cfg par t bs = none := by
  constructor
  · intro no
    cases load : HistoryPayment.load hash t par.seq.val with
    | none => exact Or.inl rfl
    | some h =>
      obtain ⟨old,hist⟩ := h
      cases test : Validation.select (profile network) cfg par t bs with
      | none => exact Or.inr rfl
      | some u =>
        obtain ⟨_,_,_,_⟩ := u
        obtain ⟨ok,extra⟩ := select_iff.mp test
        obtain ⟨_,_,done⟩ := (exists_iff (clock := clock) canon sep).mpr
          ⟨_,_,_,_,_,_,HistoryPayment.load_iff.mp load,ok,extra⟩
        rw [no] at done
        contradiction
  rintro (no|no)
  · simp [check,no]
  cases h : HistoryPayment.load hash t par.seq.val <;> simp [check,h,no]

theorem wrong_network (bad : 1024 < network) (cfg : Config) (par : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) :
    check network cfg par clock t bs = none := by
  cases h : check network cfg par clock t bs with
  | none => rfl
  | some out =>
    obtain ⟨ms,b⟩ := out
    have le := (refinement.mp h).2
    obtain ⟨_,_,_,le,_⟩ := le
    omega

theorem unblocked (loaded : Loaded hash t par.seq.val old hist)
    (ok : Ready cfg par t bs f p x y)
    (ordinary : InvariantPseudo.enforce cfg.rules = false ∨ y.sequence ≠ 0) :
    check network cfg par clock t bs = ValidatedClose.check network cfg par clock t bs := by
  apply Option.eq_of_eq_some
  rintro ⟨ms,b⟩
  rw [refinement,ValidatedClose.refinement,PayLedger.unblocked loaded ok ordinary]

theorem differs_iff (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val) :
    check network cfg par clock t bs ≠ ValidatedClose.check network cfg par clock t bs ↔
    ∃ old hist f p x y, Loaded hash t par.seq.val old hist ∧ Ready cfg par t bs f p x y ∧
      Eligible network cfg p ∧ InvariantPseudo.enforce cfg.rules = true ∧ y.sequence = 0 := by
  have diff := PayLedger.differs_iff (clock := clock) (bs := bs) canon (separated cfg sep)
  constructor
  · intro ne
    have raw : PayLedger.build cfg par clock t bs ≠ HistoryPayment.build cfg par clock t bs := by
      intro same
      apply ne
      apply Option.eq_of_eq_some
      rintro ⟨ms,b⟩
      rw [refinement,ValidatedClose.refinement,same]
    obtain ⟨_,_,_,_,_,_,loaded,ok,bad⟩ := diff.mp raw
    refine ⟨_,_,_,_,_,_,loaded,ok,?_,bad⟩
    apply Classical.byContradiction
    intro no
    apply ne
    apply Option.eq_of_eq_some
    rintro ⟨ms,b⟩
    rw [refinement,ValidatedClose.refinement]
    constructor <;> intro h <;> exact (no (eligible ok h.2)).elim
  rintro ⟨_,_,_,p,_,_,loaded,ok,extra,bad⟩ same
  apply diff.mpr ⟨_,_,_,_,_,_,loaded,ok,bad⟩
  apply Option.eq_of_eq_some
  rintro ⟨ms,b⟩
  have elig : ∃ a, PaymentPacket.Valid a ∧ bs = PaymentPacket.encode a ∧
      Eligible network cfg a := ⟨p,ok.packet.valid,ok.packet.wire,extra⟩
  have h := show check network cfg par clock t bs = some (ms,b) ↔
      ValidatedClose.check network cfg par clock t bs = some (ms,b) from by rw [same]
  rw [refinement,ValidatedClose.refinement] at h
  exact ⟨fun a => (h.mp ⟨a,elig⟩).1,fun a => (h.mpr ⟨a,elig⟩).1⟩

/-- Return values on the tentative successful transfer, before invariant checks. -/
structure Initial (network : Nat) (cfg : Config) (t : Tree) (f : Fees)
    (p : Packet) (x y : Row) (height : Nat) : Prop where
  validity : ValidatedClose.firstCheck cfg p = .valid
  stagesOK : ∃ s, Validation.fees cfg t = some s ∧ FeeSettings.policyFees s = some f ∧
    Validation.stages (profile network) cfg s f p (some x) (some y) = 0
  featuresOK : features (observe cfg.rules p f (some y)) = 1
  mask : flag_mask (observe cfg.rules p f (some y)) =
    (Activation.paymentMask cfg.rules false).zeroExtend 64
  paymentFlight : flight (observe cfg.rules p f (some y)) 0 0 = 0
  paymentClaim : claim (observe cfg.rules p f (some y)) 0 0 0 0 0 0 = 0
  singleSign : single (signing (auth cfg) p x) = 0
  depositAuth : NativeResult.need f p y = true → deposit (access t p y) 0 0 = 0
  native : NativeResult.Agrees t f p x y (PayEffects.id p) height

theorem initial (ok : Ready cfg par t bs f p x y) (pass : Eligible network cfg p) :
    Initial network cfg t f p x y (par.seq.val+1) := by
  have v := ok.packet.valid
  obtain ⟨s,read,policy⟩ := Validation.fee_iff.mp ok.fee
  obtain ⟨sig,master,signer,seq,_,tag,approve,_,balance⟩ := ok.packet.admitted
  have enough : p.fee ≤ x.balance := by
    have positive : 0 < p.amount := v.amount.1
    omega
  have verify : cfg.verify p.key p.sig (PaymentPacket.signingBytes p) = true := sig
  obtain ⟨feature,mask⟩ := extras cfg.rules p f (some y)
  refine ⟨?_,⟨s,read,policy,?_⟩,feature,?_,flight_result v ..,?_,
    single_success.mpr ⟨master,signer⟩,?_,NativeResult.accepted ok.packet ..⟩
  · simp [ValidatedClose.cache_empty,Validation.fresh,verify]
  · exact (Validation.stages_iff v (RootView.read_iff.mp ok.packet.src).1).mpr
      ⟨(ValidatedClose.eligible_iff v).mpr pass,verify,seq,master,signer,enough,tag⟩
  · rw [mask,(Activation.payment_masks cfg.rules).1]; rfl
  · rw [claim_result]; simp [tag]
  intro need
  apply (authorization v).mpr
  rcases approve with ⟨l,r⟩|approved
  · simp [NativeResult.need,Int.not_lt.mpr l,Int.not_lt.mpr r] at need
  exact approved

def tentative (z : PayInput.Case) (t : Tree) (f : Fees) (fn : NativeResult.Fn) :=
  NativeResult.call t f z.p z.a z.b fn

/-- Account and metadata observations at the end of the retained execution.
    A reset reverses the transfer and restores the old destination flags. -/
structure Retained (z : PayInput.Case) (t : Tree) (f : Fees)
    (ms : List Record.Mark) (b : Seal.Block) : Prop where
  src : RootView.read b.state.tree z.src = some (resultA z)
  dst : RootView.read b.state.tree z.dst = some (resultB z)
  source : (resultA z).balance = (tentative z t f native_src).toInt +
    (if blocked z then z.p.amount else 0)
  dest : (resultB z).balance = (tentative z t f native_dst).toInt -
    (if blocked z then z.p.amount else 0)
  password : (if (resultB z).flags.testBit 16 then (1 : BitVec 64) else 0) =
    (if blocked z then (if z.b.flags.testBit 16 then 1 else 0) else tentative z t f native_password)
  transfer : (resultB z).balance = (tentative z t f native_dst).toInt ↔ blocked z = false
  reset : blocked z = true → resultB z = z.b ∧ (resultA z).balance = z.a.balance - z.p.fee
  index : ∃ body, Metadata.decode (Record.labels ms (PayExecute.receipt z)) =
    some (0,(if blocked z then 147 else (tentative z t f native_code).toNat),body)
  count : (PayResult.changes z).length = if blocked z then 1 else 2

theorem retained {z : PayInput.Case} {edits : List Mutation.Edit}
    (h : PayInput.Ready z)
    (w : NativeResult.Agrees t f z.p z.a z.b (PayEffects.id z.p) z.height)
    (rows : PayEvidence.Rows z par t edits b)
    (tx : PayEvidence.Transaction z bs ms b) :
    Retained z t f ms b := by
  have src := RootView.read_iff.mpr ⟨rows.posted.aligned.valid,rows.posted.raw⟩
  have dst := RootView.read_iff.mpr ⟨rows.received.aligned.valid,rows.received.raw⟩
  have a : (resultA z).balance = (tentative z t f native_src).toInt +
      (if blocked z then z.p.amount else 0) := by
    rw [tentative,w.source,resultA,PayEffects.sender]
    cases blocked z <;> simp [RootEffects.sent,RootEffects.charged,RootEffects.send,
      RootEffects.debit,RootEffects.thread]
  have d : (resultB z).balance = (tentative z t f native_dst).toInt -
      (if blocked z then z.p.amount else 0) := by
    rw [tentative,w.dest,resultB,PayEffects.recipient]
    cases blocked z <;> simp [RootEffects.received,RootEffects.thread,RootEffects.credit]
  refine ⟨src,dst,a,d,?_,?_,?_,?_,?_⟩
  · rw [tentative,w.password,resultB,PayEffects.recipient]
    cases blocked z <;> rfl
  · have positive := h.amount
    rw [d]
    cases blocked z <;> simp <;> omega
  · intro reset
    simp only [resultB,resultA,PayEffects.recipient,PayEffects.sender,reset,if_true]
    exact ⟨trivial,rfl⟩
  · refine ⟨Footprint.nodes (PayResult.changes z),?_⟩
    rw [tx.label,tx.decoded,PayDispatch.code,tentative,w.result]
    cases blocked z <;> rfl
  · rw [PayResult.changes,(PayFootprint.count h _ _).2,PayDispatch.stage]
    cases blocked z <;> rfl

structure Result (network : Nat) (cfg : Config) (par : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) (ms : List Record.Mark) (b : Seal.Block)
    (f : Fees) (p : Packet) (x y : Row) : Prop where
  ready : Ready cfg par t bs f p x y
  eligible : Eligible network cfg p
  initial : Initial network cfg t f p x y (par.seq.val+1)
  retained : Retained (input cfg.rules (auth cfg) par t p x y) t f ms b
  block : ∃ old hist, Loaded hash t par.seq.val old hist ∧
    PayBlock.Result cfg.rules (auth cfg) f par clock t bs p x y
      (SkipClose.plan hash par old hist) ms b ∧
    ∀ ed ∈ SkipClose.plan hash par old hist,
      lookup ed.key 0 b.state.tree = ed.value ∧
      verifyProofPath hash ed.key b.header.state
        (AccountJournal.proofFor hash b.state.tree ed.key) = ed.value

theorem result_iff (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val) :
    check network cfg par clock t bs = some (ms,b) ↔
    ∃ f p x y, Result network cfg par clock t bs ms b f p x y := by
  rw [check_iff canon sep]
  constructor
  · rintro ⟨⟨old,hist,f,p,x,y,load,ok,res,paths⟩,extra⟩
    have pass := eligible ok extra
    have first := initial ok pass
    have last := retained res.protocol.ready first.native res.rows res.transaction
    exact ⟨_,_,_,_,ok,pass,first,last,old,hist,load,res,paths⟩
  rintro ⟨f,p,x,y,ok,pass,_,_,old,hist,load,res,paths⟩
  exact ⟨⟨old,hist,f,p,x,y,load,ok,res,paths⟩,p,ok.packet.valid,ok.packet.wire,pass⟩

theorem validated (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val)
    (success : check network cfg par clock t bs = some (ms,b)) :
    ∃ f p x y, Result network cfg par clock t bs ms b f p x y :=
  (result_iff canon sep).mp success

theorem signed_iff (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val) :
    check network (config q prior rules) par clock t bs = some (ms,b) ↔
    ∃ f p x y, Result network (config q prior rules) par clock t bs ms b f p x y ∧
      p.src = q.account p.key ∧ Signed q p := by
  rw [result_iff canon sep]
  constructor
  · rintro ⟨f,p,x,y,res⟩
    have h := res.ready.packet.admitted
    exact ⟨f,p,x,y,res,h.2.2.1,(SignedClose.encoding res.ready.packet.valid).mp h.1⟩
  rintro ⟨_,_,_,_,res,_⟩
  exact ⟨_,_,_,_,res⟩

theorem signed (canon : Mutation.canonical t)
    (sep : Apart hash accountKey par.seq.val)
    (success : check network (config q prior rules) par clock t bs = some (ms,b)) :
    ∃ f p x y, Result network (config q prior rules) par clock t bs ms b f p x y ∧
      p.src = q.account p.key ∧ Signed q p :=
  (signed_iff canon sep).mp success

theorem agreement (canon : Mutation.canonical t) (sep : Apart hash accountKey par.seq.val)
    (ok : Result network cfg par clock t bs ms b f p x y) :
    ValidatedClose.check network cfg par clock t bs = some (ms,b) ↔
      InvariantPseudo.enforce cfg.rules = false ∨ y.sequence ≠ 0 := by
  obtain ⟨_,_,loaded,_⟩ := ok.block
  have done := (result_iff canon sep).mpr ⟨_,_,_,_,ok⟩
  constructor
  · intro previous
    apply Classical.byContradiction
    intro bad
    have ne := (differs_iff (clock := clock) canon sep).mpr
      ⟨_,_,_,_,_,_,loaded,ok.ready,ok.eligible,by simpa using bad⟩
    exact ne (done.trans previous.symm)
  intro good
  rw [← unblocked loaded ok.ready good]
  exact done

/-- Start with a successful old signed close. The criterion concerns
    equality of both marks and block and preserves the original witnesses. -/
theorem prior_signed (canon : Mutation.canonical t) (sep : Apart hash accountKey par.seq.val)
    (success : ValidatedClose.check network (config q prior rules) par clock t bs = some (ms,b)) :
    ∃ f p x y, ValidatedClose.Result network (config q prior rules) par t bs ms b f p x y ∧
      p.src = q.account p.key ∧ Signed q p ∧
      (check network (config q prior rules) par clock t bs = some (ms,b) ↔
        InvariantPseudo.enforce rules = false ∨ y.sequence ≠ 0) ∧
      ((InvariantPseudo.enforce rules = false ∨ y.sequence ≠ 0) →
        Result network (config q prior rules) par clock t bs ms b f p x y) := by
  obtain ⟨_,_,_,y,res,signer,sig⟩ := SignedClose.result canon sep success
  obtain ⟨previous,_⟩ := ValidatedClose.refinement.mp success
  obtain ⟨_,_,_,_,_,_,loaded,_⟩ :=
    (HistoryPayment.build_iff canon (separated (config q prior rules) sep)).mp previous
  have same : check network (config q prior rules) par clock t bs = some (ms,b) ↔
      InvariantPseudo.enforce rules = false ∨ y.sequence ≠ 0 := by
    constructor
    · intro done
      apply Classical.byContradiction
      intro bad
      have ne := (differs_iff (clock := clock) canon sep).mpr
        ⟨_,_,_,_,_,_,loaded,res.input,res.eligible,
          by change InvariantPseudo.enforce rules = true ∧ y.sequence = 0; simpa using bad⟩
      exact ne (done.trans success.symm)
    intro good
    rw [unblocked loaded res.input good]
    exact success
  refine ⟨_,_,_,_,res,signer,sig,same,?_⟩
  intro good
  obtain ⟨_,_,_,_,out⟩ := validated canon sep (same.mpr good)
  cases Option.some.inj ((LedgerPayment.prepare_iff.mpr out.ready).symm.trans
    (LedgerPayment.prepare_iff.mpr res.input))
  exact out

end XRPL.PaySigned
