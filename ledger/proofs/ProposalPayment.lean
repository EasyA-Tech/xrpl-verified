import ProposalAdmission
import PaymentWord
import ProposalPayload

/-! Constructive witness for the proposal admission predicates. The fixture
    uses a hypothetical amendment snapshot and simulated outer preflight. -/
namespace XRPL.ProposalPayment
open ProposalCreate ProposalAdmission

def rules : Activation.Rules := ⟨[],[AmendmentTable.featureCosign.id]⟩

/-- Reuse the direct XRP Payment field projections, without a signature. -/
def payment : PaymentPacket.Packet := ⟨0,1000000,20,[],[],42,84⟩

def packet : Packet := {
  account := payment.src, ticket := none, expiration := 1010
  tx := {
    kind := some 0, account := payment.src, sequence := payment.seq,
    pubKey := some payment.key, ticket := some 9
    payload := [(393217,NativeWire.amount payment.amount),(393224,NativeWire.amount payment.fee),
      (524291,NativeWire.account (some payment.dst))]}}

def fees : StoredPolicy.Fees := ⟨1000000,200000⟩

def word := PaymentWord.observe rules payment fees none

def outer : GateDispatch.Request := {
  tx := {kind := 95, src := payment.src, fee := some 10, sig := {key := some []}}
  sequence := 12, previous := false, network := 0, dry := true, proposal := false, parent := false}

def fields : List Nested.Node :=
  [.scalar ⟨65538,true,0⟩,.scalar ⟨131076,true,0⟩,.scalar ⟨131113,false,9⟩,
   .scalar ⟨393217,false,payment.amount.toNat⟩,.scalar ⟨393224,false,payment.fee.toNat⟩,
   .scalar ⟨458755,true,0⟩,.scalar ⟨524289,false,payment.src⟩,.scalar ⟨524291,false,payment.dst⟩]

def useCalls (extra : Bool) (mask : Nat) (specific : Int) : Inner := {
  request := {outer with tx := CommonFlight.paymentTx payment false}
  calls := {
    extra := extra, mask := mask,
    delegable := true, granular := true, validity := .sigBad,
    specific := specific, post := 0, threw := false}
  observations := LocalPayment.observations, fields := fields}

def inner := useCalls (PaymentTerms.features word == 1) (PaymentTerms.flag_mask word).toNat
  (PaymentTerms.flight word 0 0).toInt

def ledger : ProposalAuthority.Ledger := {
  close := 1000, seq := 100
  accounts := fun a => if a = 42 then some false else none
  signers := fun _ => .absent
  permission := fun _ => ⟨false,false,false,false,false⟩
  semantic := fun _ => .noDelegate
  tickets := fun t => t == (42,9)
  proposals := fun _ => none}

set_option maxRecDepth 12000 in
theorem payment_code : inner.calls.specific = 0 ∧ inner.calls.extra = true ∧
    inner.calls.mask = 0x3ff0ffff := by
  have e := PaymentWord.extras rules payment fees none
  have g : PaymentTerms.flight word 0 0 = 0 := by
    simp [-BitVec.getLsbD_eq_getElem,PaymentTerms.flight,word,PaymentWord.observe,
      PaymentWord.bits,payment]
  constructor
  · change (PaymentTerms.flight word 0 0).toInt = 0
    rw [g]
    decide
  · change (PaymentTerms.features (PaymentWord.observe rules payment fees none) == 1) = true ∧
      (PaymentTerms.flag_mask (PaymentWord.observe rules payment fees none)).toNat = 0x3ff0ffff
    rw [e.1,e.2]
    decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem local_pass : locally packet inner = true := by
  have check : ∃ out, FormatCheck.check true 0 (fields.map Nested.top) = some (.ok out) := by
    exact ⟨_,rfl⟩
  obtain ⟨out,ok⟩ := check
  have tag : MptCheck.typeIn (fields.map Nested.top) = some 0 := by decide
  have pass : Decoded.check false 0 fields LocalPayment.observations.mpt = some out := by
    rw [Decoded.steps]
    refine ⟨⟨by simp [ObjectOrder.Ordered],ok⟩,?_,tag,?_⟩
    · simp only [fields,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
        implies_true,and_true,LocalPayment.scalar]
      repeat' first | apply And.intro | decide
    exact (MptCheck.tagged_rules tag ok).mpr (by intros; contradiction)
  change LocalChecks.localChecks LocalPayment.observations 0 fields = true
  rw [LocalChecks.localChecks,LocalChecks.base,pass]
  simp only [Option.isSome_some,Bool.true_and]
  decide

set_option maxRecDepth 12000 in
theorem reduce : inner = useCalls true 0x3ff0ffff 0 := by
  change useCalls inner.calls.extra inner.calls.mask inner.calls.specific = _
  rw [payment_code.2.1,payment_code.2.2,payment_code.1]

theorem accepted_inner : innerCode rules packet inner = 0 := by
  rw [reduce]
  decide

theorem accepted_flight : inspect rules packet (some inner) = 0 := by
  rw [inspect,accepted_inner,local_pass]
  decide

theorem accepted_outer (v : CommonFlight.Validity) : run rules packet outer v (some inner) = 0 := by
  rw [run,accepted_flight]
  cases v <;> decide

theorem accepted_claim : claim packet (ProposalAuthority.view packet ledger) = 0 := by decide

theorem accepted (v : CommonFlight.Validity) : admission rules packet outer v (some inner) ledger = 0 := by
  simp [admission,accepted_outer,accepted_claim]

def replayLedger (row : ProposalHelpers.Row) : ProposalAuthority.Ledger :=
  {ledger with proposals := fun k => if k = key packet then some row else none}

theorem duplicate (v : CommonFlight.Validity) (row : ProposalHelpers.Row) :
    admission rules packet outer v (some inner) (replayLedger row) = 149 := by
  have obs : ProposalAuthority.view packet (replayLedger row) =
      {ProposalAuthority.view packet ledger with duplicate := true} := by
    simp [ProposalAuthority.view,replayLedger,ProposalAuthority.grant]
  simp [admission,accepted_outer,obs,replay accepted_claim]

theorem off (v : CommonFlight.Validity) :
    admission ⟨[],[]⟩ packet outer v (some inner) ledger = -273 := by
  have code : run ⟨[],[]⟩ packet outer v (some inner) = -273 :=
    disabled (by decide) (by decide)
  simp [admission,code]

theorem bound : packet.tx = ProposalHelpers.binding (ProposalPayload.payment payment 9) := rfl

theorem payload_valid :
    ProposalPayload.WellFormed (fun _ => []) ProposalPayload.paymentReader packet.tx := by
  rw [bound]
  exact ProposalPayload.bound_ok (ProposalPayload.payment_ok (by decide) (by decide))

theorem payload_codes : (ProposalPayload.selected packet.tx).map Prod.fst =
    (fields.map Nested.top).map Template.Field.code := by
  have one : ((ProposalPayload.selected packet.tx).map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.mpr (ProposalPayload.ordered payload_valid.1)
  have two : ((fields.map Nested.top).map Template.Field.code).Pairwise (· < ·) := by decide
  apply List.Perm.eq_of_sorted (fun _ _ a b => by omega) one two
  apply List.Perm.trans ((ProposalPayload.parts payload_valid.1).map Prod.fst)
  change List.Perm [65538,131076,131113,458755,524289,393217,393224,524291]
    [65538,131076,131113,393217,393224,458755,524289,524291]
  exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
    (List.perm_append_comm (l₁ := [458755,524289]) (l₂ := [393217,393224]) |>.append_right [524291])))

theorem nonvacuous (v : CommonFlight.Validity) :
    ∃ x p l, admission rules x outer v (some p) l = 0 ∧ key x = (42,9) ∧
      x.tx.kind = some 0 ∧ x.tx.sequence = 0 ∧ x.tx.pubKey = some [] ∧
      l.tickets (42,9) = true ∧ l.proposals (42,9) = none :=
  ⟨packet,inner,ledger,accepted v,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Non-simulated outer request. Its key and signature are shape placeholders.
    Signature verification is an explicit input to the dispatcher. -/
def submitted : GateDispatch.Request :=
  {outer with dry := false, tx := {outer.tx with sig := {
    key := some (0xed :: List.replicate 32 7), signature := some (List.replicate 64 9)}}}

theorem submitted_outer (v : CommonFlight.Validity) :
    run rules packet submitted v (some inner) = if v = .sigBad then -277 else 0 := by
  rw [run,accepted_flight]
  cases v <;> decide

theorem submitted_pass : admission rules packet submitted .valid (some inner) ledger = 0 := by
  simp [admission,submitted_outer,accepted_claim]

theorem submitted_bad :
    admission rules packet submitted .sigBad (some inner) ledger = -277 := by
  simp [admission,submitted_outer]

theorem submitted_duplicate (row : ProposalHelpers.Row) :
    admission rules packet submitted .valid (some inner) (replayLedger row) = 149 := by
  have same := duplicate .valid row
  simpa [admission,submitted_outer,accepted_outer] using same


end XRPL.ProposalPayment
