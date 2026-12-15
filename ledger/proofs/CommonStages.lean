import FeeSettings
import TreeUpdate

/-! Ordered common preclaim decisions. The extended cases consume observations
    from one view. CommonClaim specializes these stages to stored account data. -/
namespace XRPL.CommonStages
open SHAMap

/-- Selected release NotTEC outcomes. No fee-claiming constructor. -/
inductive Early where
  | success | badFee | invalid | invalidFlag | unknown | seqAndTicket
  | already | badAuth | exception | internal | pastSeq | wrongPrior
  | masterDisabled | maxLedger | badSignature | badQuorum | notMultiSigning | noTicket
  | noAccount | preSeq | preTicket | noDelegate | noPermission | ticketReserved
  deriving DecidableEq, Repr

def code : Early → Int
  | .success => 0
  | .badFee => -295
  | .invalid => -277
  | .invalidFlag => -276
  | .unknown => -264
  | .seqAndTicket => -263
  | .already => -198
  | .badAuth => -196
  | .exception => -193
  | .internal => -192
  | .pastSeq => -190
  | .wrongPrior => -189
  | .masterDisabled => -188
  | .maxLedger => -187
  | .badSignature => -186
  | .badQuorum => -185
  | .notMultiSigning => -184
  | .noTicket => -180
  | .noAccount => -96
  | .preSeq => -92
  | .preTicket => -88
  | .noDelegate => -85
  | .noPermission => -83
  | .ticketReserved => -82

theorem nonpositive (r : Early) : code r ≤ 0 := by cases r <;> decide

theorem code_zero (r : Early) : code r = 0 ↔ r = .success := by cases r <;> decide

/-- Transaction Sequence zero and a present TicketSequence selects a ticket.
    A missing ticket field always selects the ordinary sequence. -/
def checkSeqProxy (source : Option Nat) (seq : Nat) (ticket : Option Nat)
    (existsTicket cosign canConsume : Bool) : Early :=
  match source with
  | none => .noAccount
  | some n =>
    match ticket with
    | none =>
      if n = seq then .success else if n < seq then .preSeq else .pastSeq
    | some k =>
      if seq ≠ 0 then .seqAndTicket
      else if n ≤ k then .preTicket
      else if !existsTicket then .noTicket
      else if cosign && !canConsume then .ticketReserved else .success

theorem seq_ordinary (n seq : Nat) (found cosign consume : Bool) :
    checkSeqProxy (some n) seq none found cosign consume =
      if n < seq then .preSeq else if seq < n then .pastSeq else .success := by
  unfold checkSeqProxy
  simp only
  repeat' (first | rfl | omega | split)

theorem seq_zero (found cosign consume : Bool) :
    checkSeqProxy (some 0) 0 none found cosign consume = .success := rfl

theorem ticket_success (n seq k : Nat) (found cosign consume : Bool) :
    checkSeqProxy (some n) seq (some k) found cosign consume = .success ↔
      seq = 0 ∧ k < n ∧ found = true ∧ (cosign = true → consume = true) := by
  by_cases same : seq = 0
  · by_cases future : n ≤ k
    · simp [checkSeqProxy,same,future,Nat.not_lt.mpr future]
    cases found <;> cases cosign <;> cases consume <;>
      simp [checkSeqProxy,same,future,Nat.lt_of_not_le future]
  simp [checkSeqProxy,same]

theorem missing_ticket (n k : Nat) (cosign consume : Bool) :
    checkSeqProxy (some n) 0 (some k) false cosign consume =
      if n ≤ k then .preTicket else .noTicket := by simp [checkSeqProxy]

theorem reserved_ticket {n k : Nat} (past : k < n) :
    checkSeqProxy (some n) 0 (some k) true true false = .ticketReserved := by
  simp [checkSeqProxy,Nat.not_le.mpr past]

/-- Outer none means absent source. An absent optional AccountTxnID on
    an existing account reads as zero, independently of PreviousTxnID. -/
def checkPriorTxAndLastLedger (account : Option (Option Digest)) (prior : Option Digest)
    (height : Nat) (last : Option Nat) (seen : Bool) : Early :=
  match account with
  | none => .noAccount
  | some expected =>
    if prior.any (fun id => !TreeUpdate.sameKey (expected.getD zeroDigest) id) then .wrongPrior
    else if last.any (fun n => decide (height > n)) then .maxLedger
    else if seen then .already else .success

theorem ite_eq_iff {α : Type} (p : Prop) [Decidable p] (a b c : α) :
    (if p then a else b) = c ↔ (p ∧ a = c) ∨ (¬p ∧ b = c) := by
  by_cases h : p <;> simp [h]

theorem prior_success (old prior : Option Digest) (height : Nat) (last : Option Nat) (seen : Bool) :
    checkPriorTxAndLastLedger (some old) prior height last seen = .success ↔
      (∀ id, prior = some id → old.getD zeroDigest = id) ∧
      (∀ n, last = some n → height ≤ n) ∧ seen = false := by
  cases prior <;> cases last <;>
    simp [checkPriorTxAndLastLedger,ite_eq_iff,TreeUpdate.sameKey_iff]

theorem prior_first (old id : Digest) (bad : old ≠ id)
    (height : Nat) (last : Option Nat) (seen : Bool) :
    checkPriorTxAndLastLedger (some (some old)) (some id) height last seen = .wrongPrior := by
  simp [checkPriorTxAndLastLedger,TreeUpdate.sameKey_iff,bad]

theorem last_inclusive (height : Nat) :
    checkPriorTxAndLastLedger (some none) (some zeroDigest) height (some height) false =
      .success := by simp [checkPriorTxAndLastLedger,TreeUpdate.sameKey_iff]

theorem expired_before_duplicate {height last : Nat} (late : last < height) :
    checkPriorTxAndLastLedger (some none) none height (some last) true = .maxLedger := by
  simp [checkPriorTxAndLastLedger,late]

structure Sponsor where
  id : Nat
  forFee : Bool
  forReserve : Bool
  accountExists : Bool
  coSigned : Bool
  relation : Bool
  requireFee : Bool
  requireReserve : Bool

def checkSponsor (delegate : Option Nat) (sponsor : Option Sponsor) : Early :=
  match sponsor with
  | none => .success
  | some s =>
    if delegate.isSome && s.forReserve then .invalid
    else if !s.accountExists then .noAccount
    else if s.coSigned then .success
    else if !s.relation then .noPermission
    else if s.forFee && s.requireFee then .noPermission
    else if s.forReserve && s.requireReserve then .noPermission
    else .success

theorem sponsor_iff (delegate : Option Nat) (s : Sponsor) :
    checkSponsor delegate (some s) = .success ↔
      (delegate = none ∨ s.forReserve = false) ∧ s.accountExists = true ∧
      (s.coSigned = true ∨ (s.relation = true ∧ (s.forFee = true → s.requireFee = false) ∧
        (s.forReserve = true → s.requireReserve = false))) := by
  cases delegate <;> cases res : s.forReserve <;> cases co : s.coSigned <;>
    simp [checkSponsor,res,co,ite_eq_iff]

structure Permission where
  row : Bool
  whole : Bool
  granular : Bool
  held : Bool
  sandbox : Bool

/-- Return the result and whether the successful path retains granular
    permissions requiring a type-specific semantics check. -/
def checkPermission (delegate : Option Nat) (p : Permission) : Early × Bool :=
  if delegate.isNone then (.success,false)
  else if !p.row then (.noDelegate,false)
  else if p.whole then (.success,false)
  else if !p.granular then (.noDelegate,false)
  else if !p.held then (.noDelegate,false)
  else if !p.sandbox then (.noDelegate,true)
  else (.success,true)

def invokeCheckPermission (delegate : Option Nat) (p : Permission) (semantic : Early) : Early :=
  let (ret,held) := checkPermission delegate p
  if ret ≠ .success ∨ held = false then ret else semantic

theorem permission_iff (d : Nat) (p : Permission) (semantic : Early) :
    invokeCheckPermission (some d) p semantic = .success ↔
      p.row = true ∧ (p.whole = true ∨ (p.granular = true ∧ p.held = true ∧
        p.sandbox = true ∧ semantic = .success)) := by
  cases h : p.row <;> cases whole : p.whole <;>
    simp [invokeCheckPermission,checkPermission,h,whole]
  cases g : p.granular <;> cases held : p.held <;> cases check : p.sandbox <;> simp

/-- Payment rejects XRP on the granular path. Full permission wins first. -/
theorem xrp_permission (d : Nat) (p : Permission) :
    invokeCheckPermission (some d) p .noDelegate = .success ↔
      p.row = true ∧ p.whole = true := by simp [permission_iff]

theorem ordinary_permission (p : Permission) (semantic : Early) :
    invokeCheckPermission none p semantic = .success := rfl

def checkSingleSign (account signer : Nat) (r : Authorization.Root) : Early :=
  if r.regular = some signer then .success
  else if !r.disabled && account == signer then .success
  else if r.disabled && account == signer then .masterDisabled else .badAuth

theorem single_agrees (account signer : Nat) (r : Authorization.Root) :
    checkSingleSign account signer r = .success ↔ Authorization.single account signer r = true := by
  by_cases regular : r.regular = some signer
  · simp [checkSingleSign,regular,Authorization.single_iff]
  cases master : r.disabled <;> simp [checkSingleSign,regular,master,Authorization.single_iff,ite_eq_iff]

theorem single_disabled (a k : Nat) (r : Authorization.Root) :
    checkSingleSign a k r = .masterDisabled ↔
      r.regular ≠ some k ∧ r.disabled = true ∧ a = k := by
  cases d : r.disabled <;> simp [checkSingleSign,d,ite_eq_iff]

theorem single_bad (a k : Nat) (r : Authorization.Root) :
    checkSingleSign a k r = .badAuth ↔ r.regular ≠ some k ∧ a ≠ k := by
  cases d : r.disabled <;> simp [checkSingleSign,d,ite_eq_iff]

/-- Observed signature shape and externally derived signer. Missing signer
    denotes failure of publicKeyType. Multisign and sponsor recursion supply
    their own non-claiming verdicts. -/
structure Signature where
  pseudoGate : Bool := false
  pseudo : Bool := false
  innerBatch : Bool := false
  dryRun : Bool := false
  keyPresent : Bool := true
  signaturePresent : Bool := true
  sponsorPresent : Bool := false
  sponsorCheck : Option Early := none
  multiCheck : Option Early := none
  permitUncreated : Bool := false
  signer : Option Nat := none

def authorize (account : Nat) (root : Option Authorization.Root) (sig : Signature) : Early :=
  match sig.multiCheck with
  | some verdict => verdict
  | none =>
    match sig.signer with
    | none => .badAuth
    | some signer =>
      match root with
      | none =>
        if !sig.permitUncreated then .noAccount
        else if account ≠ signer then .badAuth else .success
      | some r => checkSingleSign account signer r

def checkSign (account : Nat) (root : Option Authorization.Root) (sig : Signature) : Early :=
  if sig.pseudoGate && sig.pseudo then .badAuth
  else if sig.innerBatch then
    if sig.signaturePresent || sig.keyPresent || sig.multiCheck.isSome then .invalidFlag
    else .success
  else if sig.dryRun && !sig.keyPresent && sig.multiCheck.isNone then .success
  else if sig.sponsorCheck.isSome && !sig.sponsorPresent then .internal
  else if sig.sponsorCheck.getD .success ≠ .success then sig.sponsorCheck.getD .success
  else authorize account root sig

theorem pseudo_first (a : Nat) (r : Option Authorization.Root) (sig : Signature) :
    checkSign a r {sig with pseudoGate := true, pseudo := true} = .badAuth := rfl

theorem batch_sign (a : Nat) (r : Option Authorization.Root) (sig : Signature) :
    checkSign a r {sig with pseudo := false, innerBatch := true} = .success ↔
      sig.signaturePresent = false ∧ sig.keyPresent = false ∧ sig.multiCheck = none := by
  cases m : sig.multiCheck <;> simp [checkSign,m,ite_eq_iff,and_assoc]

theorem signer_gate (a k : Nat) (r : Authorization.Root) :
    checkSign a (some r) {signer := some k} = .success ↔
      Authorization.single a k r = true := single_agrees a k r

theorem uncreated (a k : Nat) (permit : Bool) :
    checkSign a none {signer := some k,permitUncreated := permit} = .success ↔
      permit = true ∧ a = k := by
  simp [checkSign,authorize,ite_eq_iff]

theorem sponsor_before_multi (a : Nat) (r : Option Authorization.Root) (ret multi : Early)
    (bad : ret ≠ .success) :
    checkSign a r {sponsorPresent := true, sponsorCheck := some ret, multiCheck := some multi} =
      ret := by simp [checkSign,bad]

/-- First non-success through the signature stage in applySteps.cpp. -/
def preSig (seq prior sponsor permission sign : Early) : Early :=
  if seq ≠ .success then seq
  else if prior ≠ .success then prior
  else if sponsor ≠ .success then sponsor
  else if permission ≠ .success then permission
  else sign

theorem preSig_iff (seq prior sponsor permission sign : Early) :
    preSig seq prior sponsor permission sign = .success ↔
      seq = .success ∧ prior = .success ∧ sponsor = .success ∧
      permission = .success ∧ sign = .success := by simp [preSig,ite_eq_iff]

theorem preSig_order (seq prior sponsor permission sign : Early) :
    preSig seq prior sponsor permission sign =
      ([seq,prior,sponsor,permission,sign].find? (fun a => a != .success)).getD .success := by
  simp only [preSig,List.find?_cons,bne_iff_ne,List.find?_nil]
  repeat' (first | rfl | split)
  all_goals simp_all

def calculateBaseFee (fees : FeeSettings.Schedule) (signers sponsorSigners : Nat) : Int :=
  fees.base + ((signers + sponsorSigners : Nat) : Int) * fees.base

theorem base_algebra (fees : FeeSettings.Schedule) (signers sponsorSigners : Nat) :
    calculateBaseFee fees signers sponsorSigners =
      ((1 + signers + sponsorSigners : Nat) : Int) * fees.base := by
  rw [Nat.add_assoc]
  simp [calculateBaseFee,Int.add_mul]

theorem single_fee (fees : FeeSettings.Schedule) : calculateBaseFee fees 0 0 = fees.base := by
  simp [calculateBaseFee]


inductive Payer where
  | account (id : Nat)
  | delegate (id : Nat)
  | preFunded (sponsor initiator : Nat)
  | coSigned (sponsor : Nat)
  deriving DecidableEq, Repr

def initiator (src : Nat) (delegate : Option Nat) : Nat := delegate.getD src

def getFeePayer (src : Nat) (delegate : Option Nat) (sponsor : Option Sponsor) : Payer :=
  let ordinary := match delegate with
    | none => Payer.account src
    | some d => Payer.delegate d
  match sponsor with
  | none => ordinary
  | some s =>
    if s.forFee then
      if s.relation then .preFunded s.id (initiator src delegate) else .coSigned s.id
    else ordinary

theorem preFunded_first (src : Nat) (delegate : Option Nat) (s : Sponsor) :
    getFeePayer src delegate (some {s with forFee := true,relation := true}) =
      .preFunded s.id (initiator src delegate) := rfl

theorem coSigned_required (src : Nat) (d : Option Nat) (s : Sponsor)
    (pass : checkSponsor d (some s) = .success)
    (chosen : getFeePayer src d (some s) = .coSigned s.id) : s.coSigned = true := by
  have h := (sponsor_iff d s).mp pass
  by_cases fee : s.forFee = true
  · have no : s.relation = false := by
      cases rel : s.relation
      · rfl
      simp [getFeePayer,fee,rel] at chosen
    rcases h.2.2 with yes|yes
    · exact yes
    exact False.elim (Bool.noConfusion (no.symm.trans yes.1))
  cases d <;> simp [getFeePayer,fee] at chosen

inductive PayerRow where
  | account (balance reserve : Int)
  | funding (amount limit : Option Int)
  | other
  deriving DecidableEq, Repr

def spendable (payer : Payer) (row : Option PayerRow) : Except Early Int :=
  match payer, row with
  | .preFunded .., some (.funding amount limit) =>
    let available := amount.getD 0
    .ok (match limit with | none => available | some cap => min available cap)
  | .preFunded .., _ => .error .internal
  | _, none => .error .noAccount
  | .coSigned _, some (.account balance reserve) => .ok (balance - reserve)
  | _, some (.account balance _) => .ok balance
  | _, _ => .error .internal

theorem capped (s d : Nat) (amount : Option Int) (limit : Int) :
    spendable (.preFunded s d) (some (.funding amount (some limit))) =
      .ok (min (amount.getD 0) limit) := rfl

theorem reserve_difference (s : Nat) (balance reserve : Int) :
    spendable (.account s) (some (.account balance reserve)) = .ok balance ∧
      spendable (.delegate s) (some (.account balance reserve)) = .ok balance ∧
      spendable (.coSigned s) (some (.account balance reserve)) = .ok (balance - reserve) :=
  ⟨rfl,rfl,rfl⟩

/-- A closed view has no fee minimum here. An open view supplies the
    load-adjusted threshold. Exceptions during scaling are handled separately. -/
def paymentFunds (isOpen : Bool) (paid available : Int) : Int :=
  if available < paid then
    if 0 < available ∧ isOpen = false then 136 else -97
  else 0

def checkFee (amount : Option Int) (batch : Bool) (minimum : Option Int)
    (payer : Payer) (row : Option PayerRow) : Int :=
  match amount with
  | none => code .badFee
  | some paid =>
    if batch then if paid = 0 then 0 else code .badFee
    else if paid > Accounting.cap ∨ paid < 0 then code .badFee
    else if minimum.any (fun due => decide (paid < due)) then -394
    else if paid = 0 then 0
    else match spendable payer row with
      | .error ret => code ret
      | .ok limit => paymentFunds minimum.isSome paid limit

theorem funds_success (openView : Bool) (paid available : Int) :
    paymentFunds openView paid available = 0 ↔ paid ≤ available := by
  unfold paymentFunds
  split
  · split <;> omega
  omega

theorem funds_shortfall (openView : Bool) (paid available : Int) :
    paymentFunds openView paid available = 136 ↔
      available < paid ∧ 0 < available ∧ openView = false := by
  simp [paymentFunds,ite_eq_iff]

theorem funds_retry (openView : Bool) (paid available : Int) :
    paymentFunds openView paid available = -97 ↔
      available < paid ∧ (available ≤ 0 ∨ openView = true) := by
  cases openView <;> simp [paymentFunds,ite_eq_iff]

theorem zero_without_payer (payer : Payer) (row : Option PayerRow) :
    checkFee (some 0) false none payer row = 0 := by
  simp [checkFee,Accounting.cap]

theorem batch_iff (paid : Int) (minimum : Option Int) (payer : Payer)
    (row : Option PayerRow) :
    checkFee (some paid) true minimum payer row = 0 ↔ paid = 0 := by
  simp [checkFee,ite_eq_iff,code]

theorem open_minimum {paid due : Int} (legal : NativeWire.legal true paid) (small : paid < due)
    (payer : Payer) (row : Option PayerRow) :
    checkFee (some paid) false (some due) payer row = -394 := by
  have valid : ¬ (paid > Accounting.cap ∨ paid < 0) := by
    simp [NativeWire.legal,Accounting.cap] at *
    omega
  simp [checkFee,valid,small]

theorem fee_decision {paid available : Int} {payer : Payer} {row : Option PayerRow}
    (legal : NativeWire.legal true paid) (enoughForZero : 0 ≤ available)
    (funds : spendable payer row = .ok available) (minimum : Option Int) :
    checkFee (some paid) false minimum payer row =
      if minimum.any (fun due => decide (paid < due)) then -394
      else paymentFunds minimum.isSome paid available := by
  have valid : ¬ (paid > Accounting.cap ∨ paid < 0) := by
    simp [NativeWire.legal,Accounting.cap] at *
    omega
  by_cases free : paid = 0
  · subst paid
    simp [checkFee,Accounting.cap,paymentFunds,Int.not_lt.mpr enoughForZero]
  simp [checkFee,valid,free,funds]

theorem spendable_error {payer : Payer} {row : Option PayerRow} {e : Early}
    (fail : spendable payer row = .error e) : e = .internal ∨ e = .noAccount := by
  cases payer <;> cases row with
  | none => simp [spendable] at fail; simp [← fail]
  | some record => cases record <;> simp [spendable] at fail <;> simp [← fail]

theorem fee_shortfall {amount minimum : Option Int} {batch : Bool} {payer : Payer}
    {row : Option PayerRow} :
    checkFee amount batch minimum payer row = 136 ↔
      batch = false ∧ minimum = none ∧
      ∃ paid available, amount = some paid ∧ paid ≤ Accounting.cap ∧
        spendable payer row = .ok available ∧ 0 < available ∧ available < paid := by
  cases amount with
  | none => simp [checkFee,code]
  | some paid =>
    cases batch
    · cases funds : spendable payer row with
      | error e =>
        have bound := nonpositive e
        have ne : code e ≠ 136 := by omega
        simp [checkFee,funds,ite_eq_iff,ne,show code .badFee ≠ 136 by decide]
      | ok available =>
        cases minimum <;>
          simp [checkFee,funds,ite_eq_iff,funds_shortfall,show code .badFee ≠ 136 by decide] <;>
          omega
    simp [checkFee,ite_eq_iff,code]


theorem fee_success {amount minimum : Option Int} {batch : Bool} {payer : Payer}
    {row : Option PayerRow} :
    checkFee amount batch minimum payer row = 0 ↔
      ∃ paid, amount = some paid ∧
        ((batch = true ∧ paid = 0) ∨ (batch = false ∧ 0 ≤ paid ∧ paid ≤ Accounting.cap ∧
          (∀ due, minimum = some due → due ≤ paid) ∧
          (paid = 0 ∨ ∃ available, spendable payer row = .ok available ∧ paid ≤ available))) := by
  cases amount with
  | none => simp [checkFee,code]
  | some paid =>
    cases batch
    · cases funds : spendable payer row with
      | error e =>
        have ne : code e ≠ 0 := by
          rcases spendable_error funds with rfl|rfl <;> decide
        cases minimum <;>
          simp [checkFee,funds,ite_eq_iff,ne,show code .badFee ≠ 0 by decide] <;> omega
      | ok available =>
        cases minimum <;>
          simp [checkFee,funds,ite_eq_iff,funds_success,show code .badFee ≠ 0 by decide] <;> omega
    simp [batch_iff]

theorem fee_outcomes (amount minimum : Option Int) (batch : Bool) (payer : Payer)
    (row : Option PayerRow) :
    checkFee amount batch minimum payer row ∈ ([0,136,-295,-394,-97,-96,-192] : List Int) := by
  cases amount with
  | none => simp [checkFee,code]
  | some paid =>
    cases funds : spendable payer row with
    | error err =>
      rcases spendable_error funds with rfl|rfl <;>
        simp only [checkFee,funds,code] <;> repeat' (first | decide | split)
    | ok limit =>
      simp only [checkFee,funds,code,paymentFunds]
      repeat' (first | decide | split)

/-- Ordered gate for a recognized transaction type following successful
    preflight. The zero-account branch skips common checks. -/
inductive Base where
  | calculated (amount : Int)
  | unknown
  | exception

def common (src : Nat) (early : Early) (base : Base) (feeTest : Int → Int) : Int :=
  if src = 0 then 0
  else if early ≠ .success then code early
  else match base with
    | .unknown => code .unknown
    | .exception => code .exception
    | .calculated amount => feeTest amount

theorem common_iff (src : Nat) (early : Early) (base : Base) (feeTest : Int → Int) :
    common src early base feeTest = 0 ↔
      src = 0 ∨ (early = .success ∧ ∃ n, base = .calculated n ∧ feeTest n = 0) := by
  by_cases z : src = 0
  · simp [common,z]
  cases base <;> simp [common,z,ite_eq_iff,code_zero]

theorem common_tec {src : Nat} {seq prior sponsor permission sign : Early}
    {base : Base} {feeTest : Int → Int}
    (claim : 100 ≤ common src (preSig seq prior sponsor permission sign) base feeTest) :
    src ≠ 0 ∧ seq = .success ∧ prior = .success ∧ sponsor = .success ∧
      permission = .success ∧ sign = .success ∧
      ∃ n, base = .calculated n ∧ 100 ≤ feeTest n := by
  unfold common at claim
  split at claim
  · omega
  rename_i ne
  split at claim
  · exact False.elim (by have := nonpositive (preSig seq prior sponsor permission sign); omega)
  rename_i yes
  obtain ⟨a,b,c,d,e⟩ := (preSig_iff ..).mp (Decidable.of_not_not yes)
  refine ⟨ne,a,b,c,d,e,?_⟩
  cases base with
  | calculated amount => exact ⟨amount,rfl,claim⟩
  | unknown | exception => simp [code] at claim

def likely (retry : Bool) (result : Int) : Bool :=
  result == 0 || (decide (100 ≤ result) && !retry)

theorem likely_iff (retry : Bool) (result : Int) :
    likely retry result = true ↔ result = 0 ∨ (100 ≤ result ∧ retry = false) := by simp [likely]

theorem early_excluded (retry : Bool) {r : Early} (bad : r ≠ .success) :
    likely retry (code r) = false := by
  have ne := mt (code_zero r).mp bad
  have bound := nonpositive r
  simp [likely,ne,show ¬100 ≤ code r by omega]

theorem shortfall_likely (retry : Bool) : likely retry 136 = !retry := by cases retry <;> rfl

#print axioms prior_success
#print axioms sponsor_iff
#print axioms permission_iff
#print axioms single_agrees
#print axioms preSig_order
#print axioms fee_shortfall
#print axioms fee_success
#print axioms common_tec

end XRPL.CommonStages
