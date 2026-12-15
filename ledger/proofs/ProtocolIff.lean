import ProtocolExecution

/-! A two-sided acceptance criterion for each round, with explicit
    first-order conditions for the original six and the later groups. -/
namespace XRPL.ProtocolIff
open ProtocolInputs (Data data)
open ProtocolExact (All pass Journal attempt)
open GuardRoute (Stage)
open InvariantView (Context Attempt changes records)
open InvariantDispatch (Scope check Allowed)
open InvariantFold (scan)

structure Six (x : Context) (t : Attempt) (rc fee : Int) : Prop where
  charged : InvariantFold.feeOK fee x.authorized = true
  roots : InvariantCleanup.deleteCheck x.tx rc (records x t) = true
  clean : InvariantCleanup.cleanup x.rules (records x t) = true
  typed : (records x t).all InvariantCleanup.typeOK = true
  balances : InvariantFold.balances (scan (changes x t)) = true
  sum : InvariantFold.sumOK (scan (changes x t)) fee = true

structure Policy (x : Context) (d : Data) (p : ResetSafety.Input) (s : Stage)
    (t : Attempt) (rc fee : Int) : Prop where
  base : Six x t rc fee
  guards : GuardView.Meaning x d.base.prev.height (d.base.prev.extra s) t rc
  journal : JournalChecks.Meaning x (data d p s).prev t rc
  last : ProtocolView.Meaning x (data d p s) t rc

variable {x : Context} {d : Data} {p : ResetSafety.Input} {s : Stage} {t : Attempt}
  {j : Journal} {rc fee : Int} {scope : Scope}

theorem policy (small : (changes x t).length < 2^32) :
    All x d p s t rc fee ↔ Policy x d p s t rc fee := by
  constructor
  · intro h
    have b : Six x t rc fee :=
      ⟨Option.some.inj (h .TransactionFeeCheck (by decide)),
       Option.some.inj (h .AccountRootsNotDeleted (by decide)),
       Option.some.inj (h .AccountRootsDeletedClean (by decide)),
       Option.some.inj (h .LedgerEntryTypesMatch (by decide)),
       Option.some.inj (h .XRPBalanceChecks (by decide)),
       Option.some.inj (h .XRPNotCreated (by decide))⟩
    have g : GuardView.Checks x d.base.prev.height (d.base.prev.extra s) t rc :=
      ⟨Option.some.inj (h .NoBadOffers (by decide)),
       Option.some.inj (h .NoZeroEscrow (by decide)),
       Option.some.inj (h .NoXRPTrustLines (by decide)),
       Option.some.inj (h .NoDeepFreezeTrustLinesWithoutFreeze (by decide)),
       Option.some.inj (h .TransfersNotFrozen (by decide)),
       Option.some.inj (h .ValidNewAccountRoot (by decide)),
       Option.some.inj (h .ValidPseudoAccounts (by decide)),
       Option.some.inj (h .ObjectHasPseudoAccount (by decide))⟩
    have j : JournalChecks.Checks x (data d p s).prev t rc :=
      ⟨Option.some.inj (h .ValidNFTokenPage (by decide)),
       Option.some.inj (h .NFTokenCountTracking (by decide)),
       Option.some.inj (h .ValidClawback (by decide)),
       Option.some.inj (h .ValidPermissionedDomain (by decide)),
       Option.some.inj (h .ValidPermissionedDEX (by decide)),
       Option.some.inj (h .ValidBookDirectory (by decide)),
       Option.some.inj (h .NoModifiedUnmodifiableFields (by decide)),
       Option.some.inj (h .ValidLoan (by decide)),
       Option.some.inj (h .ValidMPTBalanceChanges (by decide)),
       Option.some.inj (h .ValidAmounts (by decide)),
       Option.some.inj (h .ValidMPTTransfer (by decide)),
       Option.some.inj (h .ValidTransactionProposal (by decide)),
       Option.some.inj (h .SponsorshipOwnerCountsMatch (by decide)),
       Option.some.inj (h .SponsorshipAccountCountMatchesField (by decide))⟩
    have v : ProtocolView.Checks x (data d p s) t rc :=
      ⟨Option.some.inj (h .ValidMPTIssuance (by decide)),
       Option.some.inj (h .ValidAMM (by decide)),
       Option.some.inj (h .ValidLoanBroker (by decide)),
       Option.some.inj (h .ValidVault (by decide)),
       Option.some.inj (h .ValidConfidentialMPToken (by decide))⟩
    exact ⟨b,(GuardView.equivalent small).mp g,(JournalChecks.equivalent small).mp j,
      (ProtocolView.equivalent small).mp v⟩
  intro ok k hk
  have b := ok.base
  have g := (GuardView.equivalent small).mpr ok.guards
  have j := (JournalChecks.equivalent small).mpr ok.journal
  have v := (ProtocolView.equivalent small).mpr ok.last
  cases k with
  | transaction => exact ((InvariantDispatch.protocol_iff _).mp hk rfl).elim
  | TransactionFeeCheck => exact congrArg some b.charged
  | AccountRootsNotDeleted => exact congrArg some b.roots
  | AccountRootsDeletedClean => exact congrArg some b.clean
  | LedgerEntryTypesMatch => exact congrArg some b.typed
  | XRPBalanceChecks => exact congrArg some b.balances
  | XRPNotCreated => exact congrArg some b.sum
  | NoBadOffers => exact congrArg some g.offers
  | NoZeroEscrow => exact congrArg some g.escrow
  | NoXRPTrustLines => exact congrArg some g.issue
  | NoDeepFreezeTrustLinesWithoutFreeze => exact congrArg some g.freeze
  | TransfersNotFrozen => exact congrArg some g.transfers
  | ValidNewAccountRoot => exact congrArg some g.creation
  | ValidPseudoAccounts => exact congrArg some g.pseudo
  | ObjectHasPseudoAccount => exact congrArg some g.deleted
  | ValidNFTokenPage => exact congrArg some j.pages
  | NFTokenCountTracking => exact congrArg some j.counts
  | ValidClawback => exact congrArg some j.claw
  | ValidPermissionedDomain => exact congrArg some j.domain
  | ValidPermissionedDEX => exact congrArg some j.offers
  | ValidBookDirectory => exact congrArg some j.books
  | NoModifiedUnmodifiableFields => exact congrArg some j.stable
  | ValidLoan => exact congrArg some j.loan
  | ValidMPTBalanceChanges => exact congrArg some j.balances
  | ValidAmounts => exact congrArg some j.amount
  | ValidMPTTransfer => exact congrArg some j.token
  | ValidTransactionProposal => exact congrArg some j.proposal
  | SponsorshipOwnerCountsMatch => exact congrArg some j.owners
  | SponsorshipAccountCountMatchesField => exact congrArg some j.accounts
  | ValidMPTIssuance => exact congrArg some v.issue
  | ValidAMM => exact congrArg some v.amm
  | ValidLoanBroker => exact congrArg some v.broker
  | ValidVault => exact congrArg some v.vaultCheck
  | ValidConfidentialMPToken => exact congrArg some v.confidential

theorem preserved (small : (changes x (attempt j)).length < 2^32) (legal : Allowed rc) :
    check scope rc (pass x d p s j rc fee) = rc ↔ Policy x d p s (attempt j) rc fee :=
  (ProtocolExact.enforces legal).trans (policy small)

theorem rejected (small : (changes x (attempt j)).length < 2^32)
    (no : ¬ Policy x d p s (attempt j) rc fee) :
    check scope rc (pass x d p s j rc fee) = InvariantDispatch.failCode rc :=
  InvariantDispatch.failure_code fun h => no ((policy small).mp (ProtocolExact.exact_pass.mp h))

theorem retained {i : InvariantRun.InputViews} {a : InvariantFallback.Candidate}
    (h : InvariantCommit.Posted x (ProtocolView.model x d i) a) :
    Policy x d i.payer (GuardRoute.round x (ProtocolView.model x d i))
      (ProtocolView.view x d i) a.code a.fee :=
  (policy (ProtocolView.ready h).size).mp (ProtocolExact.selected_all h)

end XRPL.ProtocolIff
