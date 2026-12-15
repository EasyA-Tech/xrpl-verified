import Template
import Catalog
-- Generated from release declarations by tools/catalog.py.
namespace XRPL.Registry
open Template
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

structure Format where
  tx : Bool
  kind : Nat
  fields : List Spec

def tag (f : Format) : Nat := if f.tx then 65538 else 65537

def distinct : List Nat → Bool
  | [] => true
  | k::ks => !(ks.contains k) && distinct ks

theorem distinct_keys {ks : List Nat} (ok : distinct ks = true) : ks.Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp [distinct] at ok
    exact List.nodup_cons.mpr ⟨ok.1,ih ok.2⟩

def proper (f : Format) :=
  distinct (f.fields.map Spec.code) &&
  f.fields.all (fun s => Catalog.encodable s.code && !(discardable s.code)) &&
  f.fields.any (fun s => decide (s.code = tag f ∧ s.style = .required))

def countStyle (style : Style) (formats : List Format) : Nat :=
  (formats.map fun f => (f.fields.filter fun s => s.style == style).length).sum

def transactionsCommon : List Spec := [⟨65538, .required⟩, ⟨131074, .optional⟩, ⟨131075, .optional⟩, ⟨524289, .required⟩, ⟨131076, .required⟩, ⟨327685, .optional⟩, ⟨131099, .optional⟩, ⟨327689, .optional⟩, ⟨393224, .required⟩, ⟨131101, .optional⟩, ⟨983049, .optional⟩, ⟨458755, .required⟩, ⟨131113, .optional⟩, ⟨458756, .optional⟩, ⟨983043, .optional⟩, ⟨131073, .optional⟩, ⟨524300, .optional⟩, ⟨524315, .optional⟩, ⟨131146, .optional⟩, ⟨917542, .optional⟩]
def transactions : List Format := [
  ⟨true, 0, [⟨524291, .required⟩, ⟨393217, .required⟩, ⟨393225, .optional⟩, ⟨1179649, .defaulted⟩, ⟨327697, .optional⟩, ⟨131086, .optional⟩, ⟨393226, .optional⟩, ⟨1245189, .optional⟩, ⟨327714, .optional⟩] ++ transactionsCommon⟩, -- Payment
  ⟨true, 1, [⟨524291, .required⟩, ⟨131086, .optional⟩, ⟨393217, .required⟩, ⟨458769, .optional⟩, ⟨131108, .optional⟩, ⟨131109, .optional⟩, ⟨458799, .optional⟩, ⟨458779, .optional⟩] ++ transactionsCommon⟩, -- EscrowCreate
  ⟨true, 2, [⟨524290, .required⟩, ⟨131097, .required⟩, ⟨458768, .optional⟩, ⟨458769, .optional⟩, ⟨1245189, .optional⟩, ⟨131156, .optional⟩] ++ transactionsCommon⟩, -- EscrowFinish
  ⟨true, 3, [⟨262145, .optional⟩, ⟨327687, .optional⟩, ⟨131084, .optional⟩, ⟨458754, .optional⟩, ⟨458759, .optional⟩, ⟨131083, .optional⟩, ⟨131105, .optional⟩, ⟨131106, .optional⟩, ⟨1048592, .optional⟩, ⟨524297, .optional⟩] ++ transactionsCommon⟩, -- AccountSet
  ⟨true, 4, [⟨524290, .required⟩, ⟨131097, .required⟩] ++ transactionsCommon⟩, -- EscrowCancel
  ⟨true, 5, [⟨524296, .optional⟩] ++ transactionsCommon⟩, -- SetRegularKey
  ⟨true, 7, [⟨393220, .required⟩, ⟨393221, .required⟩, ⟨131082, .optional⟩, ⟨131097, .optional⟩, ⟨327714, .optional⟩] ++ transactionsCommon⟩, -- OfferCreate
  ⟨true, 8, [⟨131097, .required⟩] ++ transactionsCommon⟩, -- OfferCancel
  ⟨true, 10, [⟨131112, .required⟩] ++ transactionsCommon⟩, -- TicketCreate
  ⟨true, 12, [⟨131107, .required⟩, ⟨983044, .optional⟩] ++ transactionsCommon⟩, -- SignerListSet
  ⟨true, 13, [⟨524291, .required⟩, ⟨393217, .required⟩, ⟨131111, .required⟩, ⟨458753, .required⟩, ⟨131108, .optional⟩, ⟨131086, .optional⟩] ++ transactionsCommon⟩, -- PaymentChannelCreate
  ⟨true, 14, [⟨327702, .required⟩, ⟨393217, .required⟩, ⟨131082, .optional⟩] ++ transactionsCommon⟩, -- PaymentChannelFund
  ⟨true, 15, [⟨327702, .required⟩, ⟨393217, .optional⟩, ⟨393218, .optional⟩, ⟨458758, .optional⟩, ⟨458753, .optional⟩, ⟨1245189, .optional⟩] ++ transactionsCommon⟩, -- PaymentChannelClaim
  ⟨true, 16, [⟨524291, .required⟩, ⟨393225, .required⟩, ⟨131082, .optional⟩, ⟨131086, .optional⟩, ⟨327697, .optional⟩] ++ transactionsCommon⟩, -- CheckCreate
  ⟨true, 17, [⟨327704, .required⟩, ⟨393217, .optional⟩, ⟨393226, .optional⟩] ++ transactionsCommon⟩, -- CheckCash
  ⟨true, 18, [⟨327704, .required⟩] ++ transactionsCommon⟩, -- CheckCancel
  ⟨true, 19, [⟨524293, .optional⟩, ⟨524294, .optional⟩, ⟨983066, .optional⟩, ⟨983067, .optional⟩] ++ transactionsCommon⟩, -- DepositPreauth
  ⟨true, 20, [⟨393219, .optional⟩, ⟨131092, .optional⟩, ⟨131093, .optional⟩] ++ transactionsCommon⟩, -- TrustSet
  ⟨true, 21, [⟨524291, .required⟩, ⟨131086, .optional⟩, ⟨1245189, .optional⟩] ++ transactionsCommon⟩, -- AccountDelete
  ⟨true, 25, [⟨131114, .required⟩, ⟨65540, .optional⟩, ⟨524292, .optional⟩, ⟨458757, .optional⟩, ⟨393217, .optional⟩, ⟨524291, .optional⟩, ⟨131082, .optional⟩] ++ transactionsCommon⟩, -- NFTokenMint
  ⟨true, 26, [⟨327690, .required⟩, ⟨524290, .optional⟩] ++ transactionsCommon⟩, -- NFTokenBurn
  ⟨true, 27, [⟨327690, .required⟩, ⟨393217, .required⟩, ⟨524291, .optional⟩, ⟨524290, .optional⟩, ⟨131082, .optional⟩] ++ transactionsCommon⟩, -- NFTokenCreateOffer
  ⟨true, 28, [⟨1245188, .required⟩] ++ transactionsCommon⟩, -- NFTokenCancelOffer
  ⟨true, 29, [⟨327708, .optional⟩, ⟨327709, .optional⟩, ⟨393235, .optional⟩] ++ transactionsCommon⟩, -- NFTokenAcceptOffer
  ⟨true, 30, [⟨393217, .required⟩, ⟨524299, .optional⟩] ++ transactionsCommon⟩, -- Clawback
  ⟨true, 31, [⟨524299, .required⟩, ⟨1572867, .required⟩, ⟨1572868, .required⟩, ⟨393217, .optional⟩] ++ transactionsCommon⟩, -- AMMClawback
  ⟨true, 35, [⟨393217, .required⟩, ⟨393227, .required⟩, ⟨65541, .required⟩] ++ transactionsCommon⟩, -- AMMCreate
  ⟨true, 36, [⟨1572867, .required⟩, ⟨1572868, .required⟩, ⟨393217, .optional⟩, ⟨393227, .optional⟩, ⟨393243, .optional⟩, ⟨393241, .optional⟩, ⟨65541, .optional⟩] ++ transactionsCommon⟩, -- AMMDeposit
  ⟨true, 37, [⟨1572867, .required⟩, ⟨1572868, .required⟩, ⟨393217, .optional⟩, ⟨393227, .optional⟩, ⟨393243, .optional⟩, ⟨393242, .optional⟩] ++ transactionsCommon⟩, -- AMMWithdraw
  ⟨true, 38, [⟨1572867, .required⟩, ⟨1572868, .required⟩, ⟨65541, .required⟩] ++ transactionsCommon⟩, -- AMMVote
  ⟨true, 39, [⟨1572867, .required⟩, ⟨1572868, .required⟩, ⟨393228, .optional⟩, ⟨393229, .optional⟩, ⟨983065, .optional⟩] ++ transactionsCommon⟩, -- AMMBid
  ⟨true, 40, [⟨1572867, .required⟩, ⟨1572868, .required⟩] ++ transactionsCommon⟩, -- AMMDelete
  ⟨true, 41, [⟨1638401, .required⟩, ⟨393245, .required⟩, ⟨524306, .required⟩] ++ transactionsCommon⟩, -- XChainCreateClaimID
  ⟨true, 42, [⟨1638401, .required⟩, ⟨196628, .required⟩, ⟨393217, .required⟩, ⟨524307, .optional⟩] ++ transactionsCommon⟩, -- XChainCommit
  ⟨true, 43, [⟨1638401, .required⟩, ⟨196628, .required⟩, ⟨524291, .required⟩, ⟨131086, .optional⟩, ⟨393217, .required⟩] ++ transactionsCommon⟩, -- XChainClaim
  ⟨true, 44, [⟨1638401, .required⟩, ⟨524291, .required⟩, ⟨393217, .required⟩, ⟨393245, .required⟩] ++ transactionsCommon⟩, -- XChainAccountCreateCommit
  ⟨true, 45, [⟨1638401, .required⟩, ⟨524308, .required⟩, ⟨458753, .required⟩, ⟨458758, .required⟩, ⟨524306, .required⟩, ⟨393217, .required⟩, ⟨524309, .required⟩, ⟨1048595, .required⟩, ⟨196628, .required⟩, ⟨524291, .optional⟩] ++ transactionsCommon⟩, -- XChainAddClaimAttestation
  ⟨true, 46, [⟨1638401, .required⟩, ⟨524308, .required⟩, ⟨458753, .required⟩, ⟨458758, .required⟩, ⟨524306, .required⟩, ⟨393217, .required⟩, ⟨524309, .required⟩, ⟨1048595, .required⟩, ⟨196629, .required⟩, ⟨524291, .required⟩, ⟨393245, .required⟩] ++ transactionsCommon⟩, -- XChainAddAccountCreateAttestation
  ⟨true, 47, [⟨1638401, .required⟩, ⟨393245, .optional⟩, ⟨393246, .optional⟩] ++ transactionsCommon⟩, -- XChainModifyBridge
  ⟨true, 48, [⟨1638401, .required⟩, ⟨393245, .required⟩, ⟨393246, .optional⟩] ++ transactionsCommon⟩, -- XChainCreateBridge
  ⟨true, 49, [⟨458778, .optional⟩, ⟨458757, .optional⟩, ⟨458779, .optional⟩] ++ transactionsCommon⟩, -- DIDSet
  ⟨true, 50, [] ++ transactionsCommon⟩, -- DIDDelete
  ⟨true, 51, [⟨131123, .required⟩, ⟨458781, .optional⟩, ⟨458757, .optional⟩, ⟨458780, .optional⟩, ⟨131087, .required⟩, ⟨983064, .required⟩] ++ transactionsCommon⟩, -- OracleSet
  ⟨true, 52, [⟨131123, .required⟩] ++ transactionsCommon⟩, -- OracleDelete
  ⟨true, 53, [⟨65557, .required⟩, ⟨524290, .optional⟩, ⟨327696, .optional⟩] ++ transactionsCommon⟩, -- LedgerStateFix
  ⟨true, 54, [⟨1048581, .optional⟩, ⟨65540, .optional⟩, ⟨196632, .optional⟩, ⟨458782, .optional⟩, ⟨327714, .optional⟩, ⟨131125, .optional⟩] ++ transactionsCommon⟩, -- MPTokenIssuanceCreate
  ⟨true, 55, [⟨1376257, .required⟩] ++ transactionsCommon⟩, -- MPTokenIssuanceDestroy
  ⟨true, 56, [⟨1376257, .required⟩, ⟨524299, .optional⟩, ⟨327714, .optional⟩, ⟨458782, .optional⟩, ⟨65540, .optional⟩, ⟨131125, .optional⟩, ⟨458787, .optional⟩, ⟨458796, .optional⟩] ++ transactionsCommon⟩, -- MPTokenIssuanceSet
  ⟨true, 57, [⟨1376257, .required⟩, ⟨524299, .optional⟩] ++ transactionsCommon⟩, -- MPTokenAuthorize
  ⟨true, 58, [⟨524312, .required⟩, ⟨458783, .required⟩, ⟨131082, .optional⟩, ⟨458757, .optional⟩] ++ transactionsCommon⟩, -- CredentialCreate
  ⟨true, 59, [⟨524292, .required⟩, ⟨458783, .required⟩] ++ transactionsCommon⟩, -- CredentialAccept
  ⟨true, 60, [⟨524312, .optional⟩, ⟨524292, .optional⟩, ⟨458783, .required⟩] ++ transactionsCommon⟩, -- CredentialDelete
  ⟨true, 61, [⟨327690, .required⟩, ⟨524290, .optional⟩, ⟨458757, .optional⟩] ++ transactionsCommon⟩, -- NFTokenModify
  ⟨true, 62, [⟨327714, .optional⟩, ⟨983068, .required⟩] ++ transactionsCommon⟩, -- PermissionedDomainSet
  ⟨true, 63, [⟨327714, .required⟩] ++ transactionsCommon⟩, -- PermissionedDomainDelete
  ⟨true, 64, [⟨524293, .required⟩, ⟨983069, .required⟩] ++ transactionsCommon⟩, -- DelegateSet
  ⟨true, 65, [⟨1572867, .required⟩, ⟨589827, .optional⟩, ⟨458782, .optional⟩, ⟨327714, .optional⟩, ⟨1048596, .optional⟩, ⟨458779, .optional⟩, ⟨1048580, .optional⟩, ⟨1048598, .optional⟩, ⟨131147, .optional⟩, ⟨131148, .optional⟩] ++ transactionsCommon⟩, -- VaultCreate
  ⟨true, 66, [⟨327715, .required⟩, ⟨589827, .optional⟩, ⟨327714, .optional⟩, ⟨458779, .optional⟩] ++ transactionsCommon⟩, -- VaultSet
  ⟨true, 67, [⟨327715, .required⟩, ⟨458765, .optional⟩] ++ transactionsCommon⟩, -- VaultDelete
  ⟨true, 68, [⟨327715, .required⟩, ⟨393217, .required⟩] ++ transactionsCommon⟩, -- VaultDeposit
  ⟨true, 69, [⟨327715, .required⟩, ⟨393217, .required⟩, ⟨524291, .optional⟩, ⟨131086, .optional⟩, ⟨1245189, .optional⟩] ++ transactionsCommon⟩, -- VaultWithdraw
  ⟨true, 70, [⟨327715, .required⟩, ⟨524299, .required⟩, ⟨393217, .optional⟩] ++ transactionsCommon⟩, -- VaultClawback
  ⟨true, 71, [⟨983070, .required⟩, ⟨983071, .optional⟩] ++ transactionsCommon⟩, -- Batch
  ⟨true, 74, [⟨327715, .required⟩, ⟨327717, .optional⟩, ⟨458779, .optional⟩, ⟨65558, .optional⟩, ⟨589831, .optional⟩, ⟨131134, .optional⟩, ⟨131135, .optional⟩, ⟨327714, .optional⟩] ++ transactionsCommon⟩, -- LoanBrokerSet
  ⟨true, 75, [⟨327717, .required⟩] ++ transactionsCommon⟩, -- LoanBrokerDelete
  ⟨true, 76, [⟨327717, .required⟩, ⟨393217, .required⟩] ++ transactionsCommon⟩, -- LoanBrokerCoverDeposit
  ⟨true, 77, [⟨327717, .required⟩, ⟨393217, .required⟩, ⟨524291, .optional⟩, ⟨131086, .optional⟩, ⟨1245189, .optional⟩] ++ transactionsCommon⟩, -- LoanBrokerCoverWithdraw
  ⟨true, 78, [⟨327717, .optional⟩, ⟨393217, .optional⟩] ++ transactionsCommon⟩, -- LoanBrokerCoverClawback
  ⟨true, 80, [⟨327717, .required⟩, ⟨458779, .optional⟩, ⟨524314, .optional⟩, ⟨917541, .optional⟩, ⟨589833, .optional⟩, ⟨589834, .optional⟩, ⟨589835, .optional⟩, ⟨589836, .optional⟩, ⟨131136, .optional⟩, ⟨131137, .optional⟩, ⟨131138, .optional⟩, ⟨131139, .optional⟩, ⟨131140, .optional⟩, ⟨589838, .required⟩, ⟨131132, .optional⟩, ⟨131127, .optional⟩, ⟨131128, .optional⟩] ++ transactionsCommon⟩, -- LoanSet
  ⟨true, 81, [⟨327718, .required⟩] ++ transactionsCommon⟩, -- LoanDelete
  ⟨true, 82, [⟨327718, .required⟩] ++ transactionsCommon⟩, -- LoanManage
  ⟨true, 84, [⟨327718, .required⟩, ⟨393217, .required⟩] ++ transactionsCommon⟩, -- LoanPay
  ⟨true, 85, [⟨1376257, .required⟩, ⟨196634, .required⟩, ⟨458788, .optional⟩, ⟨458790, .required⟩, ⟨458791, .required⟩, ⟨458795, .optional⟩, ⟨327720, .required⟩, ⟨458789, .optional⟩] ++ transactionsCommon⟩, -- ConfidentialMPTConvert
  ⟨true, 86, [⟨1376257, .required⟩] ++ transactionsCommon⟩, -- ConfidentialMPTMergeInbox
  ⟨true, 87, [⟨1376257, .required⟩, ⟨196634, .required⟩, ⟨458790, .required⟩, ⟨458791, .required⟩, ⟨458795, .optional⟩, ⟨327720, .required⟩, ⟨458789, .required⟩, ⟨458798, .required⟩] ++ transactionsCommon⟩, -- ConfidentialMPTConvertBack
  ⟨true, 88, [⟨1376257, .required⟩, ⟨524291, .required⟩, ⟨131086, .optional⟩, ⟨458792, .required⟩, ⟨458793, .required⟩, ⟨458791, .required⟩, ⟨458795, .optional⟩, ⟨458789, .required⟩, ⟨458797, .required⟩, ⟨458798, .required⟩, ⟨1245189, .optional⟩] ++ transactionsCommon⟩, -- ConfidentialMPTSend
  ⟨true, 89, [⟨1376257, .required⟩, ⟨524299, .required⟩, ⟨196634, .required⟩, ⟨458789, .required⟩] ++ transactionsCommon⟩, -- ConfidentialMPTClawback
  ⟨true, 90, [⟨327721, .optional⟩, ⟨524319, .optional⟩] ++ transactionsCommon⟩, -- SponsorshipTransfer
  ⟨true, 91, [⟨524318, .optional⟩, ⟨524319, .optional⟩, ⟨393250, .optional⟩, ⟨393249, .optional⟩, ⟨655362, .optional⟩] ++ transactionsCommon⟩, -- SponsorshipSet
  ⟨true, 92, [⟨1376257, .required⟩, ⟨524299, .optional⟩, ⟨458791, .optional⟩, ⟨458795, .optional⟩, ⟨458789, .required⟩] ++ transactionsCommon⟩, -- ConfidentialMPTMirrorUpdate
  ⟨true, 93, [⟨1376257, .required⟩, ⟨458788, .optional⟩, ⟨458785, .optional⟩, ⟨458784, .optional⟩, ⟨458789, .optional⟩] ++ transactionsCommon⟩, -- ConfidentialMPTHolderKeyUpdate
  ⟨true, 94, [⟨327722, .required⟩] ++ transactionsCommon⟩, -- TransactionProposalCancel
  ⟨true, 95, [⟨917543, .required⟩, ⟨131082, .required⟩] ++ transactionsCommon⟩, -- TransactionProposalCreate
  ⟨true, 100, [⟨131078, .required⟩, ⟨327699, .required⟩] ++ transactionsCommon⟩, -- EnableAmendment
  ⟨true, 101, [⟨131078, .optional⟩, ⟨196613, .optional⟩, ⟨131102, .optional⟩, ⟨131103, .optional⟩, ⟨131104, .optional⟩, ⟨393238, .optional⟩, ⟨393239, .optional⟩, ⟨393240, .optional⟩, ⟨131153, .optional⟩, ⟨131154, .optional⟩, ⟨131155, .optional⟩] ++ transactionsCommon⟩, -- SetFee
  ⟨true, 102, [⟨1048593, .required⟩, ⟨131078, .required⟩, ⟨458771, .required⟩] ++ transactionsCommon⟩ -- UNLModify
]

def ledger_entriesCommon : List Spec := [⟨327686, .optional⟩, ⟨65537, .required⟩, ⟨131074, .required⟩, ⟨524315, .optional⟩]
def ledger_entries : List Format := [
  ⟨false, 55, [⟨524290, .required⟩, ⟨327690, .required⟩, ⟨393217, .required⟩, ⟨196612, .required⟩, ⟨196620, .required⟩, ⟨524291, .optional⟩, ⟨131082, .optional⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- NFTokenOffer
  ⟨false, 67, [⟨524289, .required⟩, ⟨524291, .required⟩, ⟨393225, .required⟩, ⟨131076, .required⟩, ⟨196612, .required⟩, ⟨196617, .required⟩, ⟨131082, .optional⟩, ⟨327697, .optional⟩, ⟨131075, .optional⟩, ⟨131086, .optional⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- Check
  ⟨false, 73, [⟨524289, .required⟩, ⟨458778, .optional⟩, ⟨458757, .optional⟩, ⟨458779, .optional⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- DID
  ⟨false, 78, [⟨983057, .optional⟩, ⟨458772, .optional⟩, ⟨458773, .optional⟩, ⟨327685, .optional⟩, ⟨131077, .optional⟩] ++ ledger_entriesCommon⟩, -- NegativeUNL
  ⟨false, 80, [⟨327706, .optional⟩, ⟨327707, .optional⟩, ⟨983050, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- NFTokenPage
  ⟨false, 83, [⟨524290, .optional⟩, ⟨196612, .required⟩, ⟨131107, .required⟩, ⟨983044, .required⟩, ⟨131110, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- SignerList
  ⟨false, 84, [⟨524289, .required⟩, ⟨196612, .required⟩, ⟨131113, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- Ticket
  ⟨false, 97, [⟨524289, .required⟩, ⟨131076, .required⟩, ⟨393218, .required⟩, ⟨131085, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨327689, .optional⟩, ⟨524296, .optional⟩, ⟨262145, .optional⟩, ⟨327687, .optional⟩, ⟨131084, .optional⟩, ⟨458754, .optional⟩, ⟨131083, .optional⟩, ⟨458759, .optional⟩, ⟨1048592, .optional⟩, ⟨131112, .optional⟩, ⟨524297, .optional⟩, ⟨131115, .defaulted⟩, ⟨131116, .defaulted⟩, ⟨131122, .optional⟩, ⟨131142, .defaulted⟩, ⟨131143, .defaulted⟩, ⟨131144, .defaulted⟩, ⟨327694, .optional⟩, ⟨327715, .optional⟩, ⟨327717, .optional⟩] ++ ledger_entriesCommon⟩, -- AccountRoot
  ⟨false, 100, [⟨524290, .optional⟩, ⟨1114113, .optional⟩, ⟨1114114, .optional⟩, ⟨1376259, .optional⟩, ⟨1114115, .optional⟩, ⟨1114116, .optional⟩, ⟨1376260, .optional⟩, ⟨196614, .optional⟩, ⟨1245185, .required⟩, ⟨327688, .required⟩, ⟨196609, .optional⟩, ⟨196610, .optional⟩, ⟨327690, .optional⟩, ⟨327685, .optional⟩, ⟨131077, .optional⟩, ⟨327714, .optional⟩] ++ ledger_entriesCommon⟩, -- DirectoryNode
  ⟨false, 102, [⟨1245187, .optional⟩, ⟨983056, .optional⟩, ⟨327685, .optional⟩, ⟨131077, .optional⟩] ++ ledger_entriesCommon⟩, -- Amendments
  ⟨false, 104, [⟨131098, .optional⟩, ⟨131099, .optional⟩, ⟨1245186, .required⟩] ++ ledger_entriesCommon⟩, -- LedgerHashes
  ⟨false, 105, [⟨524289, .required⟩, ⟨393245, .required⟩, ⟨393246, .optional⟩, ⟨1638401, .required⟩, ⟨196628, .required⟩, ⟨196629, .required⟩, ⟨196630, .required⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- Bridge
  ⟨false, 111, [⟨524289, .required⟩, ⟨131076, .required⟩, ⟨393220, .required⟩, ⟨393221, .required⟩, ⟨327696, .required⟩, ⟨196611, .required⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨131082, .optional⟩, ⟨327714, .optional⟩, ⟨983053, .optional⟩] ++ ledger_entriesCommon⟩, -- Offer
  ⟨false, 112, [⟨524289, .required⟩, ⟨524293, .optional⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨983066, .optional⟩] ++ ledger_entriesCommon⟩, -- DepositPreauth
  ⟨false, 113, [⟨524289, .required⟩, ⟨1638401, .required⟩, ⟨196628, .required⟩, ⟨524306, .required⟩, ⟨983061, .required⟩, ⟨393245, .required⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- XChainOwnedClaimID
  ⟨false, 114, [⟨393218, .required⟩, ⟨393222, .required⟩, ⟨393223, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨196615, .optional⟩, ⟨131090, .optional⟩, ⟨131091, .optional⟩, ⟨196616, .optional⟩, ⟨131088, .optional⟩, ⟨131089, .optional⟩, ⟨524316, .optional⟩, ⟨524317, .optional⟩] ++ ledger_entriesCommon⟩, -- RippleState
  ⟨false, 115, [⟨196613, .optional⟩, ⟨131102, .optional⟩, ⟨131103, .optional⟩, ⟨131104, .optional⟩, ⟨393238, .optional⟩, ⟨393239, .optional⟩, ⟨393240, .optional⟩, ⟨131153, .optional⟩, ⟨131154, .optional⟩, ⟨131155, .optional⟩, ⟨327685, .optional⟩, ⟨131077, .optional⟩] ++ ledger_entriesCommon⟩, -- FeeSettings
  ⟨false, 116, [⟨524289, .required⟩, ⟨1638401, .required⟩, ⟨196629, .required⟩, ⟨983062, .required⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- XChainOwnedCreateAccountClaimID
  ⟨false, 117, [⟨524289, .required⟩, ⟨131076, .optional⟩, ⟨524291, .required⟩, ⟨393217, .required⟩, ⟨458769, .optional⟩, ⟨131108, .optional⟩, ⟨131109, .optional⟩, ⟨458799, .optional⟩, ⟨458779, .optional⟩, ⟨131075, .optional⟩, ⟨131086, .optional⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨196617, .optional⟩, ⟨131083, .optional⟩, ⟨196635, .optional⟩] ++ ledger_entriesCommon⟩, -- Escrow
  ⟨false, 120, [⟨524289, .required⟩, ⟨524291, .required⟩, ⟨131076, .optional⟩, ⟨393217, .required⟩, ⟨393218, .required⟩, ⟨458753, .required⟩, ⟨131111, .required⟩, ⟨131082, .optional⟩, ⟨131108, .optional⟩, ⟨131075, .optional⟩, ⟨131086, .optional⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨196617, .optional⟩] ++ ledger_entriesCommon⟩, -- PayChannel
  ⟨false, 121, [⟨524289, .required⟩, ⟨65541, .defaulted⟩, ⟨983052, .optional⟩, ⟨917530, .optional⟩, ⟨393247, .required⟩, ⟨1572867, .required⟩, ⟨1572868, .required⟩, ⟨196612, .required⟩, ⟨327685, .optional⟩, ⟨131077, .optional⟩] ++ ledger_entriesCommon⟩, -- AMM
  ⟨false, 126, [⟨524292, .required⟩, ⟨131076, .required⟩, ⟨65540, .defaulted⟩, ⟨196612, .required⟩, ⟨1048581, .defaulted⟩, ⟨196632, .optional⟩, ⟨196633, .required⟩, ⟨196637, .optional⟩, ⟨458782, .optional⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨327714, .optional⟩, ⟨131125, .defaulted⟩, ⟨327719, .optional⟩, ⟨458787, .optional⟩, ⟨458796, .optional⟩, ⟨131149, .optional⟩, ⟨131150, .optional⟩, ⟨458801, .optional⟩, ⟨196640, .defaulted⟩] ++ ledger_entriesCommon⟩, -- MPTokenIssuance
  ⟨false, 127, [⟨524289, .required⟩, ⟨1376257, .required⟩, ⟨196634, .defaulted⟩, ⟨196637, .optional⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩, ⟨458784, .optional⟩, ⟨458785, .optional⟩, ⟨131141, .defaulted⟩, ⟨458786, .optional⟩, ⟨458794, .optional⟩, ⟨131151, .optional⟩, ⟨131152, .optional⟩, ⟨458802, .optional⟩, ⟨458788, .optional⟩, ⟨458800, .optional⟩] ++ ledger_entriesCommon⟩, -- MPToken
  ⟨false, 128, [⟨524290, .required⟩, ⟨131123, .optional⟩, ⟨458781, .required⟩, ⟨983064, .required⟩, ⟨458780, .required⟩, ⟨131087, .required⟩, ⟨458757, .optional⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- Oracle
  ⟨false, 129, [⟨524312, .required⟩, ⟨524292, .required⟩, ⟨458783, .required⟩, ⟨131082, .optional⟩, ⟨458757, .optional⟩, ⟨196635, .required⟩, ⟨196636, .optional⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- Credential
  ⟨false, 130, [⟨524290, .required⟩, ⟨131076, .required⟩, ⟨983068, .required⟩, ⟨196612, .required⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- PermissionedDomain
  ⟨false, 131, [⟨524289, .required⟩, ⟨524293, .required⟩, ⟨983069, .required⟩, ⟨196612, .required⟩, ⟨196617, .optional⟩, ⟨327685, .required⟩, ⟨131077, .required⟩] ++ ledger_entriesCommon⟩, -- Delegate
  ⟨false, 132, [⟨327685, .required⟩, ⟨131077, .required⟩, ⟨131076, .required⟩, ⟨196612, .required⟩, ⟨524290, .required⟩, ⟨524289, .required⟩, ⟨458779, .optional⟩, ⟨1572867, .required⟩, ⟨589828, .defaulted⟩, ⟨589826, .defaulted⟩, ⟨589827, .defaulted⟩, ⟨589829, .defaulted⟩, ⟨589842, .defaulted⟩, ⟨589843, .defaulted⟩, ⟨1376258, .required⟩, ⟨1048596, .required⟩, ⟨1048580, .defaulted⟩, ⟨1048582, .defaulted⟩, ⟨1048598, .defaulted⟩, ⟨131147, .optional⟩, ⟨131148, .optional⟩] ++ ledger_entriesCommon⟩, -- Vault
  ⟨false, 136, [⟨327685, .required⟩, ⟨131077, .required⟩, ⟨131076, .required⟩, ⟨196612, .required⟩, ⟨196638, .required⟩, ⟨327715, .required⟩, ⟨524289, .required⟩, ⟨524290, .required⟩, ⟨131133, .required⟩, ⟨458779, .defaulted⟩, ⟨65558, .defaulted⟩, ⟨131085, .defaulted⟩, ⟨589830, .defaulted⟩, ⟨589831, .defaulted⟩, ⟨589832, .defaulted⟩, ⟨131134, .defaulted⟩, ⟨131135, .defaulted⟩, ⟨327714, .optional⟩] ++ ledger_entriesCommon⟩, -- LoanBroker
  ⟨false, 137, [⟨327685, .required⟩, ⟨131077, .required⟩, ⟨196612, .required⟩, ⟨196639, .required⟩, ⟨327717, .required⟩, ⟨131133, .required⟩, ⟨524313, .required⟩, ⟨589833, .defaulted⟩, ⟨589834, .defaulted⟩, ⟨589835, .defaulted⟩, ⟨589836, .defaulted⟩, ⟨131136, .defaulted⟩, ⟨131137, .defaulted⟩, ⟨131138, .defaulted⟩, ⟨131139, .defaulted⟩, ⟨131140, .defaulted⟩, ⟨131126, .required⟩, ⟨131127, .required⟩, ⟨131128, .defaulted⟩, ⟨131129, .defaulted⟩, ⟨131130, .defaulted⟩, ⟨131131, .defaulted⟩, ⟨589840, .required⟩, ⟨589837, .defaulted⟩, ⟨589839, .defaulted⟩, ⟨589841, .defaulted⟩, ⟨655361, .defaulted⟩] ++ ledger_entriesCommon⟩, -- Loan
  ⟨false, 144, [⟨327685, .required⟩, ⟨131077, .required⟩, ⟨524290, .required⟩, ⟨524319, .required⟩, ⟨393248, .optional⟩, ⟨393249, .optional⟩, ⟨131145, .defaulted⟩, ⟨196612, .required⟩, ⟨196641, .required⟩] ++ ledger_entriesCommon⟩, -- Sponsorship
  ⟨false, 145, [⟨327685, .required⟩, ⟨131077, .required⟩, ⟨524290, .required⟩, ⟨917543, .required⟩, ⟨131082, .required⟩, ⟨196612, .required⟩] ++ ledger_entriesCommon⟩ -- TransactionProposal
]

def allFormats : List Format := transactions ++ ledger_entries

theorem counts :
    transactions.length = 86 ∧ ledger_entries.length = 32 ∧
    countStyle .required transactions = 591 ∧ countStyle .optional transactions = 1482 ∧
    countStyle .defaulted transactions = 1 ∧ countStyle .required ledger_entries = 246 ∧
    countStyle .optional ledger_entries = 195 ∧ countStyle .defaulted ledger_entries = 47 := by
  decide

theorem indices :
    (transactions.map Format.kind) = Catalog.transactions ∧
    (ledger_entries.map Format.kind) = Catalog.entries := by decide

theorem proper_all : allFormats.all proper = true := by decide

theorem checked {f : Format} (mem : f ∈ allFormats) :
    (f.fields.map Spec.code).Nodup ∧
    (∀ s ∈ f.fields, Catalog.encodable s.code = true ∧ discardable s.code = false) ∧
    (∃ s ∈ f.fields, s.code = tag f ∧ s.style = .required) := by
  have ok := List.all_eq_true.mp proper_all f mem
  simp only [proper,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    List.any_eq_true,decide_eq_true_eq] at ok
  exact ⟨distinct_keys ok.1.1,ok.1.2,ok.2⟩

end XRPL.Registry
