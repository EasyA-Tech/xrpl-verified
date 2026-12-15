import FormatCheck

/- Generated from the release field comparisons by machine/immutable_table.py. -/
namespace XRPL.FixedTable

def sfLedgerEntryType : Nat := 65537
def sfLedgerIndex : Nat := 327686
def sfSequence : Nat := 131076
def sfOwnerNode : Nat := 196612
def sfVaultNode : Nat := 196638
def sfVaultID : Nat := 327715
def sfAccount : Nat := 524289
def sfOwner : Nat := 524290
def sfManagementFeeRate : Nat := 65558
def sfCoverRateMinimum : Nat := 131134
def sfCoverRateLiquidation : Nat := 131135
def sfFlags : Nat := 131074
def sfLoanBrokerNode : Nat := 196639
def sfLoanBrokerID : Nat := 327717
def sfBorrower : Nat := 524313
def sfLoanOriginationFee : Nat := 589833
def sfLoanServiceFee : Nat := 589834
def sfLatePaymentFee : Nat := 589835
def sfClosePaymentFee : Nat := 589836
def sfOverpaymentFee : Nat := 131136
def sfInterestRate : Nat := 131137
def sfLateInterestRate : Nat := 131138
def sfCloseInterestRate : Nat := 131139
def sfOverpaymentInterestRate : Nat := 131140
def sfStartDate : Nat := 131126
def sfPaymentInterval : Nat := 131127
def sfGracePeriod : Nat := 131128
def sfLoanScale : Nat := 655361
def sfVaultKind : Nat := 1048598
def sfSubscriptionDate : Nat := 131147
def sfRedemptionDate : Nat := 131148
def sfWithdrawalPolicy : Nat := 1048596
def sfScale : Nat := 1048580
def sfLEVersion : Nat := 1048582
def sfAsset : Nat := 1572867
def sfShareMPTID : Nat := 1376258

def codes : List Nat := [sfLedgerEntryType, sfLedgerIndex, sfSequence, sfOwnerNode, sfVaultNode, sfVaultID, sfAccount, sfOwner, sfManagementFeeRate, sfCoverRateMinimum, sfCoverRateLiquidation, sfFlags, sfLoanBrokerNode, sfLoanBrokerID, sfBorrower, sfLoanOriginationFee, sfLoanServiceFee, sfLatePaymentFee, sfClosePaymentFee, sfOverpaymentFee, sfInterestRate, sfLateInterestRate, sfCloseInterestRate, sfOverpaymentInterestRate, sfStartDate, sfPaymentInterval, sfGracePeriod, sfLoanScale, sfVaultKind, sfSubscriptionDate, sfRedemptionDate, sfWithdrawalPolicy, sfScale, sfLEVersion, sfAsset, sfShareMPTID]

def common : List Nat := [sfLedgerEntryType, sfLedgerIndex]
def commonMask : BitVec 64 := 3

def broker : List Nat := [sfSequence, sfOwnerNode, sfVaultNode, sfVaultID, sfAccount, sfOwner, sfManagementFeeRate, sfCoverRateMinimum, sfCoverRateLiquidation]
def brokerMask : BitVec 64 := 2044

def later : List Nat := [sfFlags]
def laterMask : BitVec 64 := 2048

def loan : List Nat := [sfSequence, sfOwnerNode, sfLoanBrokerNode, sfLoanBrokerID, sfBorrower, sfLoanOriginationFee, sfLoanServiceFee, sfLatePaymentFee, sfClosePaymentFee, sfOverpaymentFee, sfInterestRate, sfLateInterestRate, sfCloseInterestRate, sfOverpaymentInterestRate, sfStartDate, sfPaymentInterval, sfGracePeriod, sfLoanScale]
def loanMask : BitVec 64 := 268431372

def vault : List Nat := [sfVaultKind, sfSubscriptionDate, sfRedemptionDate, sfSequence, sfOwnerNode, sfOwner, sfWithdrawalPolicy, sfScale, sfLEVersion, sfAsset, sfAccount, sfShareMPTID]
def vaultMask : BitVec 64 := 68451041484

theorem unique : codes.Nodup := by decide
theorem size : codes.length = 36 := by decide
theorem declared : codes.all Catalog.codes.contains = true := by decide

end XRPL.FixedTable
