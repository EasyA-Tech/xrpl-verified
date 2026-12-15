import Registry
-- Generated from InnerObjectFormats.cpp and sfields.macro.
namespace XRPL.InnerTable
open Template
def objects : List Nat := [917506, 917507, 917508, 917509, 917510, 917511, 917512, 917513, 917514, 917515, 917516, 917517, 917519, 917520, 917522, 917523, 917529, 917530, 917531, 917532, 917533, 917534, 917535, 917536, 917537, 917538, 917539, 917540, 917541, 917542, 917543]
def arrays : List Nat := [983043, 983044, 983045, 983046, 983047, 983048, 983049, 983050, 983052, 983053, 983056, 983057, 983061, 983062, 983064, 983065, 983066, 983067, 983068, 983069, 983070, 983071]
def elements : List (Nat × Nat) := [(983043, 917520), (983044, 917515), (983045, 917513), (983049, 917514), (983050, 917516), (983052, 917529), (983053, 917540), (983056, 917522), (983057, 917523), (983061, 917532), (983062, 917533), (983064, 917536), (983065, 917531), (983066, 917537), (983067, 917537), (983068, 917537), (983069, 917519), (983070, 917538), (983071, 917539)]
def definitions : List (Nat × List Spec) := [
  (917515, [⟨524289, .required⟩, ⟨65539, .required⟩, ⟨327687, .optional⟩]), -- sfSignerEntry
  (917516, [⟨327690, .required⟩, ⟨458757, .optional⟩]), -- sfNFToken
  (917519, [⟨131124, .required⟩]), -- sfPermission
  (917520, [⟨524289, .required⟩, ⟨458755, .required⟩, ⟨458756, .required⟩]), -- sfSigner
  (917522, [⟨327699, .required⟩, ⟨131079, .required⟩]), -- sfMajority
  (917523, [⟨458753, .required⟩, ⟨131098, .required⟩]), -- sfDisabledValidator
  (917529, [⟨524289, .required⟩, ⟨65541, .defaulted⟩, ⟨131120, .required⟩]), -- sfVoteEntry
  (917530, [⟨524289, .required⟩, ⟨131082, .required⟩, ⟨65542, .defaulted⟩, ⟨393244, .required⟩, ⟨983065, .optional⟩]), -- sfAuctionSlot
  (917531, [⟨524289, .required⟩]), -- sfAuthAccount
  (917532, [⟨524308, .required⟩, ⟨458753, .required⟩, ⟨393217, .required⟩, ⟨524309, .required⟩, ⟨1048595, .required⟩, ⟨524291, .optional⟩]), -- sfXChainClaimProofSig
  (917533, [⟨524308, .required⟩, ⟨458753, .required⟩, ⟨393217, .required⟩, ⟨393245, .required⟩, ⟨524309, .required⟩, ⟨1048595, .required⟩, ⟨524291, .required⟩]), -- sfXChainCreateAccountProofSig
  (917534, [⟨524308, .required⟩, ⟨458753, .required⟩, ⟨458758, .required⟩, ⟨393217, .required⟩, ⟨524289, .required⟩, ⟨524309, .required⟩, ⟨1048595, .required⟩, ⟨196628, .required⟩, ⟨524291, .optional⟩]), -- sfXChainClaimAttestationCollectionElement
  (917535, [⟨524308, .required⟩, ⟨458753, .required⟩, ⟨458758, .required⟩, ⟨393217, .required⟩, ⟨524289, .required⟩, ⟨524309, .required⟩, ⟨1048595, .required⟩, ⟨196629, .required⟩, ⟨524291, .required⟩, ⟨393245, .required⟩]), -- sfXChainCreateAccountAttestationCollectionElement
  (917536, [⟨1703937, .required⟩, ⟨1703938, .required⟩, ⟨196631, .optional⟩, ⟨1048580, .defaulted⟩]), -- sfPriceData
  (917537, [⟨524292, .required⟩, ⟨458783, .required⟩]), -- sfCredential
  (917539, [⟨524289, .required⟩, ⟨458755, .optional⟩, ⟨458756, .optional⟩, ⟨983043, .optional⟩]), -- sfBatchSigner
  (917540, [⟨327696, .required⟩, ⟨196611, .required⟩]), -- sfBook
  (917541, [⟨458755, .optional⟩, ⟨458756, .optional⟩, ⟨983043, .optional⟩]), -- sfCounterpartySignature
  (917542, [⟨458755, .optional⟩, ⟨458756, .optional⟩, ⟨983043, .optional⟩]) -- sfSponsorSignature
]

theorem sizes : definitions.length = 19 ∧
    (definitions.map (fun row => row.2.length)).sum = 72 ∧
    arrays.length = 22 ∧ elements.length = 19 := by decide

theorem unique : (definitions.map Prod.fst).Nodup ∧ (elements.map Prod.fst).Nodup :=
  ⟨Registry.distinct_keys (by decide),Registry.distinct_keys (by decide)⟩

theorem nested_fields (row : Nat × List Spec) (mem : row ∈ definitions) :
    row.1 ∈ objects ∧ (row.2.map Spec.code).Nodup ∧
    ∀ s ∈ row.2, Catalog.encodable s.code = true ∧ discardable s.code = false := by
  have ok : definitions.all (fun r => objects.contains r.1 &&
      Registry.distinct (r.2.map Spec.code) &&
      r.2.all (fun s => Catalog.encodable s.code && !(discardable s.code))) = true := by decide
  have found := List.all_eq_true.mp ok row mem
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,Bool.not_eq_true'] at found
  exact ⟨found.1.1,Registry.distinct_keys found.1.2,found.2⟩

theorem typed_arrays : ∀ item ∈ elements, item.1 ∈ arrays ∧ item.2 ∈ objects := by
  have ok : elements.all (fun pair => arrays.contains pair.1 && objects.contains pair.2) = true := by decide
  intro r mem
  simpa using List.all_eq_true.mp ok r mem

end XRPL.InnerTable
