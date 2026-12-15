import DelegateExample
import DelegateKey

/-! Typed examples including both optional fields and both length boundaries. -/
namespace XRPL.DelegateVectors
open DelegateRecord (Record Valid encode decode)
open DelegateExample (initial revised index facts rules create update)

def first : Record := ⟨0,90210,0x123,initial⟩
def second : Record := ⟨0,90211,0x124,revised⟩

def legacy : Record :=
  ⟨0,90212,0x125,⟨21,42,[1],0xffffffffffffffff,none,none⟩⟩

def grants := [65537,65538,65539,65540,65541,65542,65543,65544,65545,65546]
def owner := 0x0102030405060708090a0b0c0d0e0f1011121314
def delegate := 0x4242424242424242424242424242424242424242
def payer := 0x3535353535353535353535353535353535353535
def sponsored : Record :=
  ⟨0,90213,0x126,⟨owner,delegate,grants,7,some 0xffffffffffffffff,some payer⟩⟩

def records := [first,second,legacy,sponsored]
def keys := [index,(21,42),(owner,delegate)]
def preimages := keys.map DelegateKey.input
def vectors := records.map encode ++ preimages

theorem valid : ∀ r ∈ records, Valid r := by decide

theorem roundtrip {r : Record} (h : r ∈ records) : decode (encode r) = some r :=
  DelegateRecord.decode_encode (valid r h)

theorem identifiers : ∀ k ∈ keys, DelegateKey.Fits k ∧
    DelegateKey.readInput (DelegateKey.input k) = some k := by
  have h : ∀ k ∈ keys, DelegateKey.Fits k := by decide
  exact fun k hk => ⟨h k hk,DelegateKey.input_ok (h k hk)⟩

theorem sizes : records.map (fun r => (encode r).length) = [135,127,110,214] := by
  simp only [records,List.map_cons,List.map_nil,DelegateRecord.size]
  decide

theorem same_key :
    DelegateRecord.pair first.row = index ∧ DelegateRecord.pair second.row = index ∧
    encode first ≠ encode second := by
  refine ⟨rfl,rfl,?_⟩
  intro eq
  have impossible : first = second :=
    DelegateRecord.injective (valid _ (by simp [records])) (valid _ (by simp [records])) eq
  exact (by decide : first ≠ second) impossible

theorem apply_rows :
    DelegateSet.execute rules create none facts = ⟨0,some first.row,1⟩ ∧
    DelegateSet.execute rules update (some first.row) facts = ⟨0,some second.row,0⟩ :=
  ⟨DelegateExample.created,DelegateExample.updated⟩

theorem ten_permissions :
    DelegateSet.execute rules ⟨owner,delegate,grants⟩ none
      {facts with ownerPage := some 7, destinationPage := some 0xffffffffffffffff, sponsor := some payer} = ⟨0,some sponsored.row,1⟩ := by decide


end XRPL.DelegateVectors
