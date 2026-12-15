import DirectoryProof
import DirectoryVectors
import OfferTrace

/-! The four address comparisons made by the byte fixture suffice for
    every separation premise of the hybrid order and its page writes. -/
namespace XRPL.DirectoryMember
open DirectoryOverlay
open DirectoryChain (Dir)
open OfferDemo
open NativeWire (putBE)

def dirs : List Dir := [.book primary,.book secondary,.owner 42]
def slots : List Slot := dirs.map (fun d => (d,0))
def info (s : Slot) : DirectoryBuild.Metadata :=
  match s.1 with
  | .owner _ => {}
  | .book r => {book := some (DirectoryVectors.market (if r = primary then some CredScenario.doc else none))}

def DistinctWords := DirectoryVectors.distinct = true

set_option maxRecDepth 8192

theorem first : DirectoryVectors.primary.dir = Dir.book primary := by
  simp only [DirectoryVectors.primary,DirectoryVectors.quote,OfferVectors.direct_eq]
  rfl

theorem second : DirectoryVectors.secondary.dir = Dir.book secondary := by
  simp only [DirectoryVectors.secondary,DirectoryVectors.quote,OfferVectors.direct_eq]
  rfl

theorem key_word (i : Nat) :
    OfferVectors.keyBytes (CredStore.domainKey i) = putBE 32 i := by
  rw [OfferVectors.keyBytes,OfferVectors.blob,CredStore.domainKey,CredDomainKeys.array_view,
    RootCodec.word_bytes,TxMap.bytes_exact (NativeWire.putBE_bytes _ _)]

theorem words :
    DirectoryVectors.addresses = (slots.map address ++ [OfferIndex.digest slot]).map OfferVectors.keyBytes := by
  have index : OfferVectors.keyBytes (OfferIndex.digest slot) = putBE 32 (OfferIndex.number slot) := by
    rw [← key_word,OfferIndex.number,CredStore.from_digest]
  simp only [DirectoryVectors.addresses,first,second,slots,dirs,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,address,key_word,index]
  rfl

theorem pullback {α β : Type} {f : α → β} {l : List α} (ok : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨x,y⟩ := List.nodup_cons.mp ok
    exact List.nodup_cons.mpr ⟨fun h => x (List.mem_map_of_mem h),ih y⟩

theorem injective {ss : List Slot} (k : SHAMap.Key) (ok : (ss.map address ++ [k]).Nodup) :
    Distinct ss ∧ ∀ i ∈ ss, address i ≠ k := by
  induction ss with
  | nil => simp [Distinct]
  | cons a l ih =>
    obtain ⟨x,y⟩ := List.nodup_cons.mp ok
    obtain ⟨rest,diff⟩ := ih y
    have neq (i : Slot) (mem : i ∈ l) : address a ≠ address i := by
      intro e
      exact x (List.mem_append_left _ (List.mem_map.mpr ⟨i,mem,e.symm⟩))
    constructor
    · intro i hi j hj h
      rcases List.mem_cons.mp hi with rfl|u <;> rcases List.mem_cons.mp hj with rfl|v
      · rfl
      · exact (neq j v h).elim
      · exact (neq i u h.symm).elim
      · exact rest i u j v h
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|u
      · exact fun e => x (List.mem_append_right _ (List.mem_singleton.mpr e))
      exact diff i u

theorem apart (test : DistinctWords) :
    Separate ∧ Distinct slots ∧ DirectoryProof.Apart scope slots := by
  have ok : DirectoryVectors.addresses.Nodup := of_decide_eq_true test
  rw [words] at ok
  have valid := pullback ok
  obtain ⟨sep,other⟩ := injective _ valid
  refine ⟨?_,sep,?_⟩
  · intro eq
    have h := (List.nodup_cons.mp valid).1
    exact h (List.mem_cons.mpr (.inl (congrArg (fun v => address (.book v,0)) eq)))
  intro s mem k h
  change k = slot at h
  rw [h]
  exact other _ mem

end XRPL.DirectoryMember
