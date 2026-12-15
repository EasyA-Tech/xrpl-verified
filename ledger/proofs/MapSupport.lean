import MapKeys

/-! Enumerating the projected offer history never produces a key outside
    the offer list and assigned page slots. -/
namespace XRPL.MapSupport
open SHAMap (Key Tree lookup)
open Mutation (canonical)
open CredDomainKeys (unsigned)
open OfferStore (patch save)
open OfferState (State)
open DirectoryOverlay (Slot address)
open MapWalk (keys)

variable {t : Tree} {j : Key} {ks : List OfferCancel.Key}
  {s u : State} {m : OfferCodec.Meta}

theorem other (ok : canonical t) (k : OfferCancel.Key) (ne : OfferIndex.digest k ≠ j) :
    lookup j 0 (patch s u m t k) = lookup j 0 t := by
  unfold patch
  split
  · rfl
  rw [(Mutation.write ok.1 _ _).2,if_neg ne]

theorem unchanged (ok : canonical t) (away : ∀ k ∈ ks, OfferIndex.digest k ≠ j) :
    lookup j 0 (OfferStore.write s u m t ks) = lookup j 0 t := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp away
    exact (ih (OfferStore.canonical ok) b).trans (other ok k a)

theorem untouched (ok : canonical t) (away : ∀ k ∈ ks, OfferIndex.digest k ≠ j)
    (st : OfferStore.Stamp) (es : List OfferBook.Event) :
    lookup j 0 (save ks st s t es) = lookup j 0 t := by
  induction es generalizing s t with
  | nil => rfl
  | cons a es ih =>
    rw [save,ih (OfferStore.write_ok ok),unchanged ok away]

theorem valid (ok : canonical t) (st : OfferStore.Stamp) (es : List OfferBook.Event) :
    canonical (save ks st s t es) := by
  induction es generalizing s t with
  | nil => exact ok
  | cons a es ih => exact ih (OfferStore.write_ok ok)

theorem number (q : Slot) (w : DirectoryAddress.Sized q.1) :
    unsigned (address q) = DirectoryAddress.number q.1 q.2 :=
  DirectoryBookCheck.unsigned (DirectoryAddress.width w _)

theorem source {st : OfferStore.Stamp} {es : List OfferBook.Event} {ss : List Slot}
    {md : DirectoryOverlay.Stamp} {b : DirectoryBook.Table} {i : Nat}
    (width : DirectoryOverlay.Sized ss md)
    (hit : i ∈ keys (DirectoryProof.build ks st es ss md b)) :
    (∃ k ∈ ks, OfferIndex.number k = i) ∨ (∃ q ∈ ss, DirectoryAddress.number q.1 q.2 = i) := by
  have base := valid (ks := ks) (s := OfferState.empty) Mutation.empty_canonical st es
  have c : canonical (DirectoryProof.build ks st es ss md b) := DirectoryOverlay.canonical base
  obtain ⟨u,v,h,rfl⟩ := (MapKeys.values c).mp hit
  by_cases order : ∃ k ∈ ks, OfferIndex.digest k = u
  · obtain ⟨k,m,rfl⟩ := order
    exact .inl ⟨k,m,rfl⟩
  by_cases page : ∃ q ∈ ss, address q = u
  · obtain ⟨q,m,rfl⟩ := page
    exact .inr ⟨q,m,(number q (width _ m).1).symm⟩
  rw [DirectoryProof.build,DirectoryOverlay.outside base (fun q e a => page ⟨q,e,a⟩),
    untouched Mutation.empty_canonical (fun k e a => order ⟨k,e,a⟩),lookup] at h
  contradiction

end XRPL.MapSupport
