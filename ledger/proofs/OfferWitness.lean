import OfferChain
import OfferDemo

/-! For the hybrid example, derive the three returned page numbers
    from a successful allocation on the empty directory table. -/
namespace XRPL.OfferWitness
open OfferDemo OfferChain OfferCall OfferBook
open DirectoryBook (Table emptyTable project)
open DirectoryChain (Dir)
open OfferCancel (Ref)
open SHAMap (Tree)
open OfferState (empty)

variable {t : Tree}

theorem zero_page {b : Table} {d : Dir} (fixed : Bool) (i : Nat)
    (abs : b d = DirectoryChain.empty) :
    DirectoryBook.place fixed b i d =
      some (d.ref 0,DirectoryBook.set b d (DirectoryChain.insert d DirectoryChain.empty 0 i)) :=
  DirectoryBook.place_iff.mpr ⟨0,_,by rw [abs]; rfl,rfl,rfl⟩

theorem three {a d u : Nat} (neq : d ≠ u) (fixed : Bool) (i : Nat) :
    ∃ out, DirectoryBook.attach fixed emptyTable i [.owner a,.book d,.book u] =
      some ([.owner a 0,.book d 0,.book u 0],out) := by
  let put (b : Table) (x : Dir) := DirectoryBook.set b x
    (DirectoryChain.insert x DirectoryChain.empty 0 i)
  let owner := put emptyTable (.owner a)
  let main := put owner (.book d)
  have h : owner (.book d) = DirectoryChain.empty := rfl
  have j : main (.book u) = DirectoryChain.empty := by
    simp [main,owner,put,DirectoryBook.set,Ne.symm neq,emptyTable]
  refine ⟨put main (.book u),?_⟩
  rw [DirectoryBook.attach,zero_page (b := emptyTable) (d := .owner a) fixed i rfl]
  have openStep : DirectoryBook.attach fixed main i [.book u] =
      some ([.book u 0],put main (.book u)) := by
    rw [DirectoryBook.attach,zero_page fixed i j]
    rfl
  have rest : DirectoryBook.attach fixed owner i [.book d,.book u] =
      some ([.book d 0,.book u 0],put main (.book u)) := by
    rw [DirectoryBook.attach,zero_page fixed i h]
    simp only [Option.bind_eq_bind,Option.some_bind]
    rw [openStep]
    rfl
  simp only [Option.bind_eq_bind,Option.some_bind]
  rw [rest]
  rfl

theorem prep_empty : prep empty emptyTable (.create (submit t)) = emptyTable := by
  rw [prep,if_pos successful]
  rfl

theorem picked {e : Create} {b : Table}
    (h : DirectoryBook.attach (fixed e) emptyTable (OfferIndex.number (index e))
      ((OfferCancel.refs (order e).row).map DirectoryBook.dir) = some (OfferCancel.refs (order e).row,b)) :
    allocate emptyTable e = some b :=
  Option.bind_eq_some.mpr ⟨_,h,if_pos rfl⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 100000

theorem add (sep : Separate) :
    ∃ b, advance empty emptyTable (.create (submit t)) = some b ∧ Matches book b := by
  have made := (created_iff (a := .create (submit t))).mpr (show
    Event.create (submit t) = Event.create (submit t) ∧ Created empty (submit t) from ⟨rfl,posted⟩)
  obtain ⟨b,first⟩ := three (a := 42) (d := primary) (u := secondary) sep
    (fixed (submit t)) (OfferIndex.number slot)
  have apply : allocate emptyTable (submit t) = some b := by
    have choices : OfferCancel.refs (order (submit t)).row =
        [.owner 42 0,.book primary 0,.book secondary 0] := by
      change OfferCancel.refs value.row = _
      rw [value,OfferBuild.build]
      simp only [OfferBuild.refs_exact]
      rfl
    have ident : index (submit t) = slot := rfl
    apply picked
    rw [choices,ident]
    simp only [List.map_cons,List.map_nil,DirectoryBook.dir]
    exact first
  refine ⟨b,?_,?_⟩
  · rw [advance,made,prep_empty]; exact apply
  exact (allocated OfferChain.first apply).1

theorem cycle (sep : Separate) :
    ∃ b u, advance empty emptyTable (.create (submit t)) = some b ∧
      advance book b (.cancel (revoke t)) = some u ∧
      DirectoryBook.Sound b ∧ DirectoryBook.Sound u ∧
      (∀ p, OfferIndex.number slot ∈ project b p ↔
        p = .owner 42 0 ∨ p = .book primary 0 ∨ p = .book secondary 0) ∧
      ∀ p, OfferIndex.number slot ∉ project u p := by
  obtain ⟨b,hit,valid⟩ := add (t := t) sep
  let u := prep book b (.cancel (revoke t))
  have post : Matches (step book (.cancel (revoke t))) u :=
    prepared (a := .cancel (revoke t)) (sound sep) valid rfl
  refine ⟨b,u,hit,rfl,valid.1,post.1,?_,?_⟩
  · rw [valid.2]; exact (full sep).2
  · rw [post.2]; exact (later sep).2


end XRPL.OfferWitness
