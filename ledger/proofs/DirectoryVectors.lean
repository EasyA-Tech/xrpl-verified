import DirectoryTyped
import OfferVectors

/-! Generated root and non-root entries. The three hybrid page-zero
    references are those of the member Offer fixture. -/
namespace XRPL.DirectoryVectors
open DirectoryChain (Dir Page)
open DirectoryBuild (Book Metadata build)
open DirectoryRecord (Record)
open OfferCreate (Asset)
open OfferVectors (direct one alpha beta)
open OracleWire (Bytes)

structure Fixture where
  dir : Dir
  index : Nat
  page : Page
  meta : Metadata

def record (x : Fixture) := build x.dir x.page x.meta
abbrev Good (x : Fixture) :=
  DirectoryBuild.Valid x.dir x.meta ∧ DirectoryBuild.Fits x.page ∧ x.index < 256^8

def held (seq : Nat) (prev next : Nat := 0) : Page :=
  ⟨prev,next,[OfferIndex.number (42,seq)]⟩

def member : Fixture := ⟨.owner 42,0,held 12,{}⟩

def quote (b : Book) (i : Nat) (p : Page) : Fixture :=
  ⟨.book (direct b.pays b.gets b.domain b.rate),i,p,{book := some b}⟩

def market (d : Option Nat) : Book :=
  ⟨OfferExample.pays.asset,OfferExample.gets.asset,OfferDemo.quality,d⟩
def primary := quote (market (some CredScenario.doc)) 0 (held 12)
def secondary := quote (market none) 0 (held 12)
def forward := quote ⟨OfferExample.pays.asset,alpha.asset,one,none⟩ 0 (held 13)
def reverse := quote ⟨alpha.asset,OfferExample.pays.asset,one,none⟩ 9 (held 14 3 0)
def both := quote ⟨alpha.asset,beta.asset,one,none⟩ (2^64-1) (held 15 (2^64-2) 0)
def stamped : Fixture :=
  ⟨.owner 42,2,held 14 0 0,{previousLedger := some 117, previousID := some 18, sponsor := some 7, keepPrev := true, keepNext := true}⟩
def sizes (n : Nat) : Fixture :=
  ⟨.owner 42,0,⟨0,0,List.range n⟩,{}⟩
def fixtures := [member,primary,secondary,forward,reverse,both,stamped,
    sizes 0,sizes 6,sizes 7,sizes 32]
def nft : Record := {root := 10, nftID := some 11, indexes := [12]}

theorem held_fits {i j : Nat} (n : Nat) (hi : i < 256^8) (hj : j < 256^8) :
    DirectoryBuild.Fits (held n i j) := by
  refine ⟨hi,hj,(by decide : 1 ≤ 32),?_⟩
  simp only [held,List.mem_singleton]
  intro x eq
  rw [eq]
  exact OfferIndex.width (42,n)

theorem quote_good {b : Book} {i : Nat} {p : Page} (book : DirectoryBuild.BookValid b)
    (idx : i < 256^8) (hp : DirectoryBuild.Fits p) : Good (quote b i p) := by
  have width : DirectoryAddress.Sized (quote b i p).dir := by
    change direct b.pays b.gets b.domain b.rate < 256^32
    rw [OfferVectors.direct_eq]
    exact OfferBookKey.bounded _ _ _ _
  exact ⟨⟨width,(by decide : 0 < 256^4),(by decide : 0 < 256^4),
    (by decide : 0 < 256^32),(by decide : 0 < 256^20),book⟩,hp,idx⟩

theorem market_good {d : Option Nat} (h : d.getD 0 < 256^32) :
    DirectoryBuild.BookValid (market d) := by
  exact ⟨(by decide : OfferBookKey.Sized OfferExample.pays.asset),
    (by decide : OfferBookKey.Sized OfferExample.gets.asset),
    (by decide : OfferDemo.quality < 256^8),h⟩

theorem sizes_good {n : Nat} (bound : n ≤ 32) : Good (sizes n) := by
  refine ⟨?_,⟨(by decide : 0 < 256^8),(by decide : 0 < 256^8),?_,?_⟩,(by decide : 0 < 256^8)⟩
  · change DirectoryBuild.Valid (.owner 42) {}
    decide
  · simpa [sizes] using bound
  · intro i h
    have := List.mem_range.mp h
    change i < n at this
    omega

theorem good : ∀ x ∈ fixtures, Good x := by
  have fit : CredScenario.doc < 256^32 := by
    rw [OfferVectors.domain_key]
    exact CredDomainKeys.bounded _
  have width : (some CredScenario.doc).getD 0 < 256^32 := by
    rw [Option.getD_some]
    exact fit
  have z : 0 < 256^8 := by decide
  simp only [fixtures,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  refine ⟨⟨by decide,held_fits 12 z z,z⟩,quote_good (market_good (d := some CredScenario.doc) width) z (held_fits 12 z z),
    quote_good (market_good (d := none) (by decide)) z (held_fits 12 z z),
    quote_good (by decide) z (held_fits 13 z z),
    quote_good (by decide) (by decide) (held_fits 14 (by decide) z),
    quote_good (by decide) (by decide) (held_fits 15 (by decide) z),
    ⟨by decide,held_fits 14 z z,by decide⟩,sizes_good (by decide),sizes_good (by decide),
    sizes_good (by decide),sizes_good (by decide),fun _ => trivial⟩

theorem read_all (x : Fixture) (mem : x ∈ fixtures) :
    DirectoryTyped.recover x.dir (DirectoryRecord.encode (record x)) =
      some (x.page,DirectoryTyped.normalize x.page x.meta) :=
  DirectoryTyped.recover_build (good x mem).1 (good x mem).2.1

theorem nft_read : DirectoryRecord.decode (DirectoryRecord.encode nft) = some nft :=
  DirectoryRecord.decode_encode (by decide)

theorem member_refs :
    [member,primary,secondary].map (fun x => x.dir.ref x.index) =
      OfferCancel.refs OfferVectors.member.order.row := by
  rw [← OfferVectors.member_eq]
  simp only [member,primary,secondary,quote,OfferVectors.direct_eq,market]
  rfl

def buffers (x : Fixture) : List Bytes :=
  [DirectoryAddress.encode x.dir x.index, DirectoryIndexes.encode x.page.indexes,
   DirectoryRecord.encode (record x)]

def addresses : List Bytes :=
  [DirectoryAddress.encode primary.dir 0,DirectoryAddress.encode secondary.dir 0,
    DirectoryAddress.encode member.dir 0,NativeWire.putBE 32 (OfferIndex.number (42,12))]

def distinct : Bool := decide addresses.Nodup
def vectors : List Bytes :=
  fixtures.flatMap buffers ++ [DirectoryRecord.encode nft] ++ addresses ++
    [[if distinct then 1 else 0]]

end XRPL.DirectoryVectors
