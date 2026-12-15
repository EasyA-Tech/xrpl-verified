import DirectoryAddress
import DirectoryRecord
import OfferBookKey

/-! Typed owner and order-book page descriptors and lossless projection
    to the directory model. The zero-presence bits account for both page
    creation and subsequent relinking. -/
namespace XRPL.DirectoryBuild
open DirectoryChain (Dir Page)
open OfferCreate (Asset)
open DirectoryRecord (Record)
open OfferBookKey (Sized)

structure Book where
  pays : Asset
  gets : Asset
  rate : Nat
  domain : Option Nat := none
  deriving DecidableEq, Repr

structure Metadata where
  flags : Nat := 0
  previousLedger : Option Nat := none
  previousID : Option Nat := none
  sponsor : Option Nat := none
  keepPrev : Bool := false
  keepNext : Bool := false
  book : Option Book := none
  deriving DecidableEq, Repr

abbrev Fits (p : Page) :=
  p.prev < 256^8 ∧ p.next < 256^8 ∧ DirectoryIndexes.Valid p.indexes

abbrev BookValid (b : Book) :=
  Sized b.pays ∧ Sized b.gets ∧ b.rate < 256^8 ∧ b.domain.getD 0 < 256^32

def Description : Dir → Option Book → Prop
  | .owner _, none => True
  | .book _, some b => BookValid b
  | _, _ => False

abbrev Valid (d : Dir) (m : Metadata) :=
  DirectoryAddress.Sized d ∧ m.flags < 256^4 ∧ m.previousLedger.getD 0 < 256^4 ∧
  m.previousID.getD 0 < 256^32 ∧ m.sponsor.getD 0 < 256^20 ∧ Description d m.book

def link (i : Nat) (keep : Bool) : Option Nat :=
  if keep || i != 0 then some i else none

def owner : Dir → Option Nat
  | .owner a => some a
  | .book _ => none

def currency : Asset → Option Nat
  | .issue c _ => some c
  | .mpt .. => none

def issuer : Asset → Option Nat
  | .issue _ a => some a
  | .mpt .. => none

def mpt : Asset → Option Nat
  | .issue .. => none
  | .mpt s a => some (s * 2^160 + a)

def build (d : Dir) (p : Page) (m : Metadata) : Record :=
  { flags := m.flags, previousLedger := m.previousLedger,
    next := link p.next m.keepNext, prev := link p.prev m.keepPrev,
    exchangeRate := m.book.map Book.rate, previousID := m.previousID,
    root := DirectoryAddress.root d, domain := m.book.bind Book.domain,
    owner := owner d, sponsor := m.sponsor, indexes := p.indexes,
    paysCurrency := m.book.bind (fun b => currency b.pays),
    paysIssuer := m.book.bind (fun b => issuer b.pays),
    getsCurrency := m.book.bind (fun b => currency b.gets),
    getsIssuer := m.book.bind (fun b => issuer b.gets),
    paysMPT := m.book.bind (fun b => mpt b.pays),
    getsMPT := m.book.bind (fun b => mpt b.gets) }

theorem read_link (i : Nat) (keep : Bool) : (link i keep).getD 0 = i := by
  unfold link
  split
  · rfl
  · next h => simp at h; exact h.2.symm

theorem link_none {i : Nat} {keep : Bool} :
    link i keep = none ↔ keep = false ∧ i = 0 := by simp [link]

theorem page (d : Dir) (p : Page) (m : Metadata) :
    DirectoryRecord.page (build d p m) = p := by
  simp [DirectoryRecord.page,build,read_link]

theorem root (d : Dir) (p : Page) (m : Metadata) :
    (build d p m).root = DirectoryAddress.root d := rfl

theorem fields {a : Asset} (v : Sized a) :
    (currency a).getD 0 < 256^20 ∧ (issuer a).getD 0 < 256^20 ∧
    (mpt a).getD 0 < 256^24 := by
  cases a with
  | issue c i => exact ⟨v.1,v.2,(by decide : 0 < 256^24)⟩
  | mpt s i =>
    obtain ⟨hs,hi⟩ := v
    refine ⟨(by decide : 0 < 256^20),(by decide : 0 < 256^20),?_⟩
    change s * 2^160 + i < 256^24
    omega

theorem valid {d : Dir} {p : Page} {m : Metadata} (v : Valid d m) (h : Fits p) :
    DirectoryRecord.Valid (build d p m) := by
  obtain ⟨dp,fl,l,id,sp,desc⟩ := v
  obtain ⟨prev,next,index⟩ := h
  refine ⟨fl,DirectoryAddress.root_width dp,index,?_⟩
  simp only [DirectorySlots.Fits,DirectoryRecord.first,DirectoryRecord.second,
    DirectoryRecord.third,build,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,read_link]
  cases d with
  | owner a =>
    cases hb : m.book with
    | none =>
      simp only [owner,Option.map_none,Option.bind_none,Option.getD_none,Option.getD_some]
      exact ⟨⟨l,next,prev,by decide,id⟩,
        ⟨by decide,by decide,dp,sp,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩
    | some b => rw [hb] at desc; contradiction
  | book k =>
    cases hb : m.book with
    | none => rw [hb] at desc; contradiction
    | some b =>
      rw [hb] at desc
      obtain ⟨hp,hg,rate,domain⟩ := desc
      obtain ⟨pc,pi,pt⟩ := fields hp
      obtain ⟨gc,gi,gt⟩ := fields hg
      simp only [owner,Option.map_some,Option.bind_some,Option.getD_none,Option.getD_some]
      exact ⟨⟨l,next,prev,rate,id⟩,⟨by decide,domain,by decide,sp,pc,pi,gc,gi⟩,pt,gt⟩

theorem read {d : Dir} {p : Page} {m : Metadata} (v : Valid d m) (h : Fits p) :
    (DirectoryRecord.decode (DirectoryRecord.encode (build d p m))).map DirectoryRecord.page =
      some p := by
  rw [DirectoryRecord.decode_encode (valid v h)]
  exact congrArg some (page d p m)

end XRPL.DirectoryBuild
