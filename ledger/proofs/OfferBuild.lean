import OfferState
import OfferResult
import OfferBookKey

/-! Build the actual order and its primary and optional open book directory
    identifiers from the application result and observed page choices. -/
namespace XRPL.OfferBuild
open OfferCreate (Packet flag)
open OfferDecision
open OfferCancel (Key Row Book Ref refs bookRef)
open OfferState (Order State Valid Sound Scope)
open Activation (Rules)

def key (x : Packet) (seq : Nat) : Key := (x.account,seq)
def hybrid (x : Packet) := flag x 0x100000

def primary (r : Rules) (x : Packet) (f : Facts) : Book :=
  ⟨OfferBookKey.primary x (initial r x f).quality,f.primaryPage.getD 0⟩

def secondary (r : Rules) (x : Packet) (f : Facts) : Book :=
  ⟨OfferBookKey.secondary r x (initial r x f).quality f.residualRate,f.openPage.getD 0⟩

def row (r : Rules) (x : Packet) (seq : Nat) (f : Facts) : Row :=
  ⟨OfferIndex.number (key x seq),x.account,seq,f.ownerPage.getD 0,primary r x f,
    if hybrid x then some [secondary r x f] else none,hybrid x,x.domain,none⟩

def build (r : Rules) (x : Packet) (seq : Nat) (f : Facts) : Order :=
  ⟨row r x seq f,f.flow.pays,f.flow.gets,(initial r x f).quality,
    x.expiration,flag x 0x10000,flag x 0x80000⟩

def Apart (r : Rules) (x : Packet) (f : Facts) :=
  hybrid x = true → (primary r x f).directory ≠ (secondary r x f).directory

def Compatible (x : Packet) (f : Facts) :=
  f.flow.pays.asset = x.pays.asset ∧ f.flow.gets.asset = x.gets.asset

variable {r : Rules} {x : Packet} {seq close : Nat} {cancel : Int} {f : Facts}

theorem refs_exact :
    refs (row r x seq f) =
      [.owner x.account (f.ownerPage.getD 0),bookRef (primary r x f)] ++
        (if hybrid x then [bookRef (secondary r x f)] else []) := by
  cases h : hybrid x <;> simp [refs,row,h]

theorem pages (h : Placement r x f close cancel) :
    f.ownerPage = some (row r x seq f).ownerPage ∧
    f.primaryPage = some (row r x seq f).book.page ∧
    (hybrid x = true → x.domain ≠ none ∧ f.openPage = some (secondary r x f).page) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c⟩ := h
  have restore (s : Option Nat) (p : s ≠ none) : s = some (s.getD 0) := by
    cases s <;> simp_all
  exact ⟨restore _ a,restore _ b,fun h => ⟨(c h).1,restore _ (c h).2⟩⟩

theorem unique (apart : Apart r x f) : (refs (row r x seq f)).Nodup := by
  rw [refs_exact]
  by_cases h : hybrid x = true
  · have ne := apart h
    simp [h,bookRef,ne]
  simp [h,bookRef]

theorem valid (apart : Apart r x f) (h : Placement r x f close cancel) :
    Valid (key x seq) (build r x seq f) := by
  refine ⟨rfl,rfl,?_,unique apart,h.2.2.2.1.2⟩
  change OfferCancel.Hybrid (row r x seq f)
  cases g : hybrid x with
  | false => simp [OfferCancel.Hybrid,row,g]
  | true =>
    have d := ((pages (seq := seq) h).2.2 g).1
    simp [OfferCancel.Hybrid,row,g,Option.isSome_iff_ne_none,d]

theorem main_key (compat : Compatible x f) :
    (row r x seq f).book.directory = OfferBookKey.directory
      (build r x seq f).pays.asset (build r x seq f).gets.asset
      (row r x seq f).domain (build r x seq f).quality := by
  simp [build,row,primary,OfferBookKey.primary,compat.1,compat.2]

theorem rate (width : (initial r x f).quality < 2^64) :
    (row r x seq f).book.directory % 2^64 = (build r x seq f).quality :=
  (OfferBookKey.quality (p := x.pays.asset) (g := x.gets.asset) (x := x.domain) width).2.1

theorem both_rates (fixup : Activation.enabled r AmendmentTable.fixCleanup3_2_0.id = true)
    (width : (initial r x f).quality < 2^64) :
    (secondary r x f).directory % 2^64 = (row r x seq f).book.directory % 2^64 := by
  rw [rate width]
  change OfferBookKey.directory x.pays.asset x.gets.asset none (OfferBookKey.openRate r
    (initial r x f).quality f.residualRate) % 2^64 = (initial r x f).quality
  rw [OfferBookKey.openRate,if_pos fixup,(OfferBookKey.quality width).2.1]


end XRPL.OfferBuild
