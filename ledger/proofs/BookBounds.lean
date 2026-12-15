import BookTrial

/-! The executable byte check and the two cursor checks used in the
    example. The arithmetic uses 256-bit wrapping at the upper endpoint. -/
namespace XRPL.BookBounds
open BookSnapshot (Between)
open BookTrial (Clean)
open OfferDemo (primary secondary quality slot)
open OfferExample (pays gets)
open CredScenario (doc)
open OfferIndex (number owner)

def dom (member : Bool) := if member then some doc else none
def start (member : Bool) := BookTip.openBook pays.asset gets.asset (dom member)
def root (member : Bool) := if member then primary else secondary

def separated (s : BookTip.Cursor) (r other account index : Nat) :=
  BookTip.eligible s r && !BookTip.eligible s other &&
    !BookTip.eligible s account && !BookTip.eligible s index

def test (member : Bool) :=
  let level (u : Bool) := OfferVectors.direct pays.asset gets.asset (dom u) quality
  let s := BookTip.start (OfferBookKey.high pays.asset gets.asset (dom member) * 2^64)
  separated s (level member) (level (!member)) (owner 42) (number slot)

def checked := DirectoryVectors.distinct && test true && test false

set_option maxRecDepth 8192
theorem level (member : Bool) :
    OfferVectors.direct pays.asset gets.asset (dom member) quality = root member := by
  rw [OfferVectors.direct_eq]
  cases member
  · exact DirectoryExample.secondaryPrice
  exact DirectoryExample.primaryPrice

theorem rate (member : Bool) : root member % 2^64 = quality := by
  rw [← level,OfferVectors.direct_eq]
  exact (OfferBookKey.quality (by decide : quality < 2^64)).2.1

theorem cursor (member : Bool) :
    BookTip.start (OfferBookKey.high pays.asset gets.asset (dom member) * 2^64) = start member := by
  rw [← OfferBookKey.base_eq]
  rfl

theorem range (ok : checked = true) (member : Bool) :
    DirectoryMember.DistinctWords ∧ Clean (start member) ∧
    Between (start member) (root member) ∧ ¬ Between (start member) (root (!member)) := by
  simp only [checked,Bool.and_eq_true] at ok
  have good : test member = true := by
    cases member
    · exact ok.2
    exact ok.1.2
  simp only [test,level,cursor,separated,BookTip.eligible,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at good
  exact ⟨ok.1.1,⟨good.1.2,good.2⟩,good.1.1.1,good.1.1.2⟩

end XRPL.BookBounds
