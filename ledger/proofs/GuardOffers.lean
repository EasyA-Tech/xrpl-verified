import GuardLines
import InvariantAmounts

/-! Sign-preserving encoding for the NoBadOffers scalar adapter. -/
namespace XRPL.GuardOffers
open InvariantCleanup (source target)
open InvariantAmounts
open GuardLines (encode)
open GuardTerms (offer_check)

/-- The visitor uses the sign and the two native markers. Magnitudes
    can differ from the scalar inputs and need no machine-width bound. -/
def reprWord (a : Amount) : Word := if signed a < 0 then -1 else 0

theorem sign_preserved (a : Amount) : (reprWord a).slt 0#64 = negative a := by
  apply Bool.eq_iff_iff.mpr
  rw [negative_iff,reprWord]
  split
  · exact iff_of_true (by decide) (by assumption)
  · exact iff_of_false (by decide) (by assumption)

theorem amounts (o : Offer) :
    ((reprWord o.pays).slt 0#64 || (reprWord o.gets).slt 0#64 ||
      (native o.pays && native o.gets)) = badOffer o := by
  rw [sign_preserved,sign_preserved,badOffer]
  cases negative o.pays <;> cases negative o.gets <;> simp

def step (prior : Bool) (v : Row) :=
  let old := v.2.oldOffer
  let new := v.2.newOffer
  offer_check prior (source v.1).isNone (encode ((source v.1).getD 0))
    (native old.pays) (native old.gets) (reprWord old.pays) (reprWord old.gets)
    (encode (target v.1)) (native new.pays) (native new.gets)
    (reprWord new.pays) (reprWord new.gets) == 0

theorem old_test (k : Option Nat) (b : Bool) :
    (!k.isNone && ((encode (k.getD 0) == 111#16) && b)) =
    ((k == some 111) && b) := by
  cases k with
  | none => rfl
  | some n =>
    have h : (encode n == 111#16) = (n == 111) := GuardLines.tag _ _ (by decide)
    simp [h]

theorem one (prior : Bool) (v : Row) : step prior v = visitOffer prior v := by
  have h : (encode (target v.1) == 111#16) = (target v.1 == 111) :=
    GuardLines.tag _ _ (by decide)
  simp only [step,offer_check,GuardLines.zero,amounts,old_test,h,visitOffer]
  cases source v.1 == some 111 <;> cases target v.1 == 111 <;> simp

theorem finalizer (rs : List Row) : (!rs.foldl step false) = offers rs := by
  rw [show step = visitOffer from funext fun p => funext fun v => one p v]
  rfl

theorem all_offers (rs : List Row) : rs.foldl step false = false ↔ ∀ v ∈ rs, OfferOK v := by
  rw [← offers_iff,← finalizer,Bool.not_eq_true']

end XRPL.GuardOffers
