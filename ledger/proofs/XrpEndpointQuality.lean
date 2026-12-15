import XrpEndpoint
import StrandSelectCurve

/-! Parity quality and issuing direction for either endpoint class.
Step::getQualityFunc constructs the constant function at that rate. -/
namespace XRPL.XrpEndpointQuality
open XrpEndpoint (Step equal paymentEqual)
open StepPolicyQuality (Debt parity)
open StrandSelectCurve (Line Math Conversion clob project combine composed)
open StrandSelectLimit (limitOut)

def upper (_ : Step) : StrandSelectFold.Step Nat := fun _ => (some parity,.issues)

def function {α : Type} (m : Math α) (_ : Step) : StrandSelectFold.Step (Line α) :=
  fun _ => (clob m parity,.issues)

variable {α : Type} {m : Math α} {s t : Step} {q : Line α}

theorem equal_iff : equal s t = true ↔
    s.crossing = t.crossing ∧ s.account = t.account ∧ s.last = t.last := by
  simp [equal,and_assoc]

theorem ignore_adjustment (s : Step) (delta : Int) : equal s {s with adjustment := delta} = true :=
  equal_iff.mpr ⟨rfl,rfl,rfl⟩

theorem payment_iff {a : Nat} : paymentEqual s a = true ↔ s.crossing = false ∧ s.account = a := by
  simp [paymentEqual]

theorem parity_bound (s : Step) (d : Debt) : upper s d = (some parity,.issues) := rfl

theorem prefix_bound (g : Nat → Nat → Nat) (unit : g parity parity = parity)
    (xs : List (StrandSelectFold.Step Nat)) :
    StrandSelectFold.upper g (upper s :: xs) = StrandSelectFold.upper g xs := by
  simp [StrandSelectFold.upper,StrandSelectFold.scan,upper,Option.elim,unit]

theorem constant (ok : clob m parity = some q) (s : Step) (d : Debt) :
    function m s d = (some q,.issues) ∧ q.quality = some parity ∧ q.slope = m.zero := by
  obtain ⟨_,rfl⟩ := StrandSelectCurve.clob_iff.mp ok
  exact ⟨by rw [function,ok],rfl,rfl⟩

theorem identity (ok : clob m parity = some q) (s : Step) (conv : Conversion α)
    (v2 integral : Bool) (n limit : Nat) :
    limitOut v2 integral (composed m conv [function m s]) n limit = n := by
  have eq : StrandSelectFold.curve (combine m) [function m s] = some q := by
    simp [StrandSelectFold.curve,StrandSelectFold.scan,function,ok,Option.elim]
  rw [composed,eq]
  apply StrandSelectLimit.constant (c := project m conv q)
  simp [project,(constant ok s .issues).2.1]

end XRPL.XrpEndpointQuality
