import TipAccess
import BookDemo

/-! Compare reading the same hybrid offer with and without
    fixCleanup3_3_0. The owner's credential expires before the order. -/
namespace XRPL.BookExpiry
open CredScenario (doc world)
open OfferExample (pays gets)
open OfferDemo (slot value quality)
open Stream (Tip Book classify)
open StreamFilter (Basic Live Positive)
open TipAccess (entry Observations)
open AmendmentTable (fixCleanup3_3_0 fixCleanup3_2_0)

def rules (fixed : Bool) : Activation.Rules :=
  if fixed then {OfferExample.rules with presets := [fixCleanup3_3_0.id]} else OfferExample.rules

def market (member : Bool) (now : Nat) : Book :=
  ⟨pays.asset,gets.asset,BookBounds.dom member,now,true,true,.none,.none⟩

def facts (now : Nat) : Observations :=
  ⟨world,now,false,0,0,gets,gets,none,quality⟩

def row (fixed : Bool) (now : Nat) := entry (rules fixed) (facts now) value
def tip (fixed member : Bool) (now : Nat) : Tip :=
  ⟨BookBounds.root member,OfferIndex.number slot,quality,some (row fixed now)⟩

set_option maxRecDepth 8192
variable {fixed member : Bool} {now : Nat}

theorem mode : Activation.enabled (rules fixed) fixCleanup3_3_0.id = fixed := by
  cases fixed <;> decide

theorem access : (row fixed now).member = true ↔ CredAccess.access world now doc 42 = 0 := by
  have old : ¬ Activation.Active (rules fixed) fixCleanup3_2_0.id := by
    rw [← Activation.enabled_iff]
    cases fixed <;> decide
  rw [row,TipAccess.membership (id := doc) rfl,StreamDomain.member_iff]
  constructor
  · rintro ⟨o,hit,_,_,_,good⟩
    obtain rfl := Option.some.inj hit
    exact good
  intro h
  exact ⟨value.row,rfl,rfl,fun _ => ⟨[⟨OfferDemo.secondary,0⟩],rfl,fun _ => rfl⟩,
    fun x => (old x).elim,h⟩

theorem basic (young : now < 1200) : Basic (rules fixed) (market member now) (row fixed now) := by
  refine ⟨?_,show pays.positive = true ∧ gets.positive = true from by decide, rfl,?_⟩
  · intro n e
    obtain rfl := Option.some.inj (show some 1200 = some n from e)
    exact young
  · simp [Stream.pools,Stream.pool,market,Stream.authorized]

theorem aligned : Stream.mismatch (rules fixed) (market member now) (row fixed now) = false := by
  change (_ && (BookBounds.dom member).isSome && (some doc != BookBounds.dom member)) = false
  cases member <;> simp [BookBounds.dom]

theorem required :
    Stream.requireMember (rules fixed) (market member now) (row fixed now) = (!fixed || member) := by
  change ((!Activation.enabled (rules fixed) fixCleanup3_3_0.id ||
    (BookBounds.dom member).isSome) && (some doc).isSome) = _
  rw [mode]
  cases member <;> simp [BookBounds.dom]

theorem funds : Stream.funds (row fixed now) false = gets := rfl

theorem eligible (young : now < 1200) :
    classify (rules fixed) (market member now) quality (row fixed now) = .accept gets ↔
      ((!fixed || member) = true → CredAccess.access world now doc 42 = 0) := by
  rw [StreamFilter.accept_iff,StreamFilter.Eligible,StreamFilter.Funded,StreamFilter.Access,
    aligned,required,access,funds]
  have enough : gets.positive = true := by decide
  have large : Stream.dust quality (row fixed now) = some false := rfl
  simp only [basic young,enough,large,true_and,and_true]

theorem skipped (young : now < 1200) :
    classify (rules fixed) (market member now) quality (row fixed now) = .skip .domain true ↔
      (!fixed || member) = true ∧ CredAccess.access world now doc 42 ≠ 0 := by
  have no : (row fixed now).member = false ↔ CredAccess.access world now doc 42 ≠ 0 := by
    rw [Bool.eq_false_iff,Ne,access]
  rw [StreamFilter.domain_iff,aligned,required,no]
  simp only [basic young,true_and,and_true]

end XRPL.BookExpiry
