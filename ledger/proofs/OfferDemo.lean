import OfferHistory
import OfferExample
import DelegateDemo

/-! One USD for one million drops on a permissioned book and an open
    book. No crossing occurs and all three insertions use page zero. -/
namespace XRPL.OfferDemo
open OfferCall OfferBook
open OfferExample (member request rules facts late pays gets)
open OfferState (State empty)
open CredScenario (world doc)
open SHAMap (Tree)

def quality := 79 * 2^56 + 10^15
def app : OfferDecision.Facts :=
  ⟨⟨none,none,quality,pays,quality⟩,⟨0,pays,gets⟩,false,10^9,true,
    50000000,10000000,some 0,some 0,some 0,quality⟩

def ctx (t : Tree) : Context := ⟨rules,request,.valid,⟨world,t⟩,true⟩
def submit (t : Tree) : Create := ⟨ctx t,member,none,facts,app,[]⟩
def delayed (t : Tree) : Create := {submit t with facts := late}
def revoke (t : Tree) : Cancel :=
  ⟨{ctx t with q := {request with sequence := 13}},⟨42,12⟩,some 13,true⟩

def slot : OfferCancel.Key := (42,12)
def scope : OfferState.Scope :=
  ⟨fun k => k = slot,by rintro k rfl; unfold OfferIndex.Sized; decide,
    fun _ _ x y _ => x.trans y.symm⟩
def value := OfferBuild.build rules member 12 app
def book := OfferState.place empty slot value
def primary := (OfferBuild.primary rules member app).directory
def secondary := (OfferBuild.secondary rules member app).directory
def Separate := primary ≠ secondary

variable {t : Tree}

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem permission_ok : permission (submit t) = 0 := by
  apply OfferDispatch.permission_iff.mpr
  exact ⟨OfferExample.member_run,DelegateGrant.allows_none⟩

theorem accepted : Admitted (submit t) :=
  ⟨permission_ok,OfferExample.member_claim,OfferExample.member_review⟩

theorem declined : code empty (delayed t) = 148 := by
  have a : permission (delayed t) = 0 := permission_ok
  have b : claim (delayed t) = 0 := OfferExample.late_claim
  have c : review (delayed t) = 148 := OfferExample.late_review
  simp [code,a,b,c]

theorem posted : Created empty (submit t) := by
  refine ⟨rfl,rfl,accepted,?_⟩
  change OfferDecision.Placement rules member app 1010 0
  apply OfferDecision.place_iff.mp
  rfl

theorem successful : kept (submit t).ctx (code empty (submit t)) = true := by
  apply kept_iff.mpr
  refine ⟨rfl,rfl,code_iff.mpr ⟨accepted,?_⟩⟩
  have g := (posted (t := t)).2.2.2
  exact congrArg OfferDecision.Result.code (OfferDecision.placement g)

theorem start : base empty (.create (submit t)) = empty := by
  rw [base,if_pos successful]
  rfl

theorem issued : step empty (.create (submit t)) = book := by
  have yes := (created_iff (s := empty) (a := .create (submit t)) (e := submit t)).mpr ⟨rfl,posted⟩
  rw [step,yes,start]
  rfl

theorem early (sep : Separate) : OK scope empty (.create (submit t)) := by
  constructor
  · refine ⟨?_,fun _ _ => ?_⟩
    · intro k eq
      change none = some k at eq
      cases eq
    · exact (show True from trivial)
  intro e h
  have same := Event.create.inj (created_iff.mp h).1
  subst e
  rw [start]
  exact ⟨rfl,rfl,fun _ => sep,⟨rfl,rfl⟩,fun _ _ => (show 0 < 32 by decide)⟩

theorem late_unchanged : step empty (.create (delayed t)) = empty := by
  simp [step,put,kept,base,declined]

theorem sound (sep : Separate) : OfferState.Sound scope book := by
  rw [← issued (t := .empty)]
  exact preserved (OfferState.initial _) (early sep)

theorem full (sep : Separate) :
    book.orders slot = some value ∧ ∀ p, OfferIndex.number slot ∈ book.pages p ↔
      p = .owner 42 0 ∨ p = .book primary 0 ∨ p = .book secondary 0 := by
  have hit : book.orders slot = some value := by simp only [book,OfferState.place,if_true]
  refine ⟨hit,fun p => ?_⟩
  rw [OfferState.contents (sound sep) (show scope.keys slot from rfl) hit]
  change p ∈ [OfferCancel.Ref.owner 42 0,.book primary 0,.book secondary 0] ↔ _
  simp

theorem cancel_success (sep : Separate) :
    kept (revoke t).ctx (cancelCode book (revoke t)) = true := by
  apply kept_iff.mpr
  refine ⟨rfl,rfl,(cancel_iff (sound sep) (show scope.keys (target (revoke t)) from rfl)).mpr ?_⟩
  refine ⟨?_,⟨13,rfl,by change 12 < 13; decide⟩,rfl⟩
  rw [cancelGate,OfferCancelGate.check_iff]
  refine ⟨?_,by change 0 < 12; decide,DelegateGrant.allows_none⟩
  change OfferCancelGate.Common rules {request with sequence := 13} .valid ⟨42,12⟩
  unfold OfferCancelGate.Common
  decide

theorem later (sep : Separate) :
    (step book (.cancel (revoke t))).orders slot = none ∧
    ∀ p, OfferIndex.number slot ∉ (step book (.cancel (revoke t))).pages p := by
  have ok : OK scope book (.cancel (revoke t)) := by
    refine ⟨rfl,?_⟩
    intro e h
    rw [put] at h
    cases h
  exact OfferHistory.persists (es := []) (c := revoke t) (s := book) (sound sep)
    (show Ready scope book [.cancel (revoke t)] from ⟨ok,trivial⟩)
    (cancel_success sep) trivial

theorem access_order (sep : DelegateDemo.Separate) (keys : Separate) :
    ∃ t, DelegateJoint.replay DelegateDemo.stamp DelegateJoint.initial DelegateScenario.allow =
        some (⟨world,t⟩,[DelegateScenario.issue,DelegateScenario.domain,DelegateScenario.accept]) ∧
      DelegateAccess.Qualified DelegateScenario.allow world 1010 doc 42 ∧
      step empty (.create (submit t)) = book ∧
      step empty (.create (delayed t)) = empty ∧ code empty (delayed t) = 148 ∧
      (∀ p, OfferIndex.number slot ∈ book.pages p ↔
        p = .owner 42 0 ∨ p = .book primary 0 ∨ p = .book secondary 0) ∧
      (step book (.cancel (revoke t))).orders slot = none ∧
      ∀ p, OfferIndex.number slot ∉ (step book (.cancel (revoke t))).pages p := by
  obtain ⟨t,_,saved,_,_,_,_,_,_,_,access⟩ := DelegateDemo.order sep
  exact ⟨t,saved,access,issued,late_unchanged,declined,(full keys).2,later keys⟩


end XRPL.OfferDemo
