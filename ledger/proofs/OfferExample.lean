import OfferDispatch
import OfferDomain
import CredScenario

/-! Domain owner and member fixture at and immediately after credential expiry. -/
namespace XRPL.OfferExample
open OfferCreate
open CredScenario (world doc)
open AmendmentTable (featurePermissionedDEX fixCleanup3_4_0 fixCleanup3_5_0)
open OfferDomain (review)

def rules : Activation.Rules :=
  ⟨[],[featurePermissionedDEX.id,fixCleanup3_4_0.id,fixCleanup3_5_0.id]⟩
def request := CredExample.request
def pays : Amount := ⟨.issue 0x5553440000000000 84,1000000000000000,false,-15⟩
def gets : Amount := ⟨.issue 0 0,1000000,false,0⟩
def packet (a id : Nat) : Packet := ⟨a,0x100000,pays,gets,some id,some 1200,none⟩
def member := packet 42 doc
def owner := packet 7 doc
def facts : Facts := {sequence := some 12, close := 1010}
def late : Facts := {facts with close := 1011}

theorem current : Activation.Active rules fixCleanup3_4_0.id :=
  Activation.enabled_iff.mp (by decide)

theorem flight_member (id : Nat) : OfferDispatch.run rules request .valid (packet 42 id) = 0 := by
  have ok : flight rules (packet 42 id) = 0 := by
    rw [OfferAdmission.flight_iff]
    have off : ¬ Activation.Active rules AmendmentTable.fixCleanup3_2_0.id := by
      rw [← Activation.enabled_iff]; decide
    simp [OfferAdmission.Good,packet,off,flag] <;> decide
  rw [OfferDispatch.run_iff]
  refine ⟨by rfl,ok,?_⟩
  simp only [OfferDispatch.Common,OfferDispatch.common,OfferDispatch.calls,GateDispatch.context,
    OfferDispatch.request,extra,packet,Option.isNone_some]
  decide

theorem member_run : OfferDispatch.run rules request .valid member = 0 := flight_member doc

theorem member_review : review rules member facts world = 0 :=
  by simpa only [review,member,packet,facts,Activation.enabled_iff.mpr current,if_true]
    using CredScenario.at_expiry.1

theorem late_review : review rules member late world = 148 :=
  by simpa only [review,member,packet,late,Activation.enabled_iff.mpr current,if_true]
    using CredScenario.at_expiry.2

theorem owner_review : review rules owner late world = 0 := by
  have known : world.domains.rows doc = some CredScenario.domainRow := CredScenario.installed
  simp [review,owner,packet,late,Activation.enabled_iff.mpr current,CredAccess.access,
    CredAccess.view,CredDomainPolicy.view,known,DomainAdmission.applyCode,
    CredDomain.policyRow,CredScenario.domainRow]

theorem member_claim : claim rules member (OfferDomain.facts rules member facts world) = 0 := by
  have scope := (OfferDomain.current (f := facts) (s := world)
    (x := member) (id := doc) rfl current).mpr (.inl CredScenario.at_expiry.1)
  exact OfferAdmission.claim_iff.mpr ⟨12,rfl,rfl,rfl,fun _ => rfl,
    by simp [member,packet],by simp [member,packet,OfferDomain.facts,facts],
    fun _ => rfl,scope,rfl,rfl⟩

theorem late_claim : claim rules member (OfferDomain.facts rules member late world) = 0 := by
  have scope := (OfferDomain.current (f := late) (s := world)
    (x := member) (id := doc) rfl current).mpr (.inr CredScenario.at_expiry.2)
  exact OfferAdmission.claim_iff.mpr ⟨12,rfl,rfl,rfl,fun _ => rfl,
    by simp [member,packet],by simp [member,packet,OfferDomain.facts,late],
    fun _ => rfl,scope,rfl,rfl⟩

theorem flight_owner (id : Nat) : OfferDispatch.run rules request .valid (packet 7 id) = 0 := by
  have ok : flight rules (packet 7 id) = 0 := by
    rw [OfferAdmission.flight_iff]
    have off : ¬ Activation.Active rules AmendmentTable.fixCleanup3_2_0.id := by
      rw [← Activation.enabled_iff]; decide
    simp [OfferAdmission.Good,packet,off,flag] <;> decide
  rw [OfferDispatch.run_iff]
  refine ⟨by rfl,ok,?_⟩
  simp only [OfferDispatch.Common,OfferDispatch.common,OfferDispatch.calls,GateDispatch.context,
    OfferDispatch.request,extra,packet,Option.isNone_some]
  decide

theorem owner_run : OfferDispatch.run rules request .valid owner = 0 := flight_owner doc

theorem owner_claim : claim rules owner (OfferDomain.facts rules owner late world) = 0 := by
  have paid : CredAccess.access world late.close doc 7 = 0 := by
    simpa only [review,owner,packet,Activation.enabled_iff.mpr current,if_true] using owner_review
  have scope := (OfferDomain.current (f := late) (s := world)
    (x := owner) (id := doc) rfl current).mpr (.inl paid)
  exact OfferAdmission.claim_iff.mpr ⟨12,rfl,rfl,rfl,fun _ => rfl,
    by simp [owner,packet],by simp [owner,packet,OfferDomain.facts,late],
    fun _ => rfl,scope,rfl,rfl⟩


end XRPL.OfferExample
