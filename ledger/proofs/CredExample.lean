import CredCleanup
import CredDispatch

/-! A typed fixture for exercising a credential at one key. Signature validity,
    directory pages and invariant observations are supplied facts. -/
namespace XRPL.CredExample
open CredActions
open AmendmentTable (featureCredentials fixInvalidTxFlags fixCleanup3_3_0)

def rules : Activation.Rules :=
  ⟨[],[featureCredentials.id,fixInvalidTxFlags.id,fixCleanup3_3_0.id]⟩

def request : GateDispatch.Request := {
  tx := {
    fee := some 10,
    sig := {key := some (0xed :: List.replicate 32 7), signature := some (List.replicate 64 9)}}
  sequence := 12, previous := false, network := 0, dry := false, proposal := false, parent := false}

def route : CredCleanup.Route :=
  let pass := InvariantDispatch.standard 5
  let reset : InvariantFallback.Reset := ⟨0,10,pass⟩
  {fee := 10, changes := 5, failHard := false, retry := false, reset := reset
   config := ⟨pass,reset,reset,false,false,false,false⟩}

def facts : Facts := {close := 1000,fix33 := true}

def create : Packet := ⟨84,[65],.create 42 none (some 1010)⟩
def accept : Packet := ⟨42,[65],.accept 84⟩
def delete : Packet := ⟨42,[65],.delete none (some 84)⟩
def third : Packet := ⟨21,[65],.delete (some 42) (some 84)⟩
def pending : Row := ⟨42,84,[65],none,some 1010,false,0,some 0,none⟩
def accepted : Row := {pending with accepted := true}
def index : Key := (42,84,[65])

theorem ordinary : CredCleanup.Ordinary route := by
  simp [CredCleanup.Ordinary,route,InvariantDispatch.Correct,InvariantDispatch.standard]

theorem configured : CredDispatch.facts rules facts = facts := by decide

theorem keys : key create = index ∧ key accept = index ∧ key delete = index ∧
    key third = index ∧ pending.key = index ∧ accepted.key = index := by decide

theorem run_create : CredDispatch.run rules request .valid create = 0 := by decide
theorem run_accept : CredDispatch.run rules request .valid accept = 0 := by decide
theorem run_delete : CredDispatch.run rules request .valid delete = 0 := by decide
theorem run_third : CredDispatch.run rules request .valid third = 0 := by decide

theorem created :
    execute create none facts = ⟨0,some pending,none,some (84,none)⟩ := by decide

theorem transferred :
    execute accept (some pending) facts =
      ⟨0,some accepted,some (84,none),some (42,none)⟩ := by decide

theorem deleted :
    execute delete (some accepted) facts = ⟨0,none,some (42,none),none⟩ := by decide

theorem delete_boundary :
    execute third (some accepted) {facts with close := 1010} = stop 139 (some accepted) ∧
    execute third (some accepted) {facts with close := 1011} = ⟨0,none,some (42,none),none⟩ := by decide

theorem accept_boundary :
    (execute accept (some pending) {facts with close := 1010}).code = 0 ∧
    execute accept (some pending) {facts with close := 1011} = ⟨148,none,some (84,none),none⟩ ∧
    execute accept (some pending) {facts with close := 1011,reserve := 141} =
      stop 141 (some pending) := by decide

theorem cleanup :
    CredCleanup.post (some pending) (execute accept (some pending) {facts with close := 1011})
      facts route = .posted ⟨148,none,some (84,none),none⟩ := by
  exact CredCleanup.expiry_post ordinary (i := 84) rfl (by decide)
    ⟨rfl,rfl,rfl,rfl⟩ rfl (by decide) (by decide) (by decide)


end XRPL.CredExample
