import CredDomainDispatch
import CredDomainJournal
import CredDomainPolicy

/-! A ticket-keyed lifecycle with a synthetic rule snapshot. Domain IDs
    remain symbolic to avoid assumptions about the output of SHA-512Half. -/
namespace XRPL.CredDomainExamples
open CredDomain CredDomainBook
open AmendmentTable (featureCredentials featurePermissionedDomains fixCleanup3_1_3)

def rules : Activation.Rules :=
  ⟨[featureCredentials.id,featurePermissionedDomains.id,fixCleanup3_1_3.id],[]⟩

def funds : Facts := ⟨true,true,150,150,some 4,true⟩
def empty : Facts := ⟨true,true,0,150,none,true⟩
def a : DomainCredentials.Credential := (2,[1,2])
def b : DomainCredentials.Credential := (3,[7])
def start : Packet := ⟨7,0,some 19,none,[a]⟩
def modify (who id : Nat) : Packet := ⟨who,23,none,some id,[b]⟩

def launch : Event := ⟨.set start (fun _ => true),rules,funds,true⟩

def replace (who id : Nat) : Event :=
  ⟨.set (modify who id) (fun _ => true),rules,empty,true⟩

def erase (id : Nat) : Event := ⟨.erase id 7,rules,empty,true⟩
def before : Row := ⟨7,19,[a],4,none⟩
def after : Row := ⟨7,19,[b],4,none⟩

theorem single (c : DomainCredentials.Credential) :
    DomainCredentials.makeSorted [c] = [c] :=
  DomainCredentials.sorted_identity (by simp)

theorem first : retained initial launch = true ∧
    (step initial launch).rows (target launch) = some before := by
  have pass : retained initial launch = true := by decide
  refine ⟨pass,?_⟩
  rw [(selected pass).1]
  change some (fresh start (observed launch) 4) = some before
  simp [fresh,start,single,before]
  rfl

variable {s : State} {id : Nat}

theorem wrong_account (existing : s.rows id = some before) (nz : id ≠ 0) :
    step s (replace 9 id) = s := by
  have off : claim (modify 9 id) true (fun _ => true) (some before) = 139 := rfl
  have code : (result s (replace 9 id)).code = 139 := by
    change (execute CredDomainKeys.digest (modify 9 id) _ (s.rows id) empty).code = 139
    rw [existing]
    have hf : flight CredDomainKeys.digest (modify 9 id) = 0 := by
      rw [flight_iff]
      exact ⟨by simp [Good,modify,Valid,b]; decide,by simp [modify,nz]⟩
    rw [execute,if_neg (not_not_intro hf)]
    rw [if_pos (by change claim (modify 9 id) true (fun _ => true) (some before) ≠ 0; rw [off]; decide)]
    exact off
  simp [step,retained,code]

theorem replaced (existing : s.rows id = some before) (nz : id ≠ 0) :
    (step s (replace 7 id)).rows id = some after := by
  have old : (modify 7 id).domain ≠ none := by simp [modify]
  have pass : (execute CredDomainKeys.digest (modify 7 id) (fun _ => true)
      (some before) empty).code = 0 := by
    rw [update_iff old]
    refine ⟨by simp [Good,modify,Valid,b]; decide,by simp [modify,nz],rfl,fun _ _ => rfl,before,rfl,rfl⟩
  have hit : retained s (replace 7 id) = true := by
    rw [retained_iff]
    refine ⟨rfl,?_,?_⟩
    · change (setGate rules && (true || (s.rows id).isNone)) = true
      simp; decide
    change (execute CredDomainKeys.digest (modify 7 id) (fun _ => true) (s.rows id) empty).code = 0
    rwa [existing]
  have effect := (selected hit).1
  change (step s (replace 7 id)).rows id =
    (execute CredDomainKeys.digest (modify 7 id) (fun _ => true) (s.rows id) empty).row at effect
  rw [effect,existing,(unchanged pass old).1]
  simp [modify,before,after,single]

theorem gone (existing : s.rows id = some after) (nz : id ≠ 0) :
    (step s (erase id)).rows id = none := by
  have pass : (remove id 7 (s.rows id) empty).code = 0 :=
    remove_iff.mpr ⟨nz,⟨after,existing,rfl⟩,rfl⟩
  have yes : retained s (erase id) = true :=
    retained_iff.mpr ⟨rfl,by change deleteGate rules = true; decide,pass⟩
  exact (selected yes).1.trans (congrArg Result.row (removed pass))

def events (k : Nat) := [launch,replace 9 k,replace 7 k,erase k]

theorem lifecycle (derived : id = target launch) (nz : id ≠ 0) :
    (run initial (events id)).rows id = none ∧
      ∀ p, tally p id initial (events id) = 0 := by
  have installed : (step initial launch).rows id = some before := by rw [derived]; exact first.2
  have final : (run initial (events id)).rows id = none := by
    change (step (step (step (step initial launch) (replace 9 id)) (replace 7 id)) (erase id)).rows id = none
    rw [wrong_account installed nz]
    exact gone (replaced installed nz) nz
  exact ⟨final,fun p => by rw [from_empty,final]; rfl⟩

end XRPL.CredDomainExamples
