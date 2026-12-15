import CredDomain
import CredActions

/-! Domain membership on the actual accepted credential list and a typed
    credential map. The successful set creates the association by sorting
    the request. A replacement discards the previous membership criteria. -/
namespace XRPL.CredDomainPolicy
open CredDomain
open DomainCredentials (Credential)
open DomainAdmission (applyCode applyPair)

abbrev Store := CredActions.Key → Option CredActions.Row

def view (records : Store) (close : Nat) (row : Option Row) : DomainAdmission.View :=
  ⟨CredActions.time close,row.map policyRow,
    fun a k => (records (a,k.1,k.2)).map CredActions.asPolicy⟩

def key (a : Nat) (c : Credential) : CredActions.Key := (a,c.1.val,c.2.map Fin.val)

def Consistent (records : Store) :=
  ∀ k, CredActions.AtKey k (records k)

def Width (records : Store) :=
  ∀ k r, records k = some r → ∀ t, r.expiry = some t → t < 2^32

def Accepted (records : Store) (close a : Nat) (c : Credential) :=
  ∃ r, records (key a c) = some r ∧ r.accepted = true ∧
    ∀ t, r.expiry = some t → close ≤ t

def Allowed (records : Store) (close a owner : Nat) (cs : DomainCredentials.Rules) :=
  owner = a ∨ ∃ c ∈ cs, Accepted records close a c

variable {x : Packet} {old : Option Row} {f : Facts}
  {issuer : Nat → Bool} {digest : Credential → Nat} {account id : Nat}
  {records : Store} {a b close : Nat} {c : Credential} {r : Row} {v : CredActions.Row}

theorem membership_key (keyed : Consistent records) (found : records (key a c) = some v) :
    v.subject = a ∧ v.issuer = c.1.val ∧ v.kind = c.2.map Fin.val := by
  have same := (keyed (key a c) v found).1
  simpa [CredActions.Row.key,key] using same

theorem witness (keyed : Consistent records) (ok : Accepted records close a c) :
    ∃ r, records (key a c) = some r ∧ r.subject = a ∧ r.issuer = c.1.val ∧
      r.kind = c.2.map Fin.val ∧ r.accepted = true ∧ CredActions.owner r = a ∧
      (∀ t, r.expiry = some t → close ≤ t) := by
  obtain ⟨row,mem,yes,good⟩ := ok
  obtain ⟨subject,who,kind⟩ := membership_key keyed mem
  exact ⟨row,mem,subject,who,kind,yes,by simp [CredActions.owner,yes,subject],good⟩

theorem live_iff (now : close < 2^32) (width : Width records) :
    (∃ cred, (view records close old).read a (requirement c) = some cred ∧
      DomainAdmission.live (view records close old).now cred = true) ↔
    Accepted records close a c := by
  change (∃ cred, (records (key a c)).map CredActions.asPolicy = some cred ∧
      DomainAdmission.live (CredActions.time close) cred = true) ↔ _
  cases found : records (key a c) with
  | none => simp [Accepted,found]
  | some row =>
    have exp := CredActions.policy_expiry now (width _ _ found)
    simp [Accepted,found,DomainAdmission.live,exp,CredActions.live_iff]
    simp [CredActions.asPolicy,and_comm]

theorem member (now : close < 2^32) (width : Width records) :
    DomainAdmission.Member (view records close (some r)) a ↔
    Allowed records close a r.owner r.accepted := by
  have some_row : (view records close (some r)).domain = some (policyRow r) := rfl
  simp only [DomainAdmission.Member,some_row,Option.some.injEq,exists_eq_left']
  change (r.owner = a ∨ ∃ k ∈ r.accepted.map requirement, ∃ cred,
    (view records close (some r)).read a k = some cred ∧
    DomainAdmission.live (view records close (some r)).now cred = true) ↔ _
  rw [Allowed]
  apply or_congr_right
  constructor
  · rintro ⟨k,mem,ok⟩
    obtain ⟨item,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨item,hit,(live_iff now width).mp ok⟩
  rintro ⟨item,hit,ok⟩
  exact ⟨requirement item,List.mem_map_of_mem hit,(live_iff now width).mpr ok⟩

theorem apply_iff (now : close < 2^32) (width : Width records) :
    applyCode (view records close (some r)) a = 0 ↔
    Allowed records close a r.owner r.accepted :=
  DomainAdmission.exact_member.trans (member now width)

theorem installed_rule (now : close < 2^32) (width : Width records)
    (success : (execute digest x issuer old f).code = 0) :
    applyCode (view records close (execute digest x issuer old f).row) a = 0 ↔
      Allowed records close a x.account x.accepted := by
  obtain ⟨row,eq,owner,_,_,_,p⟩ := installed success
  rw [eq,apply_iff now width,owner]
  simp only [Allowed,p.mem_iff]

theorem pair_rule (now : close < 2^32) (width : Width records)
    (success : (execute digest x issuer old f).code = 0) :
    applyPair (view records close (execute digest x issuer old f).row) a b = 0 ↔
      Allowed records close a x.account x.accepted ∧
      Allowed records close b x.account x.accepted := by
  rw [DomainAdmission.apply_pair,←DomainAdmission.exact_member,←DomainAdmission.exact_member,
    installed_rule now width success,installed_rule now width success]

theorem after_delete (success : (remove id account old f).code = 0)
    (records : Store) (a close : Nat) :
    applyCode (view records close (remove id account old f).row) a = 144 ∧
    DomainAdmission.current (view records close (remove id account old f).row) a = false := by
  rw [removed success]
  exact ⟨rfl,rfl⟩

def transition (records : Store) (request : CredActions.Packet) (facts : CredActions.Facts) : Store :=
  fun k => if k = CredActions.key request then
    (CredActions.execute request (records k) facts).row else records k

theorem consistent_after (ok : Consistent records) (request : CredActions.Packet)
    (facts : CredActions.Facts) : Consistent (transition records request facts) := by
  intro k
  unfold transition
  split
  · rename_i eq
    rw [eq]
    exact CredActions.preserves (ok _)
  exact ok _

end XRPL.CredDomainPolicy
