import ApplyPaymentFlight
import ApplyPaymentDomain

/-! Payment preclaim. Open ledgers and inner batch transactions use
    distinct errors for excessive paths and partial account creation. -/
namespace XRPL.ApplyPaymentClaim
open ApplyPayment
open Activation (Rules enabled Active)
open AmendmentTable
open CredentialPolicy (IDs)
open DomainAdmission (View)
open CommonFlight (first first_iff)

structure Inputs where
  existsDst : Bool := true
  base : Int := 0
  isOpen : Bool := false
  parent : Bool := false
  tagRequired : Bool := false
  tag : Bool := false
  credentials : CredentialPolicy.Id → Option CredentialPolicy.Row := fun _ => none
  domain : View := ⟨0,none,fun _ _ => none⟩

def strict (r : Rules) (f : Inputs) := f.parent && enabled r featureBatchV1_1.id

def opening (r : Rules) (x : Packet) (f : Inputs) : Int :=
  if !f.existsDst then
    if !x.amount.asset.native then 124 else
    if partialAllowed x && f.isOpen then -393 else
    if partialAllowed x && strict r f then -177 else
    if drops x < f.base && !sponsor x then 125 else 0
  else if sponsor x then 200 else
    if f.tagRequired && !f.tag then 143 else 0

def pathLimit (x : Packet) :=
  let paths := x.paths.getD []
  (x.paths.isSome || x.sendMax.isSome || !x.amount.asset.native) &&
    (paths.length > 6 || paths.any fun path => path.length > 8)

def paths (r : Rules) (x : Packet) (f : Inputs) : Int :=
  if !pathLimit x then 0 else
  if f.isOpen then -397 else if strict r f then -176 else 0

def credential (r : Rules) (x : Packet) (ids : IDs) (f : Inputs) :=
  CredentialPolicy.valid (enabled r fixCleanup3_4_0.id) x.account f.credentials ids

def accepted (owner a : Nat) (code : Int) := owner == a || code == 0 || code == 148

def domainCheck (r : Rules) (x : Packet) (owner : Option Nat) (senderErr destinationErr : Int)
    (senderIn destinationIn : Bool) : Int :=
  if x.domain.isNone then 0 else
  if enabled r fixCleanup3_4_0.id then
    match owner with
    | none => 139
    | some a =>
      if !accepted a x.account senderErr then 139 else
      if !accepted a x.destination destinationErr then 139 else 0
  else if senderIn && destinationIn then 0 else 139

def observed (r : Rules) (x : Packet) (f : Inputs) (credentialCode : Int) (owner : Option Nat)
    (senderErr destinationErr : Int) (senderIn destinationIn : Bool) :=
  first [opening r x f, paths r x f, credentialCode,
    domainCheck r x owner senderErr destinationErr senderIn destinationIn]

def legacy (r : Rules) (x : Packet) (v : View) (a : Nat) :=
  DomainAdmission.legacy v a (enabled r fixCleanup3_2_0.id) (x.domain == some 0)

def domain (r : Rules) (x : Packet) (v : View) :=
  domainCheck r x (v.domain.map DomainAdmission.Domain.owner)
    (DomainAdmission.domainCode v x.account) (DomainAdmission.domainCode v x.destination)
    (legacy r x v x.account) (legacy r x v x.destination)

def claim (r : Rules) (x : Packet) (ids : IDs) (f : Inputs) :=
  first [opening r x f,paths r x f,credential r x ids f,domain r x f.domain]

variable {r : Rules} {x : Packet} {f : Inputs} {ids : IDs} {v : View}

theorem assembled (r : Rules) (x : Packet) (ids : IDs) (f : Inputs) :
    claim r x ids f = observed r x f (credential r x ids f)
      (f.domain.domain.map DomainAdmission.Domain.owner)
      (DomainAdmission.domainCode f.domain x.account)
      (DomainAdmission.domainCode f.domain x.destination)
      (legacy r x f.domain x.account) (legacy r x f.domain x.destination) := rfl

theorem claim_iff : claim r x ids f = 0 ↔ opening r x f = 0 ∧ paths r x f = 0 ∧
    credential r x ids f = 0 ∧ domain r x f.domain = 0 := by
  simp [claim,first_iff]

theorem account (old : f.existsDst = true) :
    opening r x f = 0 ↔ sponsor x = false ∧ (f.tagRequired = true → f.tag = true) := by
  simp [opening,old,CommonStages.ite_eq_iff]

theorem new (missing : f.existsDst = false) :
    opening r x f = 0 ↔ x.amount.asset.native = true ∧
      (partialAllowed x = true → f.isOpen = false ∧ strict r f = false) ∧
      (sponsor x = false → f.base ≤ drops x) := by
  cases p : partialAllowed x <;> cases s : sponsor x <;>
    simp [opening,missing,p,s,CommonStages.ite_eq_iff,and_assoc]

theorem sponsorship (yes : sponsor x = true)
    (pass : ApplyPaymentFlight.flight r x ids = 0) :
    opening r x f = 0 ↔ f.existsDst = false := by
  obtain ⟨_,direct,part,_⟩ := ApplyPaymentFlight.creation pass yes
  cases old : f.existsDst
  · simp [new old,yes,part,(ApplyPaymentRoute.native.mp direct).1]
  simp [account old,yes]

theorem length : pathLimit x = false ↔
    (x.paths.getD []).length ≤ 6 ∧ ∀ p ∈ x.paths.getD [], p.length ≤ 8 := by
  cases h : x.paths <;> simp [pathLimit,h]

theorem capped : paths r x f = 0 ↔
    (f.isOpen = true ∨ strict r f = true →
      (x.paths.getD []).length ≤ 6 ∧ ∀ p ∈ x.paths.getD [], p.length ≤ 8) := by
  rw [← length]
  cases h : pathLimit x <;> simp [paths,h,CommonStages.ite_eq_iff]

theorem deferred (req : required r x = true) :
    domain r x v = 0 ↔ DomainAdmission.current v x.account = true ∧
      DomainAdmission.current v x.destination = true := by
  obtain ⟨id,yes⟩ := Bool.and_eq_true_iff.mp req
  obtain ⟨_,d⟩ := Option.isSome_iff_exists.mp id
  cases h : v.domain <;>
    simp [domain,domainCheck,d,yes,DomainAdmission.current,h,accepted,
      CommonStages.ite_eq_iff,or_assoc]
  omega

theorem unscoped (h : x.domain = none) : domain r x v = 0 := by
  simp [domain,domainCheck,h]

theorem old (present : x.domain.isSome = true)
    (off : enabled r fixCleanup3_4_0.id = false) :
    domain r x v = 0 ↔ legacy r x v x.account = true ∧ legacy r x v x.destination = true := by
  obtain ⟨_,d⟩ := Option.isSome_iff_exists.mp present
  simp [domain,domainCheck,d,off,CommonStages.ite_eq_iff]

theorem proceed (ok : claim r x ids f = 0) (facts : Facts) :
    let code := (clean r x (ApplyPaymentDomain.observe x facts f.domain)).1
    code = 0 ∨ code = 148 := by
  cases req : required r x
  · simp [ApplyPaymentPrefix.skipped req]
  obtain ⟨a,b⟩ := (deferred req).mp (claim_iff.mp ok).2.2.2
  exact ApplyPaymentDomain.deferred req a b

end XRPL.ApplyPaymentClaim
