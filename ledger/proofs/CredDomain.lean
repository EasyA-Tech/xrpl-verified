import DomainCredentials
import DomainAdmission
import Activation

/-! Permissioned domains on decoded issuer and type pairs.
    Reader facts are supplied by one ledger view. -/
namespace XRPL.CredDomain
open DomainCredentials (Rules Credential makeSorted)

structure Packet where
  account : Nat
  sequence : Nat
  ticket : Option Nat
  domain : Option Nat
  accepted : Rules
  deriving DecidableEq, Repr

structure Row where
  owner : Nat
  sequence : Nat
  accepted : Rules
  page : Nat
  sponsor : Option Nat
  deriving DecidableEq, Repr

structure Facts where
  ownerPresent : Bool
  fixCleanup : Bool
  balance : Int
  reserve : Int
  page : Option Nat
  removed : Bool
  deriving DecidableEq, Repr

structure Result where
  code : Int
  row : Option Row
  delta : Int
  deriving DecidableEq, Repr

def extra (credentials : Bool) : Bool := credentials

def walk (digest : Credential → Nat) (seen : List Nat) : Rules → Int
  | [] => 0
  | c::cs =>
    if c.1.val = 0 then -268
    else if c.2.isEmpty || c.2.length > 64 then -299
    else if digest c ∈ seen then -299
    else walk digest (digest c :: seen) cs

def checkArray (digest : Credential → Nat) (cs : Rules) : Int :=
  if cs.isEmpty then -253
  else if cs.length > 10 then -252
  else walk digest [] cs

def flight (digest : Credential → Nat) (x : Packet) : Int :=
  if checkArray digest x.accepted ≠ 0 then checkArray digest x.accepted
  else if x.domain = some 0 then -299 else 0

def deleteFlight (domain : Nat) : Int := if domain = 0 then -299 else 0

def deleteClaim (account : Nat) (old : Option Row) : Int :=
  match old with
  | none => 140
  | some r => if r.owner ≠ account then 139 else 0

def claim (x : Packet) (ownerPresent : Bool) (issuer : Nat → Bool) (old : Option Row) : Int :=
  if !ownerPresent then -192
  else if x.accepted.any (fun c => !issuer c.1.val) then 133
  else if x.domain.isSome then deleteClaim x.account old else 0

def seq (x : Packet) (fixCleanup : Bool) :=
  if fixCleanup && x.sequence == 0 then x.ticket.getD 0 else x.sequence

def fresh (x : Packet) (f : Facts) (page : Nat) : Row :=
  ⟨x.account,seq x f.fixCleanup,makeSorted x.accepted,page,none⟩

def change (x : Packet) (r : Row) : Row :=
  {r with accepted := makeSorted x.accepted}

def fail (code : Int) (old : Option Row) : Result := ⟨code,old,0⟩

def apply (x : Packet) (old : Option Row) (f : Facts) : Result :=
  if !f.ownerPresent then fail (-192) old
  else if x.domain.isSome then
    match old with
    | none => fail (-192) old
    | some r => ⟨0,some (change x r),0⟩
  else if f.balance < f.reserve then fail 141 old
  else match f.page with
    | none => fail 121 old
    | some p => ⟨0,some (fresh x f p),1⟩

def erase (old : Row) (f : Facts) : Result :=
  if !f.removed then fail (-195) (some old)
  else ⟨0,none,-1⟩

def requirement (c : Credential) : DomainAdmission.Requirement := (c.1.val,c.2.map Fin.val)

def policyRow (r : Row) : DomainAdmission.Domain := ⟨r.owner,r.accepted.map requirement⟩


def execute (digest : Credential → Nat) (x : Packet) (issuer : Nat → Bool)
    (old : Option Row) (f : Facts) : Result :=
  if flight digest x ≠ 0 then fail (flight digest x) old
  else if claim x f.ownerPresent issuer old ≠ 0 then fail (claim x f.ownerPresent issuer old) old
  else apply x old f

def remove (id account : Nat) (old : Option Row) (f : Facts) : Result :=
  if deleteFlight id ≠ 0 then fail (deleteFlight id) old
  else if deleteClaim account old ≠ 0 then fail (deleteClaim account old) old
  else match old with
  | none => fail 140 old
  | some r => erase r f

def Valid (c : Credential) := c.1.val ≠ 0 ∧ c.2 ≠ [] ∧ c.2.length ≤ 64

def Good (digest : Credential → Nat) (cs : Rules) :=
  cs ≠ [] ∧ cs.length ≤ 10 ∧ (cs.map digest).Nodup ∧ ∀ c ∈ cs, Valid c

def Issued (issuer : Nat → Bool) (cs : Rules) := ∀ c ∈ cs, issuer c.1.val = true

def Stored (r : Row) := DomainCredentials.Good r.accepted ∧ ∀ c ∈ r.accepted, Valid c

variable {x : Packet} {cs : Rules} {old : Option Row} {r : Row} {f : Facts}
  {issuer : Nat → Bool} {digest : Credential → Nat} {account id : Nat} {seen : List Nat}

theorem walk_iff : walk digest seen cs = 0 ↔
    (cs.map digest).Nodup ∧ (∀ c ∈ cs, Valid c) ∧ ∀ c ∈ cs, digest c ∉ seen := by
  induction cs generalizing seen with
  | nil => simp [walk]
  | cons c cs ih =>
    have step : walk digest seen (c::cs) = 0 ↔ Valid c ∧ digest c ∉ seen ∧
        walk digest (digest c :: seen) cs = 0 := by
      by_cases i : c.1.val = 0
      · simp [walk,i,Valid]
      by_cases e : c.2 = []
      · simp [walk,i,e,Valid]
      by_cases l : c.2.length > 64
      · simp [walk,i,e,l,Valid,Nat.not_le.mpr l]
      by_cases d : digest c ∈ seen <;> simp [walk,i,e,l,d,Valid,Nat.le_of_not_gt l]
    rw [step,ih,List.map_cons,List.nodup_cons,List.forall_mem_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨v,fresh,nd,all,other⟩
      have ne : digest c ∉ cs.map digest := by
        intro h
        obtain ⟨a,mem,eq⟩ := List.mem_map.mp h
        exact other a mem (List.mem_cons.mpr (.inl eq))
      exact ⟨⟨ne,nd⟩,⟨v,all⟩,fresh,fun a mem h => other a mem (List.mem_cons_of_mem _ h)⟩
    rintro ⟨⟨ne,nd⟩,⟨v,all⟩,fresh,other⟩
    refine ⟨v,fresh,nd,all,?_⟩
    intro a mem h
    rcases List.mem_cons.mp h with eq|hit
    · exact ne (List.mem_map.mpr ⟨a,mem,eq⟩)
    exact other a mem hit

theorem array_iff : checkArray digest cs = 0 ↔ Good digest cs := by
  by_cases e : cs = []
  · simp [checkArray,e,Good]
  by_cases l : cs.length > 10
  · simp [checkArray,e,l,Good,Nat.not_le.mpr l]
  simp [checkArray,walk_iff,Good,e,l,Nat.le_of_not_gt l]

theorem flight_iff : flight digest x = 0 ↔ Good digest x.accepted ∧ x.domain ≠ some 0 := by
  by_cases h : checkArray digest x.accepted = 0 <;> simp [flight,h,←array_iff]

theorem distinct (ok : Good digest cs) : cs.Nodup := by
  have nd := ok.2.2.1
  apply List.Pairwise.imp _ (List.pairwise_map.mp nd)
  intro a b ne same
  exact ne (congrArg digest same)

theorem sorted (ok : Good digest cs) :
    DomainCredentials.Good (makeSorted cs) ∧ (makeSorted cs).Perm cs := by
  refine ⟨DomainCredentials.canonical_good ok.1 ok.2.1 (distinct ok),?_⟩
  rw [DomainCredentials.sorting,if_pos (distinct ok)]
  exact DomainCredentials.perm _

theorem canonical {ds : Rules} (ok : Good digest cs) (p : cs.Perm ds) :
    makeSorted cs = makeSorted ds := by
  rw [DomainCredentials.sorting,DomainCredentials.sorting,if_pos (distinct ok),
    if_pos (p.nodup_iff.mp (distinct ok))]
  exact DomainCredentials.invariant p

theorem deleteFlight_iff : deleteFlight id = 0 ↔ id ≠ 0 := by simp [deleteFlight]

theorem deleteClaim_iff : deleteClaim account old = 0 ↔
    ∃ r, old = some r ∧ r.owner = account := by
  cases old <;> simp [deleteClaim]

theorem claim_iff {ownerPresent : Bool} : claim x ownerPresent issuer old = 0 ↔
    ownerPresent = true ∧ Issued issuer x.accepted ∧
    (x.domain ≠ none → ∃ r, old = some r ∧ r.owner = x.account) := by
  have all : x.accepted.any (fun c => !issuer c.1.val) = false ↔ Issued issuer x.accepted := by
    simp [Issued,List.any_eq_false]
  rw [←all]
  cases ownerPresent <;> cases hd : x.domain <;> cases a : x.accepted.any (fun c => !issuer c.1.val) <;>
    simp [claim,hd,a,←deleteClaim_iff]

theorem seq_no_fix (x : Packet) : seq x false = x.sequence := by simp [seq]

theorem seq_ticket {n : Nat} (z : x.sequence = 0) (tk : x.ticket = some n) :
    seq x true = n ∧ seq x false = 0 := by simp [seq,z,tk]

theorem seq_normal (x : Packet) (h : x.sequence ≠ 0 ∨ x.ticket = none) (fix : Bool) :
    seq x fix = x.sequence := by
  rcases h with nz|abs
  · simp [seq,nz]
  by_cases z : x.sequence = 0 <;> simp [seq,abs,z]


theorem create_iff (new : x.domain = none) :
    (execute digest x issuer old f).code = 0 ↔
      Good digest x.accepted ∧ f.ownerPresent = true ∧ Issued issuer x.accepted ∧
      f.reserve ≤ f.balance ∧ f.page ≠ none := by
  by_cases hf : flight digest x = 0
  · have good := (flight_iff.mp hf).1
    by_cases hc : claim x f.ownerPresent issuer old = 0
    · obtain ⟨hp,i,_⟩ := claim_iff.mp hc
      rw [execute,if_neg (not_not_intro hf),if_neg (not_not_intro hc)]
      cases e : f.page <;> by_cases bal : f.balance < f.reserve <;>
        simp [execute,hf,hc,apply,fail,hp,new,e,bal,good,i] <;> omega
    have bad := mt claim_iff.mpr hc
    simp [new] at bad
    simp [execute,hf,hc,fail,good]
    exact fun hp i => (bad hp i).elim
  have bad := mt flight_iff.mpr hf
  simp [new] at bad
  simp [execute,hf,fail,bad]

theorem update_iff (existsID : x.domain ≠ none) :
    (execute digest x issuer old f).code = 0 ↔
      Good digest x.accepted ∧ x.domain ≠ some 0 ∧ f.ownerPresent = true ∧
      Issued issuer x.accepted ∧ ∃ r, old = some r ∧ r.owner = x.account := by
  by_cases hf : flight digest x = 0
  · obtain ⟨good,nz⟩ := flight_iff.mp hf
    by_cases hc : claim x f.ownerPresent issuer old = 0
    · obtain ⟨hp,i,owns⟩ := claim_iff.mp hc
      obtain ⟨r,rfl,account⟩ := owns existsID
      rw [execute,if_neg (not_not_intro hf),if_neg (not_not_intro hc)]
      simp [apply,hp,Option.isSome_iff_ne_none.mpr existsID,good,nz,i,account]
    have bad := mt claim_iff.mpr hc
    simp [existsID] at bad
    simp [execute,hf,hc,fail,good,nz]
    exact bad
  have bad := mt flight_iff.mpr hf
  simp [execute,hf,fail]
  intro h n
  exact (bad ⟨h,n⟩).elim

theorem success (h : (execute digest x issuer old f).code = 0) :
    flight digest x = 0 ∧ claim x f.ownerPresent issuer old = 0 ∧
    execute digest x issuer old f = apply x old f := by
  unfold execute at *
  split at h
  · rename_i bad; exact (bad h).elim
  split at h
  · rename_i bad; exact (bad h).elim
  simp_all

theorem created (h : (execute digest x issuer old f).code = 0) (new : x.domain = none) :
    ∃ page, f.page = some page ∧
      execute digest x issuer old f = ⟨0,some (fresh x f page),1⟩ := by
  obtain ⟨_,hp,_,bal,page⟩ := (create_iff new).mp h
  obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr page)
  exact ⟨p,e,by simp [(success h).2.2,apply,new,hp,e,Int.not_lt.mpr bal]⟩

theorem updated (h : (execute digest x issuer old f).code = 0) (existsID : x.domain ≠ none) :
    ∃ r, old = some r ∧ r.owner = x.account ∧
      execute digest x issuer old f = ⟨0,some (change x r),0⟩ := by
  obtain ⟨_,_,hp,_,r,e,owns⟩ := (update_iff existsID).mp h
  exact ⟨r,e,owns,by rw [(success h).2.2]; simp [apply,e,hp,Option.isSome_iff_ne_none.mpr existsID]⟩


theorem apply_rollback (h : (apply x old f).code ≠ 0) :
    (apply x old f).row = old ∧ (apply x old f).delta = 0 := by
  unfold apply at *
  split
  · exact ⟨rfl,rfl⟩
  split
  · cases old <;> simp_all [fail]
  split
  · exact ⟨rfl,rfl⟩
  cases hp : f.page <;> simp_all [fail]

theorem failed (h : (execute digest x issuer old f).code ≠ 0) :
    (execute digest x issuer old f).row = old ∧ (execute digest x issuer old f).delta = 0 := by
  unfold execute at *
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  apply apply_rollback
  simp_all

theorem remove_iff : (remove id account old f).code = 0 ↔
    id ≠ 0 ∧ (∃ r, old = some r ∧ r.owner = account) ∧ f.removed = true := by
  by_cases hf : deleteFlight id = 0
  · have nz := deleteFlight_iff.mp hf
    by_cases hc : deleteClaim account old = 0
    · obtain ⟨r,rfl,owns⟩ := deleteClaim_iff.mp hc
      cases e : f.removed <;> simp [remove,hf,hc,erase,fail,e,nz,owns]
    simp [remove,hf,hc,fail,←deleteClaim_iff]
  simp [remove,hf,fail,←deleteFlight_iff]

theorem removed (h : (remove id account old f).code = 0) :
    remove id account old f = ⟨0,none,-1⟩ := by
  obtain ⟨nz,own,gone⟩ := remove_iff.mp h
  have hc := deleteClaim_iff.mpr own
  obtain ⟨r,rfl,_⟩ := own
  simp [remove,deleteFlight_iff.mpr nz,hc,erase,gone]

theorem remove_failed (h : (remove id account old f).code ≠ 0) :
    (remove id account old f).row = old ∧ (remove id account old f).delta = 0 := by
  unfold remove at *
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  cases old <;> cases hv : f.removed <;> simp_all [erase,fail]

theorem installed (h : (execute digest x issuer old f).code = 0) :
    ∃ r, (execute digest x issuer old f).row = some r ∧ r.owner = x.account ∧
      r.accepted = makeSorted x.accepted ∧ Stored r ∧ Issued issuer r.accepted ∧
      r.accepted.Perm x.accepted := by
  obtain ⟨hf,hc,_⟩ := success h
  have valid := (flight_iff.mp hf).1
  obtain ⟨_,iss,_⟩ := claim_iff.mp hc
  obtain ⟨ok,p⟩ := sorted valid
  have all : ∀ c ∈ makeSorted x.accepted, Valid c :=
    fun c mem => valid.2.2.2 c (p.mem_iff.mp mem)
  have exist : Issued issuer (makeSorted x.accepted) :=
    fun c mem => iss c (p.mem_iff.mp mem)
  by_cases new : x.domain = none
  · obtain ⟨page,_,e⟩ := created h new
    rw [e]
    exact ⟨fresh x f page,rfl,rfl,rfl,⟨ok,all⟩,exist,p⟩
  obtain ⟨r,_,owner,e⟩ := updated h new
  rw [e]
  exact ⟨change x r,rfl,owner,rfl,⟨ok,all⟩,exist,p⟩

theorem unchanged (h : (execute digest x issuer (some r) f).code = 0) (existing : x.domain ≠ none) :
    (execute digest x issuer (some r) f).row = some {r with accepted := makeSorted x.accepted} ∧
    (execute digest x issuer (some r) f).delta = 0 := by
  obtain ⟨q,e,_,out⟩ := updated h existing
  cases Option.some.inj e
  rw [out]
  exact ⟨rfl,rfl⟩

open AmendmentTable (featureCredentials featurePermissionedDomains fixCleanup3_1_3)

def setGate (rules : Activation.Rules) : Bool :=
  Activation.enabled rules featurePermissionedDomains.id &&
    extra (Activation.enabled rules featureCredentials.id)

def deleteGate (rules : Activation.Rules) : Bool :=
  Activation.enabled rules featurePermissionedDomains.id

theorem registry :
    Activation.gate 62 = some featurePermissionedDomains.id ∧
    Activation.gate 63 = some featurePermissionedDomains.id := by decide

theorem gates (rules : Activation.Rules) :
    Activation.typeGate rules 62 = some (deleteGate rules) ∧
    Activation.typeGate rules 63 = some (deleteGate rules) ∧
    (setGate rules = true ↔ Activation.Active rules featurePermissionedDomains.id ∧
      Activation.Active rules featureCredentials.id) := by
  have nz : featurePermissionedDomains.id ≠ 0 := by decide
  simp [Activation.typeGate,registry.1,registry.2,nz,deleteGate,setGate,extra,Activation.enabled_iff]

end XRPL.CredDomain
