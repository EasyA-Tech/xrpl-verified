import CredDomain
import CredActions
import TicketBook

/-! Owner and sponsor contributions for creation, replacement and deletion.
    A newly derived key must be vacant. An explicit ID is a lookup. -/
namespace XRPL.CredDomainOwners
open CredDomain
open AccountCreation (Account)
open CredActions (UnitOwner amount)

def units (old : Option Row) : Option UnitOwner := old.map (fun r => (r.owner,r.sponsor))

def move (p : UnitOwner → Bool) (old : Option Row) (res : Result) : Int :=
  if res.delta = 1 then amount p (units res.row)
  else if res.delta = -1 then -amount p (units old)
  else 0

def adjust (old : Option Row) (res : Result) (id : Nat) (a : Account) :=
  match old,res.row with
  | none,some r => if id = r.owner then KeyManagement.adjust a false 1 else a
  | some r,none => TicketBook.release a id r.owner r.sponsor 1
  | _,_ => a

def fromAccount (view : AccountCreation.View) (a : Account) (f : Facts) : Facts :=
  {f with ownerPresent := true,balance := a.row.balance,reserve := KeyManagement.reserve view a}

variable {x : Packet} {old : Option Row} {f : Facts} {r : Row}
  {issuer : Nat → Bool} {digest : DomainCredentials.Credential → Nat} {account id : Nat}

theorem reserve_iff (new : x.domain = none)
    (view : AccountCreation.View) (a : Account) (f : Facts) :
    (execute digest x issuer none (fromAccount view a f)).code = 0 ↔
    Good digest x.accepted ∧ Issued issuer x.accepted ∧
      KeyManagement.reserve view a ≤ a.row.balance ∧ f.page ≠ none := by
  simp [create_iff new,fromAccount]

theorem reserve_plain (v : AccountCreation.View) (a : Account)
    (off : v.enabled = false) (room : a.row.owners + 1 < 2^32) :
    KeyManagement.reserve v a =
      (v.fees.baseReserve + v.fees.ownerIncrement * (a.row.owners + 1) : Nat) := by
  simp [KeyManagement.reserve,KeyManagement.nextOwners,off,Nat.mod_eq_of_lt room]

theorem reserve_sponsored (v : AccountCreation.View) (a : Account) (on : v.enabled = true)
    (lo : -(2^31) ≤ 1 - (a.sponsoredOwners : Int) + a.sponsoringOwners)
    (hi : 1 - (a.sponsoredOwners : Int) + a.sponsoringOwners ≤ 2^31-1) :
    KeyManagement.reserve v a =
      (v.fees.baseReserve * AccountCreation.accounts a + v.fees.ownerIncrement *
        AccountCreation.confined a.row.owners
          (1 - (a.sponsoredOwners : Int) + a.sponsoringOwners) : Nat) := by
  have h : min (2^31-1 : Int) (max (-(2^31)) (1 - (a.sponsoredOwners : Int) + a.sponsoringOwners)) =
      1 - (a.sponsoredOwners : Int) + a.sponsoringOwners := by omega
  simp only [KeyManagement.reserve,KeyManagement.nextOwners,on,if_true,h]

theorem set_projection (empty : x.domain = none → old = none) (p : UnitOwner → Bool) :
    amount p (units (execute digest x issuer old f).row) =
    amount p (units old) + move p old (execute digest x issuer old f) := by
  by_cases ok : (execute digest x issuer old f).code = 0
  · by_cases new : x.domain = none
    · obtain ⟨_,_,eq⟩ := created ok new
      rw [eq,empty new]
      simp [move,units,amount]
    obtain ⟨r,prev,_,eq⟩ := updated ok new
    rw [eq,prev]
    simp [move,units,change]
  obtain ⟨eq,z⟩ := failed ok
  simp [move,eq,z]

theorem delete_projection (p : UnitOwner → Bool) :
    amount p (units (remove id account old f).row) =
    amount p (units old) + move p old (remove id account old f) := by
  by_cases ok : (remove id account old f).code = 0
  · rw [removed ok]
    simp [move,units,amount]
    omega
  obtain ⟨eq,z⟩ := remove_failed ok
  simp [move,eq,z]

theorem set_delta (empty : x.domain = none → old = none) (a : Nat) :
    move (fun u => u.1 == a) old (execute digest x issuer old f) =
      if a = x.account then (execute digest x issuer old f).delta else 0 := by
  by_cases ok : (execute digest x issuer old f).code = 0
  · by_cases new : x.domain = none
    · obtain ⟨_,_,eq⟩ := created ok new
      rw [eq,empty new]
      by_cases same : a = x.account
      · simp [move,units,amount,fresh,same]
      simp [move,units,amount,fresh,same,Ne.symm same]
    obtain ⟨_,_,_,eq⟩ := updated ok new
    simp [eq,move]
  obtain ⟨_,z⟩ := failed ok
  simp [move,z]

theorem delete_delta (a : Nat) :
    move (fun u => u.1 == a) old (remove id account old f) =
      if a = account then (remove id account old f).delta else 0 := by
  by_cases ok : (remove id account old f).code = 0
  · obtain ⟨_,⟨r,e,owns⟩,_⟩ := remove_iff.mp ok
    rw [removed ok,e]
    by_cases eq : a = account
    · simp [move,units,amount,owns,eq]
    simp [move,units,amount,owns,eq,Ne.symm eq]
  obtain ⟨_,z⟩ := remove_failed ok
  simp [move,z]

theorem create_owner (ok : (execute digest x issuer none f).code = 0)
    (new : x.domain = none) (a : Account) (room : a.row.owners < AccountCreation.maxCount) :
    let after := adjust none (execute digest x issuer none f) x.account a
    after.row.owners = a.row.owners + 1 ∧ after.row.balance = a.row.balance ∧
    after.sponsoredOwners = a.sponsoredOwners ∧ after.sponsoringOwners = a.sponsoringOwners := by
  obtain ⟨_,_,eq⟩ := created ok new
  rw [eq]
  simp [adjust,fresh,KeyManagement.adjust,KeyManagement.move]
  omega

theorem update_owner (ok : (execute digest x issuer (some r) f).code = 0)
    (prior : x.domain ≠ none) (a : Account) (id : Nat) :
    adjust (some r) (execute digest x issuer (some r) f) id a = a := by
  unfold adjust
  rw [(unchanged ok prior).1]

theorem release_owner (ok : (remove id account (some r) f).code = 0) (a : Account)
    (positive : 0 < a.row.owners) (cap : a.row.owners ≤ AccountCreation.maxCount) :
    let after := adjust (some r) (remove id account (some r) f) account a
    after.row.owners + 1 = a.row.owners ∧ after.row.balance = a.row.balance ∧
    after.sponsoredOwners =
      (if r.sponsor.isSome then KeyManagement.move a.sponsoredOwners (-1) else a.sponsoredOwners) := by
  obtain ⟨_,⟨q,h,owns⟩,_⟩ := remove_iff.mp ok
  cases Option.some.inj h
  rw [removed ok]
  obtain ⟨balance,_,_⟩ := TicketBook.credit_free a account r.owner 1 r.sponsor
  obtain ⟨count,sponsored,_⟩ := TicketBook.release_counters a account r.owner 1 r.sponsor
  simp only [adjust,count,sponsored,balance]
  simp [KeyManagement.move,owns]
  omega

theorem release_sponsor (ok : (remove id account (some r) f).code = 0)
    (a : Account) (payer : Nat) :
    (adjust (some r) (remove id account (some r) f) payer a).sponsoringOwners =
      if r.sponsor = some payer then KeyManagement.move a.sponsoringOwners (-1)
      else a.sponsoringOwners := by
  rw [removed ok]
  exact (TicketBook.release_counters a payer r.owner 1 r.sponsor).2.2

end XRPL.CredDomainOwners
