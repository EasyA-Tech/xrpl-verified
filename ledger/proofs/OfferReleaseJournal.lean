import OfferRelease
import InvariantSponsor

/-! Project the offer erasure and associated counter changes to the two
    sponsorship invariant checks. Additional edits can be framed. -/
namespace XRPL.OfferReleaseJournal
open OfferCancel (Row)
open OfferRelease
open AccountCreation (Account Valid)
open InvariantSponsor (Metric Counts delta before after movement)
abbrev Edit := InvariantSponsor.Row

def counts (a : Account) : Counts :=
  ⟨BitVec.ofNat 32 a.sponsoredOwners,BitVec.ofNat 32 a.sponsoringOwners,
    BitVec.ofNat 32 a.sponsoringAccounts⟩

def offer (k : SHAMap.Key) (r : Row) : Edit :=
  (k,⟨⟨some .other,.other,true⟩,{oldOther := 111,newOther := 111,sponsor := r.sponsor.isSome}⟩,
    {oldSponsor := r.sponsor.isSome})

def account (k : SHAMap.Key) (id : Nat) (a : Account) (r : Row) : Edit :=
  let b := release id a r
  (k,⟨⟨some (.account a.row.balance),.account b.row.balance,false⟩,
    {owners := b.row.owners,sponsoredOwnerCount := b.sponsoredOwners != 0,
     sponsoringOwnerCount := b.sponsoringOwners != 0,sponsoringAccountCount := b.sponsoringAccounts != 0,
     sponsor := b.sponsor.isSome}⟩,
   {previous := counts a,terminal := counts b,oldSponsor := a.sponsor.isSome})

def OK (rs : List Edit) :=
  InvariantSponsor.owners rs = true ∧ InvariantSponsor.accounts rs = true

def Fits (e : Edit) :=
  InvariantCleanup.target e.2.1 = 97 →
  (InvariantSponsor.counts e).sponsored.toNat ≤ e.2.1.facts.owners

variable {r : Row} {id : Nat} {a b : Account} {k u v : SHAMap.Key}

theorem exact (valid : Valid a) :
    (counts a).sponsored.toNat = a.sponsoredOwners ∧
    (counts a).sponsoring.toNat = a.sponsoringOwners ∧
    (counts a).accounts.toNat = a.sponsoringAccounts := by
  have one := Nat.lt_of_le_of_lt valid.sponsoredOwners valid.row.owners
  have two : a.sponsoringOwners < 2^32 :=
    Nat.lt_of_le_of_lt valid.sponsoringOwners (by decide)
  have three : a.sponsoringAccounts < 2^32 :=
    Nat.lt_of_le_of_lt valid.sponsoringAccounts (by decide)
  simp [counts,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt three]

theorem account_counts : InvariantSponsor.counts (account k id a r) = counts (release id a r) := by
  have keep (m : Nat) : (if m != 0 then BitVec.ofNat 32 m else 0) = BitVec.ofNat 32 m := by
    by_cases zero : m = 0 <;> simp [zero]
  simp only [account,InvariantSponsor.counts,counts,keep]

theorem account_fits (valid : Valid a) (paid : Funded id a r) : Fits (account k id a r) := by
  intro _
  rw [account_counts,(exact (valid_after valid paid)).1]
  exact (valid_after valid paid).sponsoredOwners

theorem account_metrics (valid : Valid a) (paid : Funded id a r) :
    let e := account k id a r
    delta e .sponsored = (if id = r.account ∧ r.sponsor.isSome then -1 else 0) ∧
    delta e .sponsoring = (if r.sponsor = some id then -1 else 0) ∧
    delta e .objects = 0 ∧ delta e .accounts = 0 ∧ delta e .presence = 0 := by
  have old := exact valid
  have new := exact (valid_after valid paid)
  have stableSponsor := (stable id a r).2.2.2.2.2.1
  have stableAccounts := (stable id a r).2.2.2.2.2.2
  obtain ⟨_,sponsored,sponsoring⟩ := exact_counters valid paid
  have target : InvariantCleanup.target (account k id a r).2.1 = 97 := rfl
  obtain ⟨obj,sp,sg,ac,pr⟩ := InvariantSponsor.account_values target
  dsimp only
  simp only [delta,obj,sp,sg,ac,pr,account_counts,old.1,old.2.1,old.2.2,
    new.1,new.2.1,new.2.2,stableAccounts]
  have prev : before (account k id a r) =
      InvariantSponsor.snapshot (some 97) (counts a) a.sponsor.isSome {} false := rfl
  have current : (account k id a r).2.1.facts.sponsor = a.sponsor.isSome := by
    simp [account,stableSponsor]
  simp [prev,current,InvariantSponsor.snapshot,InvariantSponsor.weight,
    Option.map_some,Option.getD_some,beq_self_eq_true,if_true,old.1,old.2.1,old.2.2,
    Int.sub_self,and_true]
  constructor
  · split at sponsored
    · next yes => rw [if_pos yes]; omega
    next no => rw [if_neg no]; omega
  split at sponsoring
  · next yes => rw [if_pos yes]; omega
  next no => rw [if_neg no]; omega

theorem object_metrics (k : SHAMap.Key) (r : Row) :
    let e := offer k r
    delta e .sponsored = 0 ∧ delta e .sponsoring = 0 ∧
    delta e .objects = (if r.sponsor.isSome then -1 else 0) ∧
    delta e .accounts = 0 ∧ delta e .presence = 0 ∧ Fits e := by
  have off : InvariantCleanup.target (offer k r).2.1 ≠ 97 := by
    change 111 ≠ (97 : Nat)
    decide
  dsimp only
  refine ⟨rfl,rfl,?_,rfl,rfl,fun bad => (off bad).elim⟩
  change (0 : Int) - ↑(InvariantSponsor.weight 111 r.sponsor.isSome {}).toNat = _
  cases r.sponsor <;> rfl

theorem ok_iff {rs : List Edit} :
    OK rs ↔ movement rs .sponsored = movement rs .sponsoring ∧
      (∀ e ∈ rs, Fits e) ∧ movement rs .objects = movement rs .sponsored ∧
        movement rs .accounts = movement rs .presence := by
  simp only [OK,InvariantSponsor.owners_iff,InvariantSponsor.accounts_iff,
    InvariantSponsor.AccountOK,InvariantSponsor.OwnerOK,Fits,and_assoc]

theorem direct (own : r.sponsor = none) (valid : Valid a) (paid : Funded r.account a r) :
    OK [offer k r,account u r.account a r] := by
  obtain ⟨x,y,z,p,q,fit⟩ := object_metrics k r
  obtain ⟨s,t,o,c,h⟩ := account_metrics (k := u) valid paid
  have ok := account_fits (k := u) valid paid
  simp [ok_iff,InvariantSponsor.movement_cons,InvariantSponsor.movement_nil,
    x,y,z,p,q,fit,s,t,o,c,h,ok,own]

theorem sponsored (sp : r.sponsor = some id) (other : id ≠ r.account)
    (valid : Valid a) (paid : Funded r.account a r) (live : Valid b) (back : Funded id b r) :
    OK [offer k r,account u r.account a r,account v id b r] := by
  obtain ⟨x,y,z,p,q,fit⟩ := object_metrics k r
  obtain ⟨s,t,o,c,h⟩ := account_metrics (k := u) valid paid
  obtain ⟨s',t',o',c',h'⟩ := account_metrics (k := v) live back
  have ok := account_fits (k := u) valid paid
  have ok' := account_fits (k := v) live back
  simp [ok_iff,InvariantSponsor.movement_cons,InvariantSponsor.movement_nil,
    x,y,z,p,q,fit,s,t,o,c,h,ok,s',t',o',c',h',ok',sp,other]

theorem permuted {xs ys : List Edit} (eq : xs.Perm ys) : OK xs ↔ OK ys := by
  rw [OK,OK,InvariantSponsor.owners_perm eq,InvariantSponsor.accounts_perm eq]

theorem framed {xs ys : List Edit} (ok : OK xs) : OK (xs ++ ys) ↔ OK ys := by
  rw [OK,OK,InvariantSponsor.owners_append ok.1,InvariantSponsor.accounts_append ok.2]

theorem no_value (k : SHAMap.Key) (r : Row) :
    Accounting.debit (offer k r).2.1.edit = 0 ∧
    Accounting.credit (offer k r).2.1.edit = 0 ∧
    InvariantCleanup.typeOK (offer k r).2.1 = true := by
  exact ⟨rfl,rfl,rfl⟩

theorem preserved (k : SHAMap.Key) (id : Nat) (a : Account) (r : Row) :
    Accounting.debit (account k id a r).2.1.edit =
      Accounting.credit (account k id a r).2.1.edit := (stable id a r).1.symm

end XRPL.OfferReleaseJournal
