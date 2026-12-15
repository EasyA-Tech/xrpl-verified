import OfferCancel
import TicketBook
import CredActions

/-! One owner unit per erased offer. The release first resolves the
    optional sponsor and then adjusts the owner and sponsor roots. -/
namespace XRPL.OfferRelease
open OfferCancel
open AccountCreation (Account Valid maxCount)
open KeyManagement (move)
open CredActions (UnitOwner amount)

def units (old : Option Row) : Option UnitOwner :=
  old.map (fun r => (r.account,r.sponsor))

def movement (p : UnitOwner → Bool) (old : Option Row) (res : Result) : Int :=
  if res.delta = -1 then -amount p (units old) else 0

def release (id : Nat) (a : Account) (r : Row) : Account :=
  TicketBook.release a id r.account r.sponsor 1

def adjust (id : Nat) (a : Account) (old : Option Row) (res : Result) : Account :=
  match old,res.row with
  | some r,none => release id a r
  | _,_ => a

/-- At the counter level, prior contributions must cover the removed
    object in each affected column. -/
def Funded (id : Nat) (a : Account) (r : Row) :=
  (id = r.account → 0 < a.row.owners ∧
    (r.sponsor.isSome = true → 0 < a.sponsoredOwners) ∧
    (r.sponsor = none → a.sponsoredOwners < a.row.owners)) ∧
  (r.sponsor = some id → 0 < a.sponsoringOwners)

def resolved (enabled : Bool) (accounts : Nat → Option Account) (r : Row) :=
  if enabled then r.sponsor.filter (fun id => (accounts id).isSome) else none

def roots (enabled : Bool) (accounts : Nat → Option Account) (r : Row) :=
  if (accounts r.account).isSome then
    fun id => (accounts id).map (fun a =>
      TicketBook.release a id r.account (resolved enabled accounts r) 1)
  else accounts

def ReadyView (enabled : Bool) (accounts : Nat → Option Account) (r : Row) :=
  (accounts r.account).isSome = true ∧
    ∀ id, r.sponsor = some id → enabled = true ∧ (accounts id).isSome = true

variable {old : Option Row} {res : Result} {r : Row} {id : Nat} {a : Account}
  {enabled : Bool} {accounts : Nat → Option Account}

theorem projection (ok : Effect old res) (p : UnitOwner → Bool) :
    amount p (units res.row) = amount p (units old) + movement p old res := by
  rw [row_eq ok,movement,delta_eq ok]
  by_cases pass : res.code = 0
  · cases old <;> simp [pass,amount,units] <;> omega
  simp [pass]

theorem owner_delta (ok : Effect old res) (keyed : AtKey (id,n) old) (who : Nat) :
    movement (fun u => u.1 == who) old res = if who = id then res.delta else 0 := by
  rw [movement,delta_eq ok]
  cases old with
  | none => simp
  | some r =>
    have eq := congrArg Prod.fst (keyed r rfl)
    change r.account = id at eq
    by_cases same : id = who
    · subst who
      by_cases pass : res.code = 0 <;> simp [amount,units,eq,pass]
    simp [amount,units,eq,same,Ne.symm same]

theorem released (ok : Effect (some r) res) (pass : res.code = 0) :
    adjust id a (some r) res = release id a r := by
  simp only [adjust,(ok.2 pass).1]

theorem unchanged (ok : Effect old res) (err : res.code ≠ 0) :
    adjust id a old res = a := by
  cases old <;> simp only [adjust,(ok.1 err).1]

theorem resolved_eq (ok : ReadyView enabled accounts r) :
    resolved enabled accounts r = r.sponsor := by
  cases h : r.sponsor with
  | none => simp [resolved,h]
  | some d =>
    obtain ⟨on,yes⟩ := ok.2 d h
    simp [resolved,on,h,yes]

theorem lookup (ok : ReadyView enabled accounts r) (before : accounts id = some a) :
    roots enabled accounts r id = some (release id a r) := by
  simp [roots,ok.1,before,resolved_eq ok,release]

theorem counters (id : Nat) (a : Account) (r : Row) :
    let b := release id a r
    b.row.owners = (if id = r.account then move a.row.owners (-1) else a.row.owners) ∧
    b.sponsoredOwners = (if id = r.account ∧ r.sponsor.isSome then move a.sponsoredOwners (-1)
      else a.sponsoredOwners) ∧
    b.sponsoringOwners = (if r.sponsor = some id then move a.sponsoringOwners (-1)
      else a.sponsoringOwners) :=
  TicketBook.release_counters a id r.account 1 r.sponsor

theorem frame (away : id ≠ r.account) (absent : r.sponsor ≠ some id) :
    release id a r = a := by simp [release,TicketBook.release,away,absent]

theorem sponsor (away : id ≠ r.account) (paid : r.sponsor = some id)
    (b : KeyManagement.Backer) :
    release id b.account r = (KeyManagement.adjustBacker b (-1)).account ∧
      (KeyManagement.adjustBacker b (-1)).remaining = b.remaining := by
  simp [release,TicketBook.release,away,paid,KeyManagement.adjustBacker]

theorem stable (id : Nat) (a : Account) (r : Row) :
    let b := release id a r
    b.row.balance = a.row.balance ∧ b.row.address = a.row.address ∧
    b.row.sequence = a.row.sequence ∧ b.row.flags = a.row.flags ∧
    b.row.previousLedger = a.row.previousLedger ∧
    b.sponsor = a.sponsor ∧ b.sponsoringAccounts = a.sponsoringAccounts := by
  unfold release TicketBook.release
  split <;> split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem decrement {n : Nat} (pos : 0 < n) (cap : n ≤ maxCount) :
    move n (-1) + 1 = n := by unfold move; omega

theorem exact_counters (valid : Valid a) (paid : Funded id a r) :
    let b := release id a r
    b.row.owners + (if id = r.account then 1 else 0) = a.row.owners ∧
    b.sponsoredOwners + (if id = r.account ∧ r.sponsor.isSome then 1 else 0) = a.sponsoredOwners ∧
    b.sponsoringOwners + (if r.sponsor = some id then 1 else 0) = a.sponsoringOwners := by
  have cap : a.row.owners ≤ maxCount := by
    have := valid.row.owners
    unfold maxCount
    omega
  obtain ⟨owner,first,second⟩ := counters id a r
  dsimp only
  rw [owner,first,second]
  refine ⟨?_,?_,?_⟩
  · split
    · next eq => exact decrement (paid.1 eq).1 cap
    rfl
  · split
    · next h => exact decrement ((paid.1 h.1).2.1 h.2) (Nat.le_trans valid.sponsoredOwners cap)
    rfl
  split
  · next h => exact decrement (paid.2 h) valid.sponsoringOwners
  rfl

theorem valid_after (valid : Valid a) (paid : Funded id a r) : Valid (release id a r) := by
  obtain ⟨balance,address,seq,flags,ledger,sp,accts⟩ := stable id a r
  obtain ⟨owners,sponsored,sponsoring⟩ := exact_counters valid paid
  have count := valid.row.owners
  have financed := valid.sponsoredOwners
  have backing := valid.sponsoringOwners
  refine ⟨⟨address.symm ▸ valid.row.address,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [flags]; exact valid.row.flags
  · rw [seq]; exact valid.row.sequence
  · omega
  · rw [balance]; exact valid.row.balance
  · rw [ledger]; exact valid.row.previousLedger
  · rw [sp]; exact valid.sponsor
  · by_cases same : id = r.account
    · have extra := (paid.1 same).2.2
      cases h : r.sponsor <;> simp [same,h] at extra sponsored owners ⊢ <;> omega
    simp [same] at sponsored owners
    omega
  · omega
  · rw [accts]; exact valid.sponsoringAccounts

def burden (a : Account) : Int := (a.row.owners : Int) - a.sponsoredOwners + a.sponsoringOwners

theorem payer (valid : Valid a) (paid : Funded id a r) :
    burden (release id a r) + (if id = r.sponsor.getD r.account then 1 else 0) = burden a := by
  obtain ⟨owners,sponsored,sponsoring⟩ := exact_counters valid paid
  unfold burden
  cases h : r.sponsor with
  | none =>
    by_cases eq : id = r.account <;> simp [h,eq] at owners sponsored sponsoring ⊢ <;> omega
  | some d =>
    simp only [h,Option.isSome_some,Option.some.injEq,and_true,Option.getD_some] at owners sponsored sponsoring ⊢
    by_cases eq : id = d
    · rw [if_pos eq]
      rw [if_pos eq.symm] at sponsoring
      omega
    rw [if_neg eq]
    rw [if_neg (Ne.symm eq)] at sponsoring
    omega

def Unsaturated (a : Account) :=
  -(2^31) ≤ (a.sponsoringOwners : Int) - a.sponsoredOwners ∧
  (a.sponsoringOwners : Int) - a.sponsoredOwners ≤ 2^31-1 ∧
  burden a ≤ maxCount

theorem effective (valid : Valid a) (room : Unsaturated a) :
    (AccountCreation.owners a : Int) = burden a := by
  obtain ⟨lo,hi,cap⟩ := room
  have paid := valid.sponsoredOwners
  unfold burden at *
  unfold AccountCreation.owners AccountCreation.ownerDelta
  omega

theorem reserve (v : AccountCreation.View) (on : v.enabled = true)
    (valid : Valid a) (paid : Funded id a r)
    (before : Unsaturated a) (after : Unsaturated (release id a r)) :
    AccountCreation.reserve v (release id a r) +
      (if id = r.sponsor.getD r.account then (v.fees.ownerIncrement : Int) else 0) =
      AccountCreation.reserve v a := by
  have units := payer valid paid
  rw [← effective valid before,← effective (valid_after valid paid) after] at units
  have stableAccounts : AccountCreation.accounts (release id a r) = AccountCreation.accounts a := by
    obtain ⟨_,_,_,_,_,sp,accts⟩ := stable id a r
    simp only [AccountCreation.accounts,sp,accts]
  simp only [AccountCreation.reserve,on,if_true,stableAccounts,Int.natCast_add,Int.natCast_mul]
  split at units
  · next eq =>
    rw [if_pos eq,← units,Int.mul_add,Int.mul_one,Int.add_assoc]
  next ne =>
    rw [if_neg ne,← units,Int.add_zero,Int.add_zero]

end XRPL.OfferRelease
