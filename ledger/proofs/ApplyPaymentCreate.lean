import ApplyPaymentReserve
import SponsorArithmetic
import InvariantCreation

/-! Project a successful XRP account creation onto AccountRoot creation,
    sponsor-account count and XRP movement invariants. The two-account
    changes start after any credential edits, with the fee handled separately. -/
namespace XRPL.ApplyPaymentCreate
open ApplyPayment
open ApplyPaymentNative (send receive Charged CanPay)
open ApplyPaymentPrefix (pass_iff)
open Activation (Rules)
open SHAMap (Key)
open InvariantCleanup (Event)
open InvariantSponsor (Row)
open Accounting (Change)

def fresh (x : Packet) (f : Facts) : Account :=
  {sequence := f.sequence,sponsor := if sponsor x then some x.account else none}

def current (x : Packet) (s : Account) : Account :=
  {s with sponsoring := s.sponsoring + (sponsor x).toNat}

def inserted (x : Packet) (f : Facts) := receive x (fresh x f)
def charged (x : Packet) (s : Account) := send x (current x s)

def adjust (a : Account) : InvariantSponsor.Counts :=
  {accounts := BitVec.ofNat 32 a.sponsoring}

def source (key : Key) (x : Packet) (s : Account) : Row :=
  let u := charged x s
  let event : Event := ⟨Accounting.change (.account s.balance) (.account u.balance),
    {sponsor := u.sponsor.isSome, sponsoringAccountCount := u.sponsoring != 0}⟩
  ⟨key,event,{previous := adjust s, terminal := adjust u,oldSponsor := s.sponsor.isSome}⟩

def destination (key : Key) (x : Packet) (f : Facts) : Row :=
  let u := inserted x f
  let event : Event := ⟨Accounting.insertEntry (.account u.balance),
    {sponsor := u.sponsor.isSome}⟩
  ⟨key,event,{}⟩

def roots (k l : Key) (x : Packet) (s : Account) (f : Facts) :=
  [(source k x s).2.1,(destination l x f).2.1]

def creations (k l : Key) (x : Packet) (s : Account) (f : Facts) :
    List InvariantCreation.Row :=
  [((source k x s).2.1,{sequence := (charged x s).sequence}),
   ((destination l x f).2.1,{sequence := (inserted x f).sequence})]

variable {x : Packet} {r : Rules} {f : Facts} {s : Account} {k l : Key}

theorem prepared (pass : (prepare r x f).code = 0) (abs : f.dst = none)
    (present : f.src = some s) :
    (prepare r x f).src = some (current x s) ∧ (prepare r x f).dst = some (fresh x f) := by
  obtain ⟨clean,has⟩ := pass_iff.mp pass
  cases flag : sponsor x
  · simp [ApplyPaymentPrefix.plain clean abs flag,present,current,fresh,flag]
  simp [ApplyPaymentPrefix.Ready,ApplyPaymentPrefix.Room,abs,present,flag] at has
  rw [ApplyPaymentPrefix.sponsored clean abs flag present has]
  simp [current,fresh,flag]

theorem result (pass : (prepare r x f).code = 0) (abs : f.dst = none)
    (present : f.src = some s) (ok : (direct x f (prepare r x f)).code = 0) :
    direct x f (prepare r x f) =
      ⟨0,some (charged x s),some (inserted x f),ApplyPayment.guard x f (fresh x f)⟩ :=
  ApplyPaymentNative.changes ok (prepared pass abs present).1 (prepared pass abs present).2

theorem space (pass : (prepare r x f).code = 0) (abs : f.dst = none)
    (present : f.src = some s) (size : s.sponsoring < 2^32) :
    (charged x s).sponsoring < 2^32 := by
  have ok := (pass_iff.mp pass).2
  cases h : sponsor x <;>
    simp [ApplyPaymentPrefix.Ready,ApplyPaymentPrefix.Room,abs,present,h,
      charged,current,send] at ok ⊢ <;> omega

theorem created (r : Rules) (k l : Key) (x : Packet) (s : Account) (f : Facts) :
    InvariantCreation.check r 0 f.sequence 0 (creations k l x s f) = true := by
  apply (InvariantCreation.check_iff (by simp [creations])).mpr
  right
  refine ⟨⟨(destination l x f).2.1,{sequence := f.sequence}⟩,rfl,?_,?_,?_⟩
  · rfl
  · exact InvariantCreation.creators_iff.mpr (.inl rfl)
  change (if false && InvariantCreation.mode r then _ else f.sequence = f.sequence)
  simp

theorem sponsorship (size : s.sponsoring < 2^32) (room : (charged x s).sponsoring < 2^32) :
    InvariantSponsor.accounts [source k x s,destination l x f] = true := by
  apply InvariantSponsor.accounts_iff.mpr
  have right : InvariantSponsor.delta (destination l x f) .presence =
      ((sponsor x).toNat : Int) := by
    cases flag : sponsor x <;>
      simp [InvariantSponsor.delta,InvariantSponsor.after,InvariantSponsor.before,
        InvariantSponsor.snapshot,InvariantCleanup.source,InvariantCleanup.target,
        InvariantCleanup.tag,destination,inserted,receive,fresh,flag,Accounting.insertEntry]
  have same : InvariantSponsor.delta (source k x s) .presence = 0 := by
    simp [InvariantSponsor.delta,InvariantSponsor.after,InvariantSponsor.before,
      InvariantSponsor.snapshot,InvariantCleanup.source,InvariantCleanup.target,
      InvariantCleanup.tag,source,charged,send,current,Accounting.change]
  have count : InvariantSponsor.delta (source k x s) .accounts =
      ((sponsor x).toNat : Int) := by
    simp [InvariantSponsor.delta,InvariantSponsor.after,InvariantSponsor.before,
      InvariantSponsor.snapshot,InvariantCleanup.source,InvariantCleanup.target,
      InvariantCleanup.tag,source,Accounting.change,InvariantSponsor.counts,
      adjust,Nat.mod_eq_of_lt size]
    split <;> simp [Nat.mod_eq_of_lt size,Nat.mod_eq_of_lt room] <;>
      simp [charged,send,current] at *
    · rename_i h
      simp [h]
    omega
  have zero : InvariantSponsor.delta (destination l x f) .accounts = 0 := rfl
  simp only [InvariantSponsor.AccountOK,InvariantSponsor.movement_cons,
    InvariantSponsor.movement_nil,count,right,same,zero,Int.zero_add]

theorem finite (pass : (prepare r x f).code = 0) (abs : f.dst = none)
    (present : f.src = some s) (size : s.sponsoring < 2^32) :
    (SponsorArithmetic.finite [source k x s,destination l x f]).map Prod.snd = some true := by
  have small : [source k x s,destination l x f].length ≤ 2^31 := by simp
  rw [SponsorArithmetic.equivalent (SponsorArithmetic.sized small),
    sponsorship size (space pass abs present size)]
  rfl

theorem neutral (pos : 0 < drops x) (money : drops x ≤ s.balance)
    (fit : s.balance ≤ Accounting.cap) :
    Accounting.accepts ((roots k l x s f).map Event.edit) 0 0 = true := by
  change Accounting.accepts [Accounting.change (.account s.balance)
    (.account (s.balance - drops x)),Accounting.insertEntry (.account (0 + drops x))] 0 0 = true
  simp [Accounting.change,Accounting.insertEntry,Accounting.accepts,Accounting.visit,
    Accounting.debit,Accounting.credit,Accounting.held,Accounting.balancesOK,Accounting.accountOK,
    Accounting.clean]
  omega

end XRPL.ApplyPaymentCreate
