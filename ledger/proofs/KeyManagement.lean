import SignerPolicy
import AccountCreation
import LoadCharge

/-! Decoded SetRegularKey and SignerListSet on a typed account projection.
    See KeyManagement.md for staging, view and cryptographic assumptions. -/
namespace XRPL.KeyManagement
open CommonStages (Early)
open AccountCreation (Account maxCount)
open SignerPolicy (Policy Input Operation)

inductive Request where
  | regular (key : Option Nat)
  | signers (input : Input)

structure ListRow where
  policy : Policy
  flags : Nat
  page : Fin (2^64)
  sponsor : Option Nat
  owner : Option Nat
  listID : Nat := 0

/-- A sponsor account and its optional pre-funded relation to this owner.
    None in remaining denotes absence of the relation. -/
structure Backer where
  account : Account
  remaining : Option Nat

structure State where
  account : Account
  regular : Option Nat := none
  list : Option ListRow := none
  backers : Nat → Option Backer := fun _ => none

def owner (s : State) := s.account.row.address
def disabled (s : State) := StoredPolicy.disabled s.account.row
def spent (s : State) := s.account.row.flags.testBit 16
def root (s : State) : Authorization.Root := ⟨disabled s,s.regular⟩
def alternative (s : State) : Prop :=
  disabled s = false ∨ s.regular.isSome = true ∨ s.list.isSome = true

def kind : Request → Nat
  | .regular _ => 5
  | .signers _ => 12

def mask (fixFlags : Bool) : Request → Nat
  | .regular _ => 0x3fffffff
  | .signers _ => if fixFlags then 0x3fffffff else 0

def specific (src : Nat) : Request → Int
  | .regular key => if key == some src then -289 else 0
  | .signers i => SignerPolicy.preflight src i

def rules (ctx : CommonFlight.Context) (fixFlags : Bool) (r : Request) :=
  {ctx with mask := mask fixFlags r, txFeature := true, extraFeatures := true, delegable := false, granular := false}

def flight (ctx : CommonFlight.Context) (fixFlags : Bool) (tx : CommonFlight.Tx)
    (r : Request) :=
  CommonFlight.invoke (rules ctx fixFlags r) {tx with kind := kind r} (specific tx.src r)

theorem no_delegate {ctx : CommonFlight.Context} {fixFlags : Bool} {tx : CommonFlight.Tx}
    {r : Request} (ok : flight ctx fixFlags tx r = 0) : tx.delegate = none := by
  obtain ⟨_,_,pass,_⟩ := (CommonFlight.invoke_iff ..).mp ok
  have d := (CommonFlight.preflight1_iff ..).mp pass |>.1
  cases h : tx.delegate <;> simp [CommonFlight.delegation_iff,rules,h] at d ⊢

theorem sponsorship_allowed (r : Request) : kind r ∈ CommonFlight.reserveKinds := by
  cases r <;> simp [kind,CommonFlight.reserveKinds]

def derived (derive : List Nat → Nat) (tx : CommonFlight.Tx) : Option Nat :=
  let k := tx.sig.key.getD []
  if PaymentPacket.keyOK k then some (derive k) else none

def size (sig : CommonFlight.Sig) := (sig.signers.getD []).length

def normal (f : FeeSettings.Schedule) (tx : CommonFlight.Tx) :=
  CommonStages.calculateBaseFee f (size tx.sig) ((tx.sponsorSig.map size).getD 0)

def base (f : FeeSettings.Schedule) (derive : List Nat → Nat)
    (tx : CommonFlight.Tx) (s : State) : Request → Int
  | .regular _ =>
    if derived derive tx == some tx.src && !spent s then 0 else normal f tx
  | .signers _ => normal f tx

theorem waiver (f : FeeSettings.Schedule) (derive : List Nat → Nat)
    (tx : CommonFlight.Tx) (s : State) (k : Option Nat) (positive : 0 < f.base) :
    base f derive tx s (.regular k) = 0 ↔
    PaymentPacket.keyOK (tx.sig.key.getD []) = true ∧
      derive (tx.sig.key.getD []) = tx.src ∧ spent s = false := by
  have h : 0 < normal f tx := by
    rw [normal,CommonStages.base_algebra]
    exact Int.mul_pos (by omega) positive
  cases hk : PaymentPacket.keyOK (tx.sig.key.getD []) <;>
    simp [base,derived,hk,CommonStages.ite_eq_iff,Int.ne_of_gt h]

structure Checks where
  ctx : CommonFlight.Context
  fixFlags : Bool
  schedule : FeeSettings.Schedule
  load : LoadCharge.Load
  derive : List Nat → Nat
  multi : List Authorization.Signer
  roots : Authorization.Roots
  sponsor : Option CommonStages.Sponsor
  sponsorSign : Option Early
  payerRow : Option CommonStages.PayerRow
  sequence : Early
  prior : Early
  openView : Bool
  tapBatch : Bool

def sign (c : Checks) (tx : CommonFlight.Tx) (s : State) : Early :=
  CommonStages.checkSign tx.src (some (root s))
    {innerBatch := c.ctx.parent && c.ctx.batch
     dryRun := c.ctx.dry
     keyPresent := !(tx.sig.key.getD []).isEmpty
     signaturePresent := tx.sig.signature.isSome
     sponsorPresent := tx.sponsor.isSome
     sponsorCheck := c.sponsorSign
     signer := derived c.derive tx
     multiCheck := tx.sig.signers.map fun _ =>
       SignerPolicy.checkMulti c.roots (s.list.map ListRow.policy) c.multi}

def early (c : Checks) (tx : CommonFlight.Tx) (s : State) : Early :=
  CommonStages.preSig c.sequence c.prior (CommonStages.checkSponsor tx.delegate c.sponsor)
    (CommonStages.invokeCheckPermission tx.delegate ⟨false,false,false,false,false⟩ .noDelegate)
    (sign c tx s)

def due (c : Checks) (tx : CommonFlight.Tx) (s : State) (r : Request) :=
  LoadCharge.scale c.load (base c.schedule c.derive tx s r)

def fee (c : Checks) (tx : CommonFlight.Tx) (s : State) (r : Request) : Int :=
  let test := fun minimum => CommonStages.checkFee tx.fee c.tapBatch minimum
    (CommonStages.getFeePayer tx.src tx.delegate c.sponsor) c.payerRow
  if !c.openView || c.tapBatch then test none
  else match due c tx s r with
    | none => -193
    | some n => test (some n)

def admission (c : Checks) (tx : CommonFlight.Tx) (s : State) (r : Request) : Int :=
  CommonFlight.first [flight c.ctx c.fixFlags tx r,CommonStages.code (early c tx s),fee c tx s r]

theorem admission_iff (c : Checks) (tx : CommonFlight.Tx) (s : State) (r : Request) :
    admission c tx s r = 0 ↔ flight c.ctx c.fixFlags tx r = 0 ∧
      c.sequence = .success ∧ c.prior = .success ∧
      CommonStages.checkSponsor none c.sponsor = .success ∧
      sign c tx s = .success ∧ fee c tx s r = 0 := by
  by_cases h : flight c.ctx c.fixFlags tx r = 0
  · simp [admission,CommonFlight.first_iff,h,CommonStages.code_zero,early,
      CommonStages.preSig_iff,no_delegate h,CommonStages.ordinary_permission,and_assoc]
  simp [admission,CommonFlight.first_iff,h]


variable {c : Checks} {tx : CommonFlight.Tx} {s t : State} {r : Request}
  {k : Option Nat} {i : Input}

theorem single_gate (ordinary : c.ctx.parent = false) (real : c.ctx.dry = false)
    (solo : tx.sig.signers = none) (noSponsor : c.sponsorSign = none)
    {id : Nat} (key : derived c.derive tx = some id) :
    sign c tx s = .success ↔
      s.regular = some id ∨ (disabled s = false ∧ tx.src = id) := by
  simp only [sign,ordinary,real,solo,noSponsor,key]
  exact (CommonStages.single_agrees ..).trans (Authorization.single_iff ..)

theorem multi_gate (ordinary : c.ctx.parent = false) (real : c.ctx.dry = false)
    {ss} (multi : tx.sig.signers = some ss) (noSponsor : c.sponsorSign = none)
    {old : ListRow} (found : s.list = some old)
    (shape : SignerPolicy.Verified tx.src c.multi) :
    sign c tx s = .success ↔
      Authorization.approve32 tx.src old.policy.quorum c.roots
        (old.policy.entries.map SignerPolicy.project) c.multi = true := by
  simp only [sign,ordinary,real,multi,noSponsor,found]
  exact SignerPolicy.authorize_iff _ _ shape

/-- Explicit directory observations. Add is evaluated on the post-removal view. -/
structure Directory where
  remove : Fin (2^64) → Bool
  add : Option (Fin (2^64))
  includeOwner : Bool

def cost (row : ListRow) : Nat :=
  if row.flags.testBit 16 then 1 else 2 + row.policy.entries.length

def oldCost (s : State) : Nat := (s.list.map cost).getD 0

def oldSponsor (s : State) : Option Nat := s.list.bind ListRow.sponsor

def sponsorID (tx : CommonFlight.Tx) :=
  if tx.sponsorFlags.getD 0 &&& 2 != 0 then tx.sponsor else none

def canRemove (d : Directory) (s : State) : Bool :=
  s.list.all (fun row => d.remove row.page)

def move (n : Nat) (delta : Int) : Nat := min maxCount ((n : Int) + delta).toNat

def adjust (a : Account) (sponsored : Bool) (delta : Int) : Account :=
  {a with
    row := {a.row with owners := move a.row.owners delta}
    sponsoredOwners := if sponsored then move a.sponsoredOwners delta else a.sponsoredOwners}

def adjustBacker (b : Backer) (delta : Int) : Backer :=
  {account := {b.account with sponsoringOwners := move b.account.sponsoringOwners delta}
   remaining := if delta > 0 then b.remaining.map (fun n => n - delta.toNat) else b.remaining}

def changeCounts (s : State) (id : Option Nat) (delta : Int) : State :=
  {s with
    account := adjust s.account id.isSome delta
    backers := fun n => if id = some n then (s.backers n).map fun b => adjustBacker b delta
      else s.backers n}

def release (s : State) : State :=
  match s.list with
  | none => s
  | some row => {changeCounts s row.sponsor (-(cost row : Int)) with list := none}

def nextOwners (v : AccountCreation.View) (a : Account) :=
  if v.enabled then
    AccountCreation.confined a.row.owners
      (min (2^31-1) (max (-(2^31)) (1 - (a.sponsoredOwners : Int) + a.sponsoringOwners)))
  else (a.row.owners + 1) % 2^32

def reserve (v : AccountCreation.View) (a : Account) : Int :=
  ↑(v.fees.baseReserve * (if v.enabled then AccountCreation.accounts a else 1) +
    v.fees.ownerIncrement * nextOwners v a)

def reserveCode (v : AccountCreation.View) (tx : CommonFlight.Tx)
    (s : State) (preFee : Int) : Int :=
  match sponsorID tx with
  | none => if preFee < reserve v s.account then 141 else 0
  | some id =>
    match s.backers id with
    | none => 144
    | some b =>
      if b.remaining.isNone && tx.sponsorSig.isNone then 144
      else if b.remaining == some 0 then 141
      else if b.account.row.balance < reserve v b.account then 141 else 0

def install (d : Directory) (tx : CommonFlight.Tx) (s : State) (policy : Policy)
    (page : Fin (2^64)) : State :=
  let fresh : ListRow := ⟨policy,0x10000,page,sponsorID tx,
      if d.includeOwner then some (owner s) else none,0⟩
  {changeCounts (release s) (sponsorID tx) 1 with list := some fresh}

def listApply (v : AccountCreation.View) (d : Directory) (tx : CommonFlight.Tx)
    (s : State) (preFee : Int) : Operation → Except Int State
  | .destroy =>
    if disabled s && s.regular.isNone then .error 130
    else if !canRemove d s then .error (-195) else .ok (release s)
  | .replace cfg =>
    if !canRemove d s then .error (-195)
    else
      let check := reserveCode v tx (release s) preFee
      if check ≠ 0 then .error check
      else match d.add with
        | none => .error 121
        | some page => .ok (install d tx s cfg page)

def mark (s : State) (minimum : Int) : State :=
  if minimum = 0 then
    {s with account := {s.account with row :=
      {s.account.row with flags := s.account.row.flags ||| 0x10000}}}
  else s

def regularApply (s : State) (minimum : Int) (k : Option Nat) : Except Int State :=
  let marked := mark s minimum
  if k.isNone && disabled marked && marked.list.isNone then .error 130
  else .ok {marked with regular := k}

def changes (v : AccountCreation.View) (d : Directory) (tx : CommonFlight.Tx)
    (s : State) (preFee : Int) (minimum : Option Int) : Request → Except Int State
  | .regular key =>
    match minimum with
    | none => .error (-193)
    | some m => regularApply s m key
  | .signers input =>
    match SignerPolicy.parse tx.src input with
    | .error e => .error e
    | .ok mode => listApply v d tx s preFee mode

def run (v : AccountCreation.View) (d : Directory) (c : Checks) (tx : CommonFlight.Tx)
    (before staged : State) (r : Request) : Except Int State :=
  let gate := admission c tx before r
  if gate = 0 then changes v d tx staged before.account.row.balance (due c tx before r) r
  else .error gate



variable {v : AccountCreation.View} {d : Directory} {m preFee : Int}
    {p : Policy} {before : State}

theorem mark_bits (s : State) (m : Int) :
    spent (mark s m) = (decide (m = 0) || spent s) ∧
    disabled (mark s m) = disabled s ∧ (mark s m).list = s.list ∧
    (mark s m).account.row.balance = s.account.row.balance ∧
    (mark s m).account.row.sequence = s.account.row.sequence := by
  have h16 : Nat.testBit 65536 16 = true := by decide
  have h20 : Nat.testBit 65536 20 = false := by decide
  by_cases z : m = 0 <;> simp [mark,z,spent,disabled,StoredPolicy.disabled,Nat.testBit_or,h16,h20]

theorem regular_iff : regularApply s m k = .ok t ↔
    (k = none → disabled s = true → s.list ≠ none) ∧
    t = {mark s m with regular := k} := by
  simp [regularApply,CommonStages.ite_eq_iff,(mark_bits s m).2.1,(mark_bits s m).2.2.1]
  exact fun _ => eq_comm

theorem regular_last_key : regularApply s m k = .error 130 ↔
    k = none ∧ disabled s = true ∧ s.list = none := by
  simp [regularApply,CommonStages.ite_eq_iff,(mark_bits s m).2.1,(mark_bits s m).2.2.1,and_assoc]

theorem regular_post (ok : regularApply s m k = .ok t) :
    t.regular = k ∧ disabled t = disabled s ∧ t.list = s.list ∧
    spent t = (decide (m = 0) || spent s) ∧ alternative t := by
  obtain ⟨guard,rfl⟩ := regular_iff.mp ok
  obtain ⟨bit,master,list,_⟩ := mark_bits s m
  refine ⟨rfl,master,list,bit,?_⟩
  change disabled (mark s m) = false ∨ k.isSome = true ∨ (mark s m).list.isSome = true
  rw [master,list]
  cases k <;> cases h : disabled s <;> simp [h] at guard ⊢
  exact Option.isSome_iff_ne_none.mpr guard

theorem regular_keys (ok : regularApply s m k = .ok t) (id signer : Nat) :
    Authorization.single id signer (root t) = true ↔
      k = some signer ∨ disabled s = false ∧ id = signer := by
  rw [Authorization.single_iff,root,(regular_post ok).1,(regular_post ok).2.1]

theorem new_regular_authorizes {id : Nat} (ok : regularApply s m (some id) = .ok t) :
    Authorization.single (owner t) id (root t) = true :=
  (regular_keys ok _ _).mpr (.inl rfl)

theorem scale_free (q : LoadCharge.Load) :
    LoadCharge.scale q 0 = some 0 := by simp [LoadCharge.scale]

theorem consumes_waiver (master : derived c.derive tx = some tx.src) (armed : spent before = false)
    (ok : run v d c tx before s (.regular k) = .ok t) : spent t = true := by
  have zero : due c tx before (.regular k) = some 0 := by
    simp [due,base,master,armed,scale_free]
  unfold run at ok
  simp [zero,changes,CommonStages.ite_eq_iff] at ok
  have h := (regular_post ok.2).2.2.2.1
  simpa using h

theorem destroy_iff : listApply v d tx s preFee .destroy = .ok t ↔
    (disabled s = true → s.regular ≠ none) ∧ canRemove d s = true ∧ t = release s := by
  simp [listApply,CommonStages.ite_eq_iff]
  exact fun _ _ => eq_comm

theorem last_list : listApply v d tx s preFee .destroy = .error 130 ↔
    disabled s = true ∧ s.regular = none := by
  simp [listApply,CommonStages.ite_eq_iff]

theorem replace_iff : listApply v d tx s preFee (.replace p) = .ok t ↔
    canRemove d s = true ∧ reserveCode v tx (release s) preFee = 0 ∧
      ∃ page, d.add = some page ∧ t = install d tx s p page := by
  cases h : d.add <;> simp [listApply,h,CommonStages.ite_eq_iff]
  exact fun _ _ => eq_comm

theorem release_fields (s : State) : (release s).list = none ∧
    (release s).regular = s.regular ∧ root (release s) = root s ∧
    disabled (release s) = disabled s ∧ owner (release s) = owner s ∧
    spent (release s) = spent s := by
  cases h : s.list <;> simp [release,h] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩



theorem destroy_post (ok : listApply v d tx s preFee .destroy = .ok t) :
    t.list = none ∧ root t = root s ∧ alternative t := by
  obtain ⟨guard,_,rfl⟩ := destroy_iff.mp ok
  obtain ⟨gone,reg,auth,h,_⟩ := release_fields s
  refine ⟨gone,auth,?_⟩
  rw [alternative,h,reg]
  cases eq : disabled s
  · exact .inl rfl
  · exact .inr (.inl (Option.isSome_iff_ne_none.mpr (guard eq)))

theorem replace_post (ok : listApply v d tx s preFee (.replace p) = .ok t) :
    root t = root s ∧ alternative t ∧
    ∃ page, d.add = some page ∧
      t.list = some ⟨p,0x10000,page,sponsorID tx,
        if d.includeOwner then some (owner s) else none,0⟩ := by
  obtain ⟨_,_,page,added,rfl⟩ := replace_iff.mp ok
  exact ⟨(release_fields s).2.2.1,.inr (.inr rfl),page,added,rfl⟩

theorem installed_authority (valid : SignerPolicy.parse tx.src i = .ok (.replace p))
    (ok : listApply v d tx s preFee (.replace p) = .ok t)
    (shape : SignerPolicy.Verified tx.src c.multi) :
    SignerPolicy.checkMulti c.roots (t.list.map ListRow.policy) c.multi = .success ↔
      (∀ sig ∈ c.multi, Authorization.Valid c.roots
        (p.entries.map SignerPolicy.project) sig) ∧
      p.quorum.toNat ≤ Authorization.total (p.entries.map SignerPolicy.project) c.multi := by
  obtain ⟨_,_,_,_,row⟩ := replace_post ok
  rw [row]
  exact SignerPolicy.use_installed valid _ _ shape

theorem release_count (valid : s.account.row.owners ≤ maxCount) :
    (release s).account.row.owners = s.account.row.owners - oldCost s := by
  cases h : s.list <;> simp [release,h,changeCounts,adjust,move,oldCost] <;> omega

theorem modern_count (row : ListRow) (bit : row.flags.testBit 16 = true) :
    cost row = 1 := by simp [cost,bit]

theorem legacy_count (row : ListRow) (bit : row.flags.testBit 16 = false)
    (valid : SignerPolicy.Good src row.policy) :
    cost row = 2 + row.policy.entries.length ∧ 3 ≤ cost row ∧ cost row ≤ 34 := by
  have lo := valid.1
  have hi := valid.2.1
  simp [cost,bit]
  omega

theorem replace_count (ok : listApply v d tx s preFee (.replace p) = .ok t)
    (valid : s.account.row.owners ≤ maxCount) :
    t.account.row.owners = min maxCount (s.account.row.owners - oldCost s + 1) ∧
    oldCost t = 1 := by
  obtain ⟨_,_,page,_,rfl⟩ := replace_iff.mp ok
  constructor
  · simp [install,changeCounts,adjust,move,release_count valid]
  · simp [oldCost,install,cost,show Nat.testBit 65536 16 = true by decide]

theorem legacy_savings (ok : listApply v d tx s preFee (.replace p) = .ok t)
    (valid : s.account.row.owners ≤ maxCount) (enough : oldCost s ≤ s.account.row.owners)
    {old : ListRow} (present : s.list = some old) (legacy : old.flags.testBit 16 = false) :
    t.account.row.owners + 1 + old.policy.entries.length = s.account.row.owners := by
  have count := (replace_count ok valid).1
  simp [oldCost,present,cost,legacy] at count enough
  omega

theorem reserve_self (own : sponsorID tx = none) :
    reserveCode v tx s preFee = 0 ↔ reserve v s.account ≤ preFee := by
  simp [reserveCode,own]

theorem reserve_sponsored {id : Nat} (sp : sponsorID tx = some id) :
    reserveCode v tx s preFee = 0 ↔ ∃ b, s.backers id = some b ∧
      (b.remaining = none → tx.sponsorSig ≠ none) ∧ b.remaining ≠ some 0 ∧
      reserve v b.account ≤ b.account.row.balance := by
  cases h : s.backers id <;> simp [reserveCode,sp,h,CommonStages.ite_eq_iff]

theorem release_no_refund (s : State) (id : Nat) :
    ((release s).backers id).bind Backer.remaining = (s.backers id).bind Backer.remaining := by
  cases h : s.list with
  | none => simp [release,h]
  | some row =>
    by_cases eq : row.sponsor = some id <;> cases b : s.backers id <;>
      simp [release,h,changeCounts,eq,b,adjustBacker]

theorem consumes_capacity (ok : listApply v d tx s preFee (.replace p) = .ok t)
    {id n : Nat} (sp : sponsorID tx = some id)
    (funded : (s.backers id).bind Backer.remaining = some n) :
    0 < n ∧ (t.backers id).bind Backer.remaining = some (n-1) := by
  obtain ⟨_,check,page,_,rfl⟩ := replace_iff.mp ok
  obtain ⟨b,h,_,ne,_⟩ := (reserve_sponsored sp).mp check
  have available := (release_no_refund s id).trans funded
  simp [h] at available
  simp [install,changeCounts,sp,h,adjustBacker,available]
  exact Nat.pos_of_ne_zero (fun eq => ne (by rw [available,eq]))



theorem run_iff :
    run v d c tx before s r = .ok t ↔ admission c tx before r = 0 ∧
      changes v d tx s before.account.row.balance (due c tx before r) r = .ok t := by
  simp [run,CommonStages.ite_eq_iff]

theorem run_regular_iff :
    run v d c tx before s (.regular k) = .ok t ↔
      admission c tx before (.regular k) = 0 ∧
      ∃ n, due c tx before (.regular k) = some n ∧
        (k = none → disabled s = true → s.list ≠ none) ∧
        t = {mark s n with regular := k} := by
  rw [run_iff]
  cases h : due c tx before (.regular k) <;> simp [changes,h,regular_iff]

theorem run_signers_iff :
    run v d c tx before s (.signers i) = .ok t ↔
      admission c tx before (.signers i) = 0 ∧
      ∃ op, SignerPolicy.parse tx.src i = .ok op ∧
        listApply v d tx s before.account.row.balance op = .ok t := by
  rw [run_iff]
  cases h : SignerPolicy.parse tx.src i <;> simp [changes,h]

theorem successful (ok : run v d c tx before s r = .ok t) :
    tx.delegate = none ∧ sign c tx before = .success ∧ alternative t := by
  obtain ⟨flightOk,_,_,_,auth,_⟩ :=
    (admission_iff ..).mp (run_iff.mp ok).1
  refine ⟨no_delegate flightOk,auth,?_⟩
  cases r with
  | regular k =>
    obtain ⟨_,n,_,h⟩ := run_regular_iff.mp ok
    exact (regular_post ((regular_iff (m := n)).mpr h)).2.2.2.2
  | signers input =>
    obtain ⟨_,op,_,h⟩ := run_signers_iff.mp ok
    cases op with
    | destroy => exact (destroy_post h).2.2
    | replace p => exact (replace_post h).2.1

theorem no_self_regular (ok : run v d c tx before s (.regular k) = .ok t) :
    t.regular ≠ some tx.src := by
  obtain ⟨gate,n,_,_,rfl⟩ := run_regular_iff.mp ok
  have spec := ((CommonFlight.invoke_iff ..).mp ((admission_iff ..).mp gate).1).2.2.2.2.1
  simpa [specific] using spec

theorem rejected (fail : admission c tx before r ≠ 0) :
    run v d c tx before s r = .error (admission c tx before r) := by
  simp [run,fail]

theorem old_directory_failure (bad : canRemove d s = false) :
    listApply v d tx s preFee (.replace p) = .error (-195) := by simp [listApply,bad]

theorem full_directory (removed : canRemove d s = true)
    (funded : reserveCode v tx (release s) preFee = 0) (full : d.add = none) :
    listApply v d tx s preFee (.replace p) = .error 121 := by
  simp [listApply,removed,funded,full]

theorem cannot_destroy_absent (locked : disabled s = true)
    (absent : s.regular = none) (noList : s.list = none) :
    listApply v d tx s preFee .destroy = .error 130 ∧ release s = s := by
  exact ⟨last_list.mpr ⟨locked,absent⟩,by simp [release,noList]⟩

theorem ordinary_mode (free : disabled s = false) (noList : s.list = none) :
    listApply v d tx s preFee .destroy = .ok s := by
  simp [listApply,free,canRemove,noList,release]



theorem nonzero_minimum {q : LoadCharge.Load} {fee : Int}
    (positive : 0 < fee) (limit : fee < 2^63) (floor : 256 ≤ LoadCharge.factor q) :
    LoadCharge.scale q fee ≠ some 0 := by
  intro eq
  have bound := ((LoadCharge.scale_exact q (Int.le_of_lt positive) limit).mp eq).2.2.2
  have ge : 256 * 1 ≤ LoadCharge.factor q * fee.toNat := Nat.mul_le_mul floor (by omega)
  omega

theorem only_waiver (feePos : 0 < c.schedule.base)
    (limit : base c.schedule c.derive tx before (.regular k) < 2^63)
    (floor : 256 ≤ LoadCharge.factor c.load) :
    due c tx before (.regular k) = some 0 ↔
      PaymentPacket.keyOK (tx.sig.key.getD []) = true ∧
      c.derive (tx.sig.key.getD []) = tx.src ∧ spent before = false := by
  rw [← waiver _ _ _ _ _ feePos]
  constructor
  · intro good
    have pos : 0 < normal c.schedule tx := by
      rw [normal,CommonStages.base_algebra]
      exact Int.mul_pos (by omega) feePos
    by_cases zero : base c.schedule c.derive tx before (.regular k) = 0
    · exact zero
    have gt : 0 < base c.schedule c.derive tx before (.regular k) := by
      simp only [base] at zero ⊢
      split <;> simp_all
    exact (nonzero_minimum gt limit floor good).elim
  · intro zero
    rw [due,zero,scale_free]

theorem batch_fee (batch : c.tapBatch = true) {paid : Int} (amount : tx.fee = some paid) :
    fee c tx s r = 0 ↔ paid = 0 := by
  simp [fee,batch,amount,CommonStages.batch_iff]

theorem ordinary_fee (ordinary : c.tapBatch = false) (sender : tx.delegate = none)
    (solo : c.sponsor = none) (balance : c.payerRow = some (.account s.account.row.balance 0))
    {paid dueNow : Int} (amount : tx.fee = some paid) (legal : NativeWire.legal true paid)
    (funds : 0 ≤ s.account.row.balance)
    (scale : c.openView = true → due c tx s r = some dueNow) :
    fee c tx s r = 0 ↔ paid ≤ s.account.row.balance ∧
      (c.openView = true → dueNow ≤ paid) := by
  have own := (show CommonStages.spendable (.account tx.src) c.payerRow =
      .ok s.account.row.balance by rw [balance]; rfl)
  cases opened : c.openView
  · simp only [fee,ordinary,opened,amount,sender,solo,CommonStages.getFeePayer]
    simp [CommonStages.fee_decision legal funds own,CommonStages.funds_success]
  · simp only [fee,ordinary,opened,amount,sender,solo,CommonStages.getFeePayer,scale opened]
    simp [CommonStages.fee_decision legal funds own,CommonStages.funds_success,
      CommonStages.ite_eq_iff,and_comm]

/-- Special case without tickets, prior ID, signer recursion or sponsor.
    The source and fee row are observations of the same account. -/
def ordinaryChecks (c : Checks) (s : State) (sequence : Nat) (seen : Bool) : Checks :=
  {c with
    ctx := {c.ctx with dry := false,parent := false}
    sponsor := none
    sponsorSign := none
    sequence := CommonStages.checkSeqProxy (some s.account.row.sequence) sequence none false false false
    prior := CommonStages.checkPriorTxAndLastLedger (some none) none 0 none seen
    tapBatch := false
    payerRow := some (.account s.account.row.balance 0)}

def debit (s : State) (seq : Nat) (paid : Int) : State :=
  {s with account := {s.account with row :=
    {s.account.row with sequence := (seq+1) % 2^32,balance := s.account.row.balance - paid}}}

def execute (v : AccountCreation.View) (d : Directory) (c : Checks) (tx : CommonFlight.Tx)
    (s : State) (seq : Nat) (seen : Bool) (r : Request) :=
  run v d (ordinaryChecks c s seq seen) tx s (debit s seq (tx.fee.getD 0)) r

theorem ordinary_guard {seq : Nat} {seen : Bool} {id : Nat} (ok : execute v d c tx s seq seen r = .ok t)
    (signer : derived c.derive tx = some id) (single : tx.sig.signers = none) :
    seq = s.account.row.sequence ∧ seen = false ∧
    (s.regular = some id ∨ disabled s = false ∧ tx.src = id) ∧ alternative t := by
  obtain ⟨_,seqOk,prior,_,auth,_⟩ := (admission_iff ..).mp (run_iff.mp ok).1
  have h : sign (ordinaryChecks c s seq seen) tx s = .success := auth
  refine ⟨?_,?_,(single_gate (c := ordinaryChecks c s seq seen) rfl rfl single rfl signer).mp h,(successful ok).2.2⟩
  · simp [ordinaryChecks,CommonStages.checkSeqProxy,CommonStages.ite_eq_iff] at seqOk
    exact seqOk.symm
  · simpa [ordinaryChecks,CommonStages.prior_success] using prior



theorem change_preserves {minimum : Option Int}
    (ok : changes v d tx s preFee minimum r = .ok t) :
    t.account.row.balance = s.account.row.balance ∧
      t.account.row.sequence = s.account.row.sequence ∧ owner t = owner s := by
  cases r with
  | regular k =>
    cases h : minimum with
    | none => simp [changes,h] at ok
    | some n =>
      simp only [changes,h] at ok
      rw [(regular_iff.mp ok).2]
      unfold mark
      split <;> exact ⟨rfl,rfl,rfl⟩
  | signers i =>
    cases h : SignerPolicy.parse tx.src i with
    | error => simp [changes,h] at ok
    | ok op =>
      simp only [changes,h] at ok
      cases op with
      | destroy =>
        rw [(destroy_iff.mp ok).2.2]
        cases old : s.list <;> simp [release,old,changeCounts,adjust,owner]
      | replace cfg =>
        obtain ⟨_,_,page,_,rfl⟩ := replace_iff.mp ok
        cases old : s.list <;> simp [install,release,old,changeCounts,adjust,owner]

theorem sequence_fee {seq : Nat} {seen : Bool} {paid : Int}
    (ok : execute v d c tx s seq seen r = .ok t) (amount : tx.fee = some paid)
    (fit : seq + 1 < 2^32) :
    t.account.row.balance + paid = s.account.row.balance ∧
      t.account.row.sequence = seq + 1 ∧ owner t = owner s := by
  obtain ⟨balance,sequence,name⟩ := change_preserves (run_iff.mp ok).2
  rw [balance,sequence,name]
  simp [debit,amount,Nat.mod_eq_of_lt fit,owner]

def signerIndexInput (src : Nat) : SHAMap.Blob :=
  [0,83] ++ Finality.be 20 src ++ Finality.be 4 0

theorem index_width (src : Nat) : (signerIndexInput src).length = 26 := by
  simp [signerIndexInput]

theorem index_unique {a b : Nat} (ha : a < 2^160) (hb : b < 2^160)
    (same : signerIndexInput a = signerIndexInput b) : a = b := by
  simp [signerIndexInput] at same
  exact Finality.be_unique ha hb same

/-- A synthetic open view. Key derivation, signatures, eligibility and
    directory outcomes are stipulated here, for non-vacuity only. -/
def exampleState : State := {account := {row := ⟨1,0,7,0,2000,0,SHAMap.zeroDigest⟩}}
def exampleView : AccountCreation.View := ⟨⟨1000,200⟩,17,false⟩
def exampleDir : Directory := ⟨fun _ => true,some 4,true⟩
def exampleChecks : Checks :=
  ⟨{validity := .valid},true,⟨10,1000,200,0,0,0⟩,⟨256,256,256,false⟩,fun _ => 1,
    [],fun _ => none,none,none,none,.success,.success,true,false⟩

def resultCode : Except Int State → Int
  | .ok _ => 0
  | .error e => e

def trial (s : State) (seq : Nat) (paid : Int) (req : Request) :=
  let tx : CommonFlight.Tx := {src := 1,fee := some paid, sig := {key := some (2 :: List.replicate 32 3),signature := some [1]}}
  execute exampleView exampleDir exampleChecks tx s seq false req

def keyThenList : Except Int State := do
  let x ← trial exampleState 7 0 (.regular (some 2))
  let y ← trial x 8 10 (.signers ⟨3,some [⟨4,2,none⟩,⟨3,1,none⟩],true⟩)
  let z ← trial y 9 10 (.regular none)
  trial z 10 10 (.signers ⟨0,none,true⟩)

theorem trial_success : resultCode keyThenList = 0 ∧
    (match keyThenList with
     | .error _ => False
     | .ok a => a.account.row.balance = 1970 ∧ a.account.row.sequence = 11 ∧
       a.account.row.owners = 0 ∧ a.list.isNone = true ∧ a.regular = none ∧ spent a = true) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem trial_rejections :
    resultCode (trial exampleState 7 0 (.regular (some 1))) = -289 ∧
    resultCode (trial exampleState 7 0 (.signers ⟨0,none,true⟩)) = -394 ∧
    resultCode (trial exampleState 7 10
      (.signers ⟨2,some [⟨3,1,none⟩,⟨3,1,none⟩],true⟩)) = -272 ∧
    resultCode (trial exampleState 7 10 (.signers ⟨2,some [⟨3,1,none⟩],true⟩)) = -271 ∧
    resultCode (trial exampleState 7 10 (.signers ⟨1,some [⟨3,0,none⟩],true⟩)) = -270 := by
  decide

#print axioms successful
#print axioms installed_authority
#print axioms consumes_capacity
#print axioms only_waiver
#print axioms sequence_fee
#print axioms trial_success


end XRPL.KeyManagement
