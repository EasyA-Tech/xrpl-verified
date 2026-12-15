import CommonFlight
import StoredPolicy
import TreeInsert

/-! Direct native XRP Payment into a missing AccountRoot, with or without
    tfSponsorCreatedAccount. Only the modeled local effects are returned. -/
namespace XRPL.AccountCreation
open SHAMap
open RootCodec (Row)
open StoredPolicy (Fees)

def maxCount : Nat := 2^32 - 1

/-- Required fields plus the four sponsorship fields relevant here.
    Zero default counters represent absent fields. -/
structure Account where
  row : Row
  sponsor : Option Nat := none
  sponsoredOwners : Nat := 0
  sponsoringOwners : Nat := 0
  sponsoringAccounts : Nat := 0

structure Valid (a : Account) : Prop where
  row : RootCodec.Valid a.row
  sponsor : ∀ n, a.sponsor = some n → NativeWire.goodID n
  sponsoredOwners : a.sponsoredOwners ≤ a.row.owners
  sponsoringOwners : a.sponsoringOwners ≤ maxCount
  sponsoringAccounts : a.sponsoringAccounts ≤ maxCount

structure View where
  fees : Fees
  height : Nat
  enabled : Bool

structure Payment where
  src : Nat
  dst : Nat
  amount : Int
  fee : Int
  payer : Nat
  sponsored : Bool

def payer (tx : CommonFlight.Tx) : Nat :=
  match tx.sponsor with
  | some id => if tx.sponsorFlags.getD 0 &&& 1 != 0 then id else tx.delegate.getD tx.src
  | none => tx.delegate.getD tx.src

def flag (flags : Nat) : Bool := flags &&& 0x80000 != 0

def terms (tx : CommonFlight.Tx) (dst : Nat) (amount : Int) : Payment :=
  ⟨tx.src,dst,amount,tx.fee.getD (-1),payer tx,flag tx.flags⟩

def ordinary (p : PaymentPacket.Packet) : Payment :=
  ⟨p.src,p.dst,p.amount,p.fee,p.src,false⟩

/-- The tfSponsorCreatedAccount fragment of Payment::preflight. -/
def sponsorGate (enabled : Bool) (flags : Nat) (sendMax paths native : Bool) : Int :=
  if !flag flags then 0 else if !enabled then -273
  else if flags &&& 0x70000 != 0 then -276
  else if sendMax || paths then -277 else if !native then -298 else 0

/-- Remaining common and field checks are assumed. Native amount, no
    DeliverMin, SendMax, Paths, DomainID, credentials or unrelated flags. -/
def preflight (v : View) (p : Payment) : Int :=
  if p.sponsored && !v.enabled then -273
  else if p.amount.natAbs > 10^17 then -298 else if p.dst = 0 then -278
  else if p.amount ≤ 0 then -298 else if p.src = p.dst then -275 else 0

def preclaim (v : View) (p : Payment) : Int :=
  if p.amount < (v.fees.baseReserve : Int) && !p.sponsored then 125 else 0

/-- Existing destination alternative, on the same restricted field set. -/
def existing (p : Payment) (tagRequired : Bool) : Int :=
  if p.sponsored then 200 else if tagRequired then 143 else 0

def ownerDelta (a : Account) : Int :=
  min (2^31-1) (max (-(2^31)) ((a.sponsoringOwners : Int) - a.sponsoredOwners))

def owners (a : Account) : Nat :=
  min maxCount ((a.row.owners : Int) + ownerDelta a).toNat

def accounts (a : Account) : Nat :=
  min maxCount ((if a.sponsor.isSome then 0 else 1) + a.sponsoringAccounts)

def reserve (v : View) (a : Account) : Int :=
  let n := if v.enabled then accounts a else 1
  let m := if v.enabled then owners a else a.row.owners
  ↑(v.fees.baseReserve * n + v.fees.ownerIncrement * m)

def bump (p : Payment) (a : Account) : Account :=
  if p.sponsored then {a with sponsoringAccounts := a.sponsoringAccounts + 1} else a

def minimum (v : View) (p : Payment) (a : Account) : Int :=
  let r := reserve v (bump p a)
  if p.payer = p.src then max r p.fee else r

/-- The parameter a is the source after sequence and fee processing.
    preFee is the saved original source balance. -/
def application (v : View) (p : Payment) (preFee : Int) (source : Option Account) : Int :=
  match source with
  | none => -192
  | some a =>
    if p.sponsored && a.sponsoringAccounts == maxCount then 144
    else if preFee < p.amount + minimum v p a then 104 else 0

def code (v : View) (p : Payment) (preFee : Int) (source : Option Account) : Int :=
  CommonFlight.first [preflight v p,preclaim v p,application v p preFee source]

def initial (v : View) (p : Payment) (a : Account) : Account :=
  {row := ⟨p.dst,0,v.height,0,0,0,zeroDigest⟩
   sponsor := if p.sponsored then some a.row.address else none}

structure Pair where
  source : Account
  destination : Account

/-- The view immediately after the insertion and before the funding test. -/
def pending (v : View) (p : Payment) (a : Account) : Pair :=
  ⟨bump p a,initial v p a⟩

def transfer (p : Payment) (pair : Pair) : Pair :=
  let x := pair.source
  let y := pair.destination
  ⟨{x with row := {x.row with balance := x.row.balance - p.amount}},
   {y with row := {y.row with balance := y.row.balance + p.amount, flags := RootEffects.clearPassword y.row.flags}}⟩

def effect (v : View) (p : Payment) (a : Account) : Pair :=
  transfer p (pending v p a)

/-- This returns successful local writes only. The outer engine chooses
    the disposition of tentative writes on any failure. -/
def step (v : View) (p : Payment) (preFee : Int) (a : Account) : Except Int Pair :=
  let result := code v p preFee (some a)
  if result = 0 then .ok (effect v p a) else .error result

def threaded (v : View) (id : Digest) (a : Account) : Account :=
  {a with row := RootEffects.thread a.row id v.height}

def charge (p : Payment) : Int :=
  if p.payer = p.src then p.fee else 0


variable {v : View} {p : Payment} {a : Account} {preFee : Int} {out : Pair}

theorem terms_ordinary (x : PaymentPacket.Packet) (zeroID : Bool) :
    terms (CommonFlight.paymentTx x zeroID) x.dst x.amount = ordinary x := by
  simp [terms,payer,flag,CommonFlight.paymentTx,ordinary]

theorem sponsor_gate_iff (enabled : Bool) (flags : Nat) (sendMax paths native : Bool) :
    sponsorGate enabled flags sendMax paths native = 0 ↔
    (flag flags = true → enabled = true ∧ flags &&& 0x70000 = 0 ∧
      sendMax = false ∧ paths = false ∧ native = true) := by
  cases h : flag flags <;> simp [sponsorGate,h,CommonFlight.choose_iff,and_assoc]

theorem preflight_iff :
    preflight v p = 0 ↔ (p.sponsored = true → v.enabled = true) ∧
      NativeWire.legal false p.amount ∧ p.dst ≠ 0 ∧ p.src ≠ p.dst := by
  simp [preflight,CommonFlight.choose_iff,NativeWire.legal]
  omega

theorem preclaim_iff :
    preclaim v p = 0 ↔ p.sponsored = true ∨ (v.fees.baseReserve : Int) ≤ p.amount := by
  cases h : p.sponsored <;> simp [preclaim,h]

theorem reserve_nonnegative (v : View) (a : Account) : 0 ≤ reserve v a := by
  unfold reserve
  exact Int.ofNat_zero_le _

theorem funded :
    p.amount + minimum v p a ≤ preFee ↔
      p.amount + reserve v (bump p a) ≤ preFee ∧
      p.amount + charge p ≤ preFee := by
  have nn := reserve_nonnegative v (bump p a)
  by_cases h : p.payer = p.src <;> simp [minimum,charge,h] <;> omega

theorem application_iff :
    application v p preFee (some a) = 0 ↔
    (p.sponsored = true → a.sponsoringAccounts ≠ maxCount) ∧
      p.amount + reserve v (bump p a) ≤ preFee ∧ p.amount + charge p ≤ preFee := by
  simp [application,CommonFlight.choose_iff,funded]

def Admissible (v : View) (p : Payment) (preFee : Int) (a : Account) : Prop :=
  (p.sponsored = true → v.enabled = true) ∧
    NativeWire.legal false p.amount ∧ p.dst ≠ 0 ∧ p.src ≠ p.dst ∧
    (p.sponsored = true ∨ (v.fees.baseReserve : Int) ≤ p.amount) ∧
    (p.sponsored = true → a.sponsoringAccounts ≠ maxCount) ∧
    p.amount + reserve v (bump p a) ≤ preFee ∧ p.amount + charge p ≤ preFee

theorem code_iff : code v p preFee (some a) = 0 ↔ Admissible v p preFee a := by
  simp [code,CommonFlight.first_iff,Admissible,preflight_iff,preclaim_iff,
    application_iff,and_assoc]

theorem step_iff : step v p preFee a = .ok out ↔
    Admissible v p preFee a ∧ out = effect v p a := by
  simp [step,CommonFlight.choose_iff,code_iff]
  exact fun _ => eq_comm

theorem overflow (sponsored : p.sponsored = true) (cap : a.sponsoringAccounts = maxCount) :
    application v p preFee (some a) = 144 := by
  simp [application,sponsored,cap]

theorem unfunded (room : p.sponsored = true → a.sponsoringAccounts ≠ maxCount)
    (poor : preFee < p.amount + minimum v p a) :
    application v p preFee (some a) = 104 := by
  simpa [application,poor] using room



theorem guarded_source (h : Admissible v p preFee a) (valid : Valid a)
    (s : p.sponsored = true) :
    v.enabled = true ∧ a.sponsoringAccounts < maxCount :=
  ⟨h.1 s,Nat.lt_of_le_of_ne valid.sponsoringAccounts (h.2.2.2.2.2.1 s)⟩

/-- Unsigned intermediate of confineOwnerCount followed by both clamps. -/
def confined (current : Nat) (delta : Int) : Nat :=
  let wrap := (((current : Int) + delta) % 2^32).toNat
  if 0 < delta then if wrap < current then maxCount else wrap
  else if current < wrap then 0 else wrap

theorem confined_eq (n : Nat) (d : Int) (hn : n ≤ maxCount)
    (lo : -(2^31) ≤ d) (hi : d < 2^31) :
    confined n d = min maxCount ((n : Int) + d).toNat := by
  unfold confined maxCount at *
  dsimp only
  split <;> split <;> omega

theorem owners_confined (h : Valid a) : owners a = confined a.row.owners (ownerDelta a) := by
  have b := h.row.owners
  symm
  apply confined_eq
  · unfold maxCount
    omega
  · unfold ownerDelta
    omega
  · unfold ownerDelta
    omega

theorem owner_formula (h : Valid a)
    (lo : -(2^31) ≤ (a.sponsoringOwners : Int) - a.sponsoredOwners)
    (hi : (a.sponsoringOwners : Int) - a.sponsoredOwners < 2^31)
    (safe : a.row.owners - a.sponsoredOwners + a.sponsoringOwners ≤ maxCount) :
    owners a = a.row.owners - a.sponsoredOwners + a.sponsoringOwners := by
  have own := h.sponsoredOwners
  unfold owners ownerDelta
  omega

theorem bumped (p : Payment) (a : Account) :
    (bump p a).row = a.row ∧ (bump p a).sponsor = a.sponsor ∧
    (bump p a).sponsoredOwners = a.sponsoredOwners ∧
    (bump p a).sponsoringOwners = a.sponsoringOwners ∧
    (bump p a).sponsoringAccounts = a.sponsoringAccounts + p.sponsored.toNat ∧
    owners (bump p a) = owners a := by
  cases s : p.sponsored <;> simp [bump,s,owners,ownerDelta]

theorem count_change (s : p.sponsored = true) :
    accounts (bump p a) = if accounts a < maxCount then accounts a + 1 else maxCount := by
  simp [accounts,bump,s]
  split <;> split <;> omega

theorem reserve_change (enabled : v.enabled = true) (s : p.sponsored = true) :
    reserve v (bump p a) = reserve v a +
      (if accounts a < maxCount then v.fees.baseReserve else 0 : Int) := by
  have unchanged := (bumped p a).2.2.2.2.2
  simp only [reserve,enabled,if_true,unchanged,count_change s]
  split
  · simp [Nat.mul_add,Int.mul_add]
    omega
  · rename_i exhausted
    have eq : accounts a = maxCount := Nat.le_antisymm (Nat.min_le_left ..) (Nat.ge_of_not_lt exhausted)
    rw [eq,Int.add_zero]

theorem plain_reserve (v : View) (r : Row) (valid : RootCodec.Valid r) :
    reserve v {row := r} = StoredPolicy.reserve v.fees r := by
  have cap := valid.owners
  have h : owners {row := r} = r.owners := by
    simp [owners,ownerDelta,maxCount]
    omega
  have n : accounts {row := r} = 1 := by simp [accounts,maxCount]; decide
  simp [reserve,n,h,StoredPolicy.reserve]

theorem arithmetic (fee : NativeWire.legal true p.fee)
    (amount : NativeWire.legal false p.amount)
    (safe : p.amount + reserve v (bump p a) < 2^63) :
    0 ≤ p.amount + minimum v p a ∧ p.amount + minimum v p a < 2^63 ∧
    reserve v (bump p a) < 2^63 := by
  have nn := reserve_nonnegative v (bump p a)
  simp [NativeWire.legal] at fee amount
  dsimp only [minimum]
  split <;> omega



theorem new_fields (v : View) (p : Payment) (a : Account) :
    (effect v p a).destination =
      {row := ⟨p.dst,0,v.height,0,p.amount,0,zeroDigest⟩
       sponsor := if p.sponsored then some a.row.address else none} := by
  simp [effect,transfer,pending,initial,RootEffects.clearPassword]

theorem recipient_controls (v : View) (p : Payment) (a : Account) :
    StoredPolicy.tagRequired (initial v p a).row = false ∧
    StoredPolicy.restricted (initial v p a).row = false ∧
    RootCodec.project (initial v p a).row = ⟨0,v.height,false⟩ := by
  simp [StoredPolicy.tagRequired,StoredPolicy.restricted,RootCodec.project,initial]

theorem source_fields (v : View) (p : Payment) (a : Account) :
    (effect v p a).source =
      {a with row := {a.row with balance := a.row.balance - p.amount}, sponsoringAccounts := a.sponsoringAccounts + p.sponsored.toNat} := by
  cases s : p.sponsored <;> simp [effect,transfer,pending,bump,s]

theorem conservation (success : step v p preFee a = .ok out)
    (debit : a.row.balance = preFee - charge p) :
    out.source.row.balance + out.destination.row.balance + charge p = preFee := by
  rw [(step_iff.mp success).2,source_fields,new_fields]
  dsimp only
  omega

theorem destination_bound (success : step v p preFee a = .ok out) :
    reserve v out.destination ≤ out.destination.row.balance ∧
      (out.destination.row.balance < (v.fees.baseReserve : Int) →
        p.sponsored = true ∧ v.enabled = true ∧ 1 ≤ out.destination.row.balance) := by
  obtain ⟨⟨amend,pos,_,_,funds,_⟩,rfl⟩ := step_iff.mp success
  simp [NativeWire.legal] at pos
  have zero : owners (effect v p a).destination = 0 := by
    rw [new_fields]
    rfl
  unfold reserve
  rw [zero,new_fields]
  cases s : p.sponsored
  · simp [s] at funds
    cases h : v.enabled <;>
      simp [reserve,accounts,owners,ownerDelta,s,maxCount,h,Nat.min_def] <;> omega
  · simp [reserve,accounts,owners,ownerDelta,s,maxCount,amend s,Nat.min_def]
    omega

theorem valid_effect (success : step v p preFee a = .ok out) (valid : Valid a)
    (dst : p.dst < 2^160) (height : v.height < 2^32)
    (debit : a.row.balance = preFee - charge p) :
    Valid out.source ∧ Valid out.destination := by
  obtain ⟨ok,rfl⟩ := step_iff.mp success
  obtain ⟨_,pos,ne,_,_,guard,_,fund⟩ := ok
  have count := valid.sponsoringAccounts
  have cap := valid.row.balance
  simp [NativeWire.legal] at pos
  rw [source_fields,new_fields]
  refine ⟨⟨⟨valid.row.address,valid.row.flags,valid.row.sequence,valid.row.owners,?_,
      valid.row.previousLedger⟩,valid.sponsor,valid.sponsoredOwners,valid.sponsoringOwners,?_⟩,
    ⟨⟨⟨Nat.pos_of_ne_zero ne,dst⟩,by simp,height,by simp,?_,by simp⟩,?_,
      Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩⟩
  · dsimp only; omega
  · dsimp only
    cases s : p.sponsored
    · exact count
    · exact Nat.lt_of_le_of_ne count (guard s)
  · exact ⟨Int.le_of_lt pos.1,pos.2⟩
  · intro n h
    cases s : p.sponsored <;> simp [s] at h
    rw [← h]
    exact valid.row.address

/-- SponsorshipAccountCountMatchesField on these two root changes. -/
theorem sponsor_delta (success : step v p preFee a = .ok out) :
    (out.source.sponsoringAccounts : Int) - a.sponsoringAccounts +
        out.destination.sponsoringAccounts =
      (out.source.sponsor.isSome.toNat : Int) - a.sponsor.isSome.toNat +
        out.destination.sponsor.isSome.toNat := by
  rw [(step_iff.mp success).2,source_fields,new_fields]
  cases p.sponsored <;> simp <;> omega

/-- The two roots contribute no sponsored *object* count. -/
theorem owners_delta (success : step v p preFee a = .ok out) (valid : Valid a) :
    (out.source.sponsoredOwners : Int) - a.sponsoredOwners + out.destination.sponsoredOwners = 0 ∧
    (out.source.sponsoringOwners : Int) - a.sponsoringOwners + out.destination.sponsoringOwners = 0 ∧
    out.source.sponsoredOwners ≤ out.source.row.owners ∧
    out.destination.sponsoredOwners ≤ out.destination.row.owners := by
  rw [(step_iff.mp success).2,source_fields,new_fields]
  simp [valid.sponsoredOwners]



/-- Specialization with ordinary sequence consumption and fee taken from
    a source carrying required fields only. -/
def prepared (x : Row) (q : PaymentPacket.Packet) : Account :=
  {row := RootEffects.debit x q q.fee}

theorem ordinary_iff {x : Row} {q : PaymentPacket.Packet} (valid : RootCodec.Valid x)
    (packet : PaymentPacket.Valid q) :
    code v (ordinary q) x.balance (some (prepared x q)) = 0 ↔
      (v.fees.baseReserve : Int) ≤ q.amount ∧
      q.amount + max (StoredPolicy.reserve v.fees x) q.fee ≤ x.balance := by
  have nz := Nat.ne_of_gt packet.dst.1
  have eq : reserve v (bump (ordinary q) (prepared x q)) = StoredPolicy.reserve v.fees x := by
    rw [← plain_reserve v x valid]
    rfl
  rw [code_iff,Admissible,eq,StoredPolicy.funded]
  simp [ordinary,charge,nz,packet.distinct,packet.amount]

theorem ordinary_after (v : View) (id : Digest) (x : Row) (q : PaymentPacket.Packet) :
    threaded v id (effect v (ordinary q) (prepared x q)).source =
      {row := RootEffects.sent x q id v.height} ∧
    threaded v id (effect v (ordinary q) (prepared x q)).destination =
      {row := ⟨q.dst,0,v.height,0,q.amount,v.height,id⟩} := by
  rw [new_fields,source_fields]
  exact ⟨rfl,rfl⟩

def countField (tag : Fin 256) (n : Nat) : Blob :=
  if n = 0 then [] else [0x20,tag] ++ (RootCodec.word 4 n).toList

def stamp : Option Nat → Blob
  | none => []
  | some n => [0x80,27,20] ++ (RootCodec.word 20 n).toList

def counters (a : Account) : Blob :=
  countField 70 a.sponsoredOwners ++ countField 71 a.sponsoringOwners ++
    countField 72 a.sponsoringAccounts

/-- No fields in this profile besides those named in Account and Row. -/
def encode (a : Account) : Blob :=
  let core := RootCodec.encode a.row
  core.take 23 ++ counters a ++ core.drop 23 ++ stamp a.sponsor

theorem codes : Codec.field 2 70 = [0x20,70] ∧ Codec.field 2 71 = [0x20,71] ∧
    Codec.field 2 72 = [0x20,72] ∧ Codec.field 8 27 = [0x80,27] ∧ Codec.vl 20 = [20] := by
  decide

theorem plain_bytes (x : Row) (sp : Option Nat) :
    encode {row := x,sponsor := sp} = RootCodec.encode x ++ stamp sp := by
  simp [encode,counters,countField]

theorem count_width (tag : Fin 256) (n : Nat) :
    (countField tag n).length = if n = 0 then 0 else 6 := by
  by_cases h : n = 0 <;> simp [countField,h]

theorem length_stamp (sp : Option Nat) :
    (stamp sp).length = if sp.isSome then 23 else 0 := by
  cases sp <;> simp [stamp]

theorem length_encode (a : Account) :
    (encode a).length = 87 + (counters a).length + (stamp a.sponsor).length := by
  simp [encode,RootCodec.length_encode]
  omega

theorem new_bytes (v : View) (p : Payment) (a : Account) (id : Digest) :
    let dst := threaded v id (effect v p a).destination
    encode dst = RootCodec.encode ⟨p.dst,0,v.height,0,p.amount,v.height,id⟩ ++
        (if p.sponsored then stamp (some a.row.address) else []) ∧
      (encode dst).length = if p.sponsored then 110 else 87 := by
  rw [new_fields]
  cases s : p.sponsored <;> simp [threaded,RootEffects.thread,plain_bytes,stamp,
    RootCodec.length_encode]



def payload (v : View) (id : Digest) (a : Account) := encode (threaded v id a)

def writes (v : View) (id : Digest) (src dst : Key) (out : Pair) : List Mutation.Edit :=
  [.update src (payload v id out.source),.insert dst (payload v id out.destination)]

def applyWrites (v : View) (id : Digest) (src dst : Key) (out : Pair)
    (t : Tree) : Option Tree := do
  let u ← TreeUpdate.update t src (payload v id out.source)
  TreeInsert.insert u dst (payload v id out.destination)

theorem apply_eq (v : View) (id : Digest) (src dst : Key) (out : Pair) (t : Tree) :
    applyWrites v id src dst out t = Mutation.commit t (writes v id src dst out) := by
  simp only [applyWrites,TreeUpdate.update_apply,TreeInsert.insert_eq,writes,Mutation.commit]
  cases Mutation.applyEdit t (.update src (payload v id out.source)) with
  | none => rfl
  | some u =>
    simp

theorem applied {t : Tree} {src dst : Key} {before : Blob}
    (id : Digest) (ok : Mutation.canonical t)
    (old : TreeUpdate.get t src = some before) (fresh : TreeUpdate.get t dst = none)
    (success : step v p preFee a = .ok out) :
    ∃ u, Mutation.canonical u ∧
      applyWrites v id src dst out t = some u ∧
      (∀ ops, (writes v id src dst out).Perm ops → Mutation.commit t ops = some u) ∧
      TreeUpdate.get u src = some (payload v id out.source) ∧
      TreeUpdate.get u dst = some (payload v id out.destination) ∧
      (∀ q, q ≠ src → q ≠ dst → TreeUpdate.get u q = TreeUpdate.get t q) ∧
      (p.sponsored = true → (payload v id out.destination).length = 110) ∧
      (p.sponsored = false → (payload v id out.destination).length = 87) := by
  rw [TreeUpdate.get_eq] at old fresh
  have diff : src ≠ dst := by rintro rfl; rw [fresh] at old; contradiction
  have ready : Mutation.ready t (writes v id src dst out) := by
    simp [Mutation.ready,writes,Mutation.Edit.enabled,Mutation.Edit.key,diff,old,fresh]
  obtain ⟨u,can,runs⟩ := Mutation.journal_order ok ready
  have done := runs _ (.refl _)
  refine ⟨u,can,(apply_eq ..).trans done,runs,?_,?_,?_,?_,?_⟩
  · rw [TreeUpdate.get_eq]
    exact Mutation.committed_value (e := .update src (payload v id out.source))
      ok.1 ready.1 done (.head _)
  · rw [TreeUpdate.get_eq]
    exact Mutation.committed_value (e := .insert dst (payload v id out.destination))
      ok.1 ready.1 done (.tail _ (.head _))
  · intro q hs hd
    rw [TreeUpdate.get_eq,TreeUpdate.get_eq]
    exact Mutation.untouched ok.1 done (by simp [writes,Mutation.Edit.key,Ne.symm hs,Ne.symm hd])
  · intro h
    rw [(step_iff.mp success).2,payload,(new_bytes v p a id).2,if_pos h]
  · intro h
    rw [(step_iff.mp success).2,payload,(new_bytes v p a id).2,if_neg (by simp [h])]



def created (v : View) (id : Digest) (q : PaymentPacket.Packet) : Row :=
  ⟨q.dst,0,v.height,0,q.amount,v.height,id⟩

/-- Endpoints in the ordinary required-field profile can be read back by
    the existing independent AccountRoot parser. -/
theorem ordinary_applied {t : Tree} {src dst : Key} {x : Row} {q : PaymentPacket.Packet}
    (id : Digest) (ok : Mutation.canonical t)
    (old : TreeUpdate.getRow t src = some x) (fresh : TreeUpdate.get t dst = none)
    (packet : PaymentPacket.Valid q) (now : v.height < 2^32) (fit : q.seq + 1 < 2^32)
    (floor : (v.fees.baseReserve : Int) ≤ q.amount)
    (enough : q.amount + max (StoredPolicy.reserve v.fees x) q.fee ≤ x.balance) :
    ∃ pair u, step v (ordinary q) x.balance (prepared x q) = .ok pair ∧
      applyWrites v id src dst pair t = some u ∧ Mutation.canonical u ∧
      TreeUpdate.getRow u src = some (RootEffects.sent x q id v.height) ∧
      TreeUpdate.getRow u dst = some (created v id q) ∧
      (∀ k, k ≠ src → k ≠ dst → TreeUpdate.get u k = TreeUpdate.get t k) ∧
      (RootEffects.sent x q id v.height).balance + (created v id q).balance + q.fee =
        x.balance := by
  obtain ⟨valid,base⟩ := TreeUpdate.getRow_iff.mp old
  rw [← TreeUpdate.get_eq] at base
  have done : step v (ordinary q) x.balance (prepared x q) =
      .ok (effect v (ordinary q) (prepared x q)) :=
    step_iff.mpr ⟨code_iff.mp ((ordinary_iff valid packet).mpr ⟨floor,enough⟩),rfl⟩
  obtain ⟨u,cu,run,_,left,right,untouched,_⟩ := applied id ok base fresh done
  refine ⟨_,u,done,run,cu,?_,?_,untouched,?_⟩
  · have lo : 0 < q.amount := packet.amount.1
    have fee : 0 ≤ q.fee := packet.fee.1
    have high := ((StoredPolicy.funded _ _ _).mp enough).2
    refine TreeUpdate.getRow_iff.mpr
      ⟨RootEffects.sent_valid valid now fit (by omega) high,?_⟩
    rw [← TreeUpdate.get_eq,left,payload,(ordinary_after v id x q).1,plain_bytes]
    simp [stamp]
  · have lo : 0 < q.amount := packet.amount.1
    have validNew : RootCodec.Valid (created v id q) :=
      ⟨packet.dst,by simp [created],now,by simp [created],⟨Int.le_of_lt lo,packet.amount.2⟩,now⟩
    refine TreeUpdate.getRow_iff.mpr ⟨validNew,?_⟩
    rw [← TreeUpdate.get_eq,right,payload,(ordinary_after v id x q).2,plain_bytes]
    simp [stamp,created]
  · simp [RootEffects.sent,RootEffects.thread,RootEffects.send,created]

/-- Synthetic local examples. One drop is enough only with sponsorship.
    An increase in the number of funded accounts affects the same call. -/
theorem examples :
    let cfg : View := ⟨⟨1000,200⟩,17,true⟩
    let src : Int → Account := fun n => {row := ⟨1,0,4,0,n - 10,0,zeroDigest⟩}
    let req : Payment := ⟨1,2,1,10,1,true⟩
    code cfg req 2001 (some (src 2001)) = 0 ∧
    code cfg req 2000 (some (src 2000)) = 104 ∧
    code cfg {req with sponsored := false} 2001 (some (src 2001)) = 125 ∧
    code cfg {req with sponsored := false,amount := 1000} 2000 (some (src 2000)) = 0 ∧
    code cfg req 2001 (some {(src 2001) with sponsoringAccounts := maxCount}) = 144 ∧
    code {cfg with enabled := false} req 2001 (some (src 2001)) = -273 := by
  decide

#print axioms step_iff
#print axioms confined_eq
#print axioms reserve_change
#print axioms valid_effect
#print axioms sponsor_delta
#print axioms destination_bound
#print axioms applied
#print axioms ordinary_applied
#print axioms examples


end XRPL.AccountCreation
