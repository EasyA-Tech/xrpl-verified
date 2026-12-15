import DeleteEligibility

/-! Ordered AccountDelete application decisions, including deferred deposit
    checks, and a projected successful account transition. -/
namespace XRPL.AccountDelete
open XRPL.DeleteEligibility
open Activation (Rules enabled)
open CommonStages (ite_eq_iff)
open CredentialPolicy (Id Row Time expired)
open DeleteDirectory (clean finish)
open CommonFlight (first first_cons)

abbrev PairKey := ID × List UInt8

structure Evidence where
  now : Time
  read : Id → Option Row
  deletion : Id → Int
  -- Issuer/type pairs of the observed credential entries, for sorted-set lookup.
  pair : Id → Option PairKey
  authorized : Bool

def stale (e : Evidence) (i : Id) : Bool := (e.read i).any (expired e.now)

def removeExpired (r : Rules) (e : Evidence) : Bool → List Id → Int
  | found, [] => if found then 148 else 0
  | found, i :: ids =>
    if fix34 r && i == 0 then 144
    else if stale e i then
      if enabled r AmendmentTable.fixCleanup3_1_3.id && e.deletion i ≠ 0 then e.deletion i
      else removeExpired r e true ids
    else removeExpired r e found ids

theorem remove_iff (r : Rules) (e : Evidence) (found : Bool) (ids : List Id) :
    removeExpired r e found ids = 0 ↔ found = false ∧
    ∀ i ∈ ids, (fix34 r = true → i ≠ 0) ∧ stale e i = false := by
  induction ids generalizing found with
  | nil => simp [removeExpired,ite_eq_iff]
  | cons i ids ih =>
    rw [removeExpired,List.forall_mem_cons]
    by_cases nz : fix34 r = true ∧ i = 0
    · simp [nz.1,nz.2]
    have cond : (fix34 r = true → i ≠ 0) := fun h eq => nz ⟨h,eq⟩
    cases h : stale e i
    · simp [nz,cond,h,ih]
      exact fun _ _ => cond
    simp only [Bool.and_eq_true,beq_iff_eq,nz,if_false,h,if_true]
    split
    · rename_i a
      simp_all
    simp [ih]

theorem live_iff {r : Rules} {t : Tx} {ids : List Id}
    (wf : WellFormed r t) (field : t.credentials = some ids) (e : Evidence) :
    removeExpired r e false ids = 0 ↔ ∀ i ∈ ids, stale e i = false := by
  rw [remove_iff]
  constructor
  · exact fun h i mem => (h.2 i mem).2
  intro h
  exact ⟨rfl,fun i mem => ⟨fun fix eq => (wf.2 ids field).2.2.1 fix (eq ▸ mem),h i mem⟩⟩

def mode (t : Tx) (d : Destination) :=
  restricted d && t.src != t.dst && !d.preauthorized

def checkPairs (r : Rules) (e : Evidence) (ids : List Id) : Int :=
  if ids.any (fun i => (fix34 r && i == 0) || (e.pair i).isNone) then -192
  else if (ids.map e.pair).Nodup then (if e.authorized then 0 else 139) else -192

def Paired (e : Evidence) (ids : List Id) : Prop :=
  (∀ i ∈ ids, (e.pair i).isSome = true) ∧ (ids.map e.pair).Nodup ∧ e.authorized = true

theorem pairs_iff {r : Rules} {t : Tx} {ids : List Id} (wf : WellFormed r t)
    (field : t.credentials = some ids) (e : Evidence) :
    checkPairs r e ids = 0 ↔ Paired e ids := by
  have nozero : ∀ i ∈ ids, fix34 r = true → i ≠ 0 :=
    fun i mem fix eq => (wf.2 ids field).2.2.1 fix (eq ▸ mem)
  simp [checkPairs,Paired,ite_eq_iff]
  intro _ _
  constructor
  · intro h i mem
    have good := (h i mem).2
    cases eq : e.pair i <;> simp_all
  intro h i mem
  exact ⟨nozero i mem,fun eq => by have present := h i mem; simp [eq] at present⟩

def verify (r : Rules) (t : Tx) (d : Destination) (e : Evidence) : Int :=
  match t.credentials with
  | none => 0
  | some ids => first [removeExpired r e false ids, if mode t d then checkPairs r e ids else 0]

def Deferred (t : Tx) (d : Destination) (e : Evidence) : Prop :=
  ∀ ids, t.credentials = some ids →
    (∀ i ∈ ids, stale e i = false) ∧
    (restricted d = true → d.preauthorized = false → Paired e ids)

theorem verify_iff {r : Rules} {t : Tx} (wf : WellFormed r t) (d : Destination) (e : Evidence) :
    verify r t d e = 0 ↔ Deferred t d e := by
  cases h : t.credentials with
  | none => simp [verify,Deferred,h]
  | some ids =>
    simp only [verify,Deferred,h,first_cons,live_iff wf h e]
    simp [mode,wf.1,ite_eq_iff,pairs_iff wf h e,first]

structure Account where
  balance : Int
  flags : Word
  sponsor : Option ID := none
  -- Zero encodes absence of this SoeDefault field.
  sponsoring : Word := 0
  deriving DecidableEq, Repr

structure Apply where
  hasSource : Bool := true
  hasDestination : Bool := true
  dst : Destination
  evidence : Evidence
  directory : Directory
  -- Values observed after the associated object removals.
  srcAccount : Account
  dstAccount : Account
  hasSponsor : Bool := true
  root : Option DeleteDirectory.Root := none

def sponsorCode (a : Apply) : Int :=
  if a.srcAccount.sponsor.isSome then
    if !a.hasSponsor then -192 else if a.dstAccount.sponsoring = 0 then -192 else 0
  else 0

def SponsorOK (a : Apply) : Prop :=
  a.srcAccount.sponsor.isSome = true → a.hasSponsor = true ∧ a.dstAccount.sponsoring ≠ 0

theorem sponsor_iff (a : Apply) : sponsorCode a = 0 ↔ SponsorOK a := by
  cases h : a.srcAccount.sponsor <;> simp [sponsorCode,SponsorOK,h,ite_eq_iff]

def prior (r : Rules) (t : Tx) (a : Apply) : Int :=
  first [if !a.hasSource || !a.hasDestination then -195 else 0,
    verify r t a.dst a.evidence,clean a.directory,sponsorCode a]

/-- None denotes the modeled broken-link exception, where no TER is returned. -/
def doApply (r : Rules) (t : Tx) (a : Apply) : Option Int :=
  let code := prior r t a
  if code ≠ 0 then some code else
  match finish a.root with
  | .broken => none
  | .obligations => some 151
  | .removed | .retained => some 0

def CanApply (t : Tx) (a : Apply) : Prop :=
  a.hasSource = true ∧ a.hasDestination = true ∧ Deferred t a.dst a.evidence ∧
  (∀ e ∈ a.directory, DeleteDirectory.Erasable e) ∧ SponsorOK a ∧
  (finish a.root = .removed ∨ finish a.root = .retained)

theorem apply_iff {r : Rules} {t : Tx} (wf : WellFormed r t) (a : Apply) :
    doApply r t a = some 0 ↔ CanApply t a := by
  have step : doApply r t a = some 0 ↔ prior r t a = 0 ∧
      (finish a.root = .removed ∨ finish a.root = .retained) := by
    cases f : finish a.root <;> by_cases p : prior r t a = 0 <;> simp [doApply,p,f]
  rw [step]
  simp only [prior,CanApply,first_cons,verify_iff wf,DeleteDirectory.clean_iff,sponsor_iff]
  simp [first,ite_eq_iff,and_assoc]

/-- Common preclaim, fee and sequence processing must pass externally.
    The two views reflect their different observation points. -/
def result (r : Rules) (t : Tx) (ctx : CommonFlight.Context) (base : CommonFlight.Tx)
    (v : Snapshot) (a : Apply) : Option Int :=
  let code := first [invoke r t ctx base,preclaim r t v]
  if code ≠ 0 then some code else doApply r t a

theorem result_iff (r : Rules) (t : Tx) (ctx : CommonFlight.Context) (base : CommonFlight.Tx)
    (v : Snapshot) (a : Apply) :
    result r t ctx base v a = some 0 ↔
    invoke r t ctx base = 0 ∧ DestinationOK t v ∧ SourceOK t v ∧ CanApply t a := by
  have step : result r t ctx base v a = some 0 ↔
      first [invoke r t ctx base,preclaim r t v] = 0 ∧ doApply r t a = some 0 := by
    unfold result
    dsimp only
    split <;> simp_all
  rw [step,first_cons,first_cons]
  by_cases f : invoke r t ctx base = 0
  · have wf := ((invoke_iff ..).mp f).2.2.2.1
    simp [f,preclaim_iff wf,apply_iff wf,first,and_assoc]
  simp [f]

structure Consistent (v : Snapshot) (a : Apply) : Prop where
  sameSponsor : a.srcAccount.sponsor = v.src.sponsor
  samePolicy : a.dst = v.dst
  sameFlags : a.dstAccount.flags = a.dst.flags
  sameCredentials : a.evidence.read = v.read
  children : DeleteDirectory.Observed v.src.directory a.directory

theorem sponsor_target {r : Rules} {t : Tx} {v : Snapshot} {a : Apply}
    {ctx : CommonFlight.Context} {base : CommonFlight.Tx}
    (ok : result r t ctx base v a = some 0) (link : Consistent v a)
    (sponsor : ID) (has : a.srcAccount.sponsor = some sponsor) :
    sponsor = t.dst ∧ a.hasSponsor = true ∧ a.dstAccount.sponsoring ≠ 0 := by
  obtain ⟨_,_,s,p⟩ := (result_iff ..).mp ok
  exact ⟨s.2.2.2.1 _ (link.sameSponsor.symm.trans has),p.2.2.2.2.1 (by simp [has])⟩

theorem authorized {r : Rules} {t : Tx} {v : Snapshot} {a : Apply}
    {ctx : CommonFlight.Context} {base : CommonFlight.Tx}
    (ok : result r t ctx base v a = some 0) (link : Consistent v a)
    (need : restricted v.dst = true) (missing : v.dst.preauthorized = false) :
    ∃ ids, t.credentials = some ids ∧ ids ≠ [] ∧ Paired a.evidence ids ∧
      ∀ i ∈ ids, ∃ row, v.read i = some row ∧ row.subject = t.src.toNat ∧
        row.accepted = true ∧ expired a.evidence.now row = false := by
  obtain ⟨flight,d,_,p⟩ := (result_iff ..).mp ok
  cases field : t.credentials with
  | none => exact Bool.false_ne_true (missing.symm.trans (d.2.2.2 field need)) |>.elim
  | some ids =>
    have wf := ((invoke_iff ..).mp flight).2.2.2.1
    have grant := p.2.2.1 ids field
    rw [link.samePolicy] at grant
    refine ⟨ids,rfl,(wf.2 ids field).1,grant.2 need missing,?_⟩
    intro i mem
    obtain ⟨row,read,subj,active⟩ := d.2.2.1 i (by simp [field,mem])
    have live := grant.1 i mem
    exact ⟨row,read,subj,active,by simpa [stale,link.sameCredentials,read] using live⟩


/-- These are the staged account projections at the end of a successful
    handler. The erased source projection is needed by invariant checks. -/
structure Effect where
  erased : Account
  destination : Account
  delivered : Int
  removedRoot : Bool
  deriving DecidableEq, Repr

def rearm (remaining : Int) (flags : Word) : Word :=
  if remaining > 0 ∧ flags.getLsbD 16 then flags &&& 0xfffeffff else flags

def effect (a : Apply) : Effect :=
  let src := a.srcAccount
  let dst := a.dstAccount
  let n := src.balance
  { erased := {src with balance := src.balance - n, sponsor := none}
    destination := {dst with
      balance := dst.balance + n
      sponsoring := if src.sponsor.isSome then dst.sponsoring - 1 else dst.sponsoring
      flags := rearm n dst.flags}
    delivered := n
    removedRoot := finish a.root == .removed }

def step (r : Rules) (t : Tx) (ctx : CommonFlight.Context) (base : CommonFlight.Tx)
    (v : Snapshot) (a : Apply) : Except (Option Int) Effect :=
  let c := result r t ctx base v a
  if c = some 0 then .ok (effect a) else .error c

theorem step_iff (r : Rules) (t : Tx) (ctx : CommonFlight.Context) (base : CommonFlight.Tx)
    (v : Snapshot) (a : Apply) (out : Effect) :
    step r t ctx base v a = .ok out ↔ invoke r t ctx base = 0 ∧
    DestinationOK t v ∧ SourceOK t v ∧ CanApply t a ∧ effect a = out := by
  simp [step,ite_eq_iff,result_iff,and_assoc]

theorem rearm_bits (n : Int) (flags : Word) (i : Nat) :
    (rearm n flags).getLsbD i =
      if 0 < n ∧ i = 16 then false else flags.getLsbD i := by
  by_cases pos : 0 < n
  · by_cases bit : flags.getLsbD 16 = true
    · rw [rearm,if_pos ⟨pos,bit⟩]
      by_cases lo : i < 32
      · change ((flags &&& 0xfffeffff : Word).toNat).testBit i = _
        simp only [BitVec.toNat_and,pos,true_and]
        exact RootEffects.clear_bits flags.toNat i lo
      rw [BitVec.getLsbD_ge _ _ (by omega),BitVec.getLsbD_ge _ _ (by omega)]
      simp
    rw [rearm,if_neg (fun h => bit h.2)]
    split
    · rename_i h
      rw [h.2]
      exact Bool.eq_false_iff.mpr bit
    rfl
  simp [rearm,pos,gt_iff_lt]

theorem residual (a : Apply) :
    (effect a).erased.balance = 0 ∧ (effect a).erased.sponsor = none ∧
    (effect a).delivered = a.srcAccount.balance ∧
    (effect a).destination.balance = a.dstAccount.balance + (effect a).delivered := by
  simp [effect]

theorem zero_balance (a : Apply) (zero : a.srcAccount.balance = 0) :
    (effect a).destination.balance = a.dstAccount.balance ∧
    (effect a).destination.flags = a.dstAccount.flags ∧ (effect a).delivered = 0 := by
  simp [effect,rearm,zero]

theorem one_drop (a : Apply) (unit : a.srcAccount.balance = 1) :
    (effect a).destination.balance = a.dstAccount.balance + 1 ∧
    (effect a).destination.flags.getLsbD 16 = false ∧ (effect a).delivered = 1 := by
  simp only [effect,unit]
  rw [rearm_bits]
  simp

theorem conservation (a : Apply) :
    (effect a).erased.balance + (effect a).destination.balance =
      a.srcAccount.balance + a.dstAccount.balance := by
  simp [effect,Int.add_comm]

theorem amount_bounds (a : Apply) (src : 0 ≤ a.srcAccount.balance)
    (dst : 0 ≤ a.dstAccount.balance)
    (cap : a.srcAccount.balance + a.dstAccount.balance ≤ 10^17) :
    0 ≤ (effect a).delivered ∧ (effect a).delivered ≤ 10^17 ∧
    a.dstAccount.balance ≤ (effect a).destination.balance ∧
    (effect a).destination.balance ≤ 10^17 ∧ (effect a).destination.balance < 2^63 := by
  simp only [effect]
  omega

def baseFee (f : StoredPolicy.Fees) := f.ownerIncrement

theorem fee_balance (a : Apply) (beforeSrc beforeDst externalBefore externalAfter fee : Int)
    (srcCharge dstCharge otherCharge : Int)
    (splitFee : fee = srcCharge + dstCharge + otherCharge)
    (src : a.srcAccount.balance = beforeSrc - srcCharge)
    (dst : a.dstAccount.balance = beforeDst - dstCharge)
    (other : externalAfter = externalBefore - otherCharge) :
    (effect a).destination.balance + externalAfter + fee =
    beforeSrc + beforeDst + externalBefore := by
  simp only [effect]
  omega

theorem source_paid (a : Apply) (beforeSrc beforeDst fee : Int)
    (cost : 0 ≤ fee) (canPay : fee ≤ beforeSrc)
    (src : a.srcAccount.balance = beforeSrc - fee) (dst : a.dstAccount.balance = beforeDst) :
    (effect a).delivered = beforeSrc - fee ∧ 0 ≤ (effect a).delivered ∧
    (effect a).delivered ≤ beforeSrc ∧
    (effect a).destination.balance + fee = beforeSrc + beforeDst := by
  simp only [effect]
  omega

theorem sponsor_count {r : Rules} {t : Tx} {v : Snapshot} {a : Apply}
    {ctx : CommonFlight.Context} {base : CommonFlight.Tx}
    (ok : result r t ctx base v a = some 0) (link : Consistent v a)
    (sponsor : ID) (has : a.srcAccount.sponsor = some sponsor) :
    sponsor = t.dst ∧ (effect a).destination.sponsoring.toNat + 1 =
    a.dstAccount.sponsoring.toNat := by
  obtain ⟨target,_,nz⟩ := sponsor_target ok link sponsor has
  refine ⟨target,?_⟩
  have positive : a.dstAccount.sponsoring.toNat ≠ 0 :=
    fun h => nz (BitVec.eq_of_toNat_eq h)
  have one : (1 : Word) ≤ a.dstAccount.sponsoring := by
    rw [BitVec.le_def]
    change 1 ≤ _
    omega
  simp only [effect,has,Option.isSome_some,if_true,BitVec.toNat_sub_of_le one]
  change a.dstAccount.sponsoring.toNat - 1 + 1 = _
  omega

theorem removes_directory {r : Rules} {t : Tx} {v : Snapshot} {a : Apply}
    {ctx : CommonFlight.Context} {base : CommonFlight.Tx}
    (ok : result r t ctx base v a = some 0)
    (simple : ∀ root, a.root = some root → root.prev = root.next) :
    (effect a).removedRoot = true := by
  have done := ((result_iff ..).mp ok).2.2.2.2.2.2.2.2
  simp [effect,DeleteDirectory.removes_simple _ simple done]

abbrev Book := ID → Option Account

def write (t : Tx) (out : Effect) (old : Book) : Book := fun k =>
  if k = t.src then none else if k = t.dst then some out.destination else old k

theorem exactly_one {r : Rules} {t : Tx} {v : Snapshot} {a : Apply}
    {ctx : CommonFlight.Context} {base : CommonFlight.Tx} {out : Effect}
    (ok : step r t ctx base v a = .ok out) (book : Book)
    (src : book t.src = some a.srcAccount) (k : ID) :
    (book k ≠ none ∧ write t out book k = none ↔ k = t.src) ∧
    write t out book t.dst = some (effect a).destination ∧
    (k ≠ t.src → k ≠ t.dst → write t out book k = book k) := by
  obtain ⟨f,_,_,_,rfl⟩ := (step_iff ..).mp ok
  have apart := (direct_only f).2.2
  by_cases h : k = t.src
  · simp [write,h,src,apart,Ne.symm apart]
  by_cases kdst : k = t.dst <;> simp [write,h,Ne.symm apart,kdst]

end XRPL.AccountDelete

