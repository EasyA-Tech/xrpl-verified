import AccountFlags
import Activation
import FlightKey

/-! Typed local AccountSet decisions and AccountRoot updates. The validation
    of the common transaction envelope is separate from the projected action. -/
namespace XRPL.AccountSettings
open AccountFlags
open AmendmentTable (featureTokenEscrow fixCleanup3_5_0)
open Activation (Rules enabled Active)
open CommonFlight (first)

abbrev ID := BitVec 160
abbrev Digest := BitVec 256
abbrev Bytes := List UInt8

structure Fields where
  email : Option (BitVec 128) := none
  locator : Option Digest := none
  walletSize : Option Word := none
  message : Option Bytes := none
  domain : Option Bytes := none
  rate : Option Word := none
  tick : Option (BitVec 8) := none
  minter : Option ID := none
  deriving Repr, DecidableEq

structure Tx where
  change : Change := {}
  fields : Fields := {}
  deriving Repr, DecidableEq

structure Row where
  flags : Word := 0
  fields : Fields := {}
  tracked : Option Digest := none
  regular : Bool := false
  deriving Repr, DecidableEq

structure Directory where
  count : Nat
  nextPage : BitVec 64

structure Context where
  root : Option Directory := none
  retry : Bool := false
  signerList : Bool := false
  source : ID
  signingKey : Bytes
  -- The observed result of calcAccountID for a recognized key.
  derived : ID
  txid : Digest

def empty : Option Directory → Bool
  | none => true
  | some root => root.count == 0 && root.nextPage == 0

def master (c : Context) :=
  PaymentPacket.keyOK (c.signingKey.map UInt8.toNat) && c.derived == c.source

def cleanup (r : Rules) := enabled r fixCleanup3_5_0.id
def escrow (r : Rules) := enabled r featureTokenEscrow.id

theorem activation (r : Rules) :
    Activation.typeGate r 3 = some true ∧
    (cleanup r = true ↔ Active r fixCleanup3_5_0.id) ∧
    (escrow r = true ↔ Active r featureTokenEscrow.id) :=
  ⟨Activation.ungated (by decide) r,Activation.enabled_iff,Activation.enabled_iff⟩

theorem directory_empty (d : Option Directory) :
    empty d = true ↔ ∀ page, d = some page → page.count = 0 ∧ page.nextPage = 0 := by
  cases d <;> simp [empty]

theorem master_iff (c : Context) : master c = true ↔
    PaymentPacket.keyOK (c.signingKey.map UInt8.toNat) = true ∧ c.derived = c.source := by
  simp [master]

def rateOK (n : Nat) : Prop := n = 0 ∨ (1000000000 ≤ n ∧ n ≤ 2000000000)
def tickOK (n : Nat) : Prop := n = 0 ∨ (3 ≤ n ∧ n ≤ 16)

def rateCode (field : Option Word) : Int :=
  match field with
  | none => 0
  | some w =>
    let n := w.toNat
    if n ≠ 0 ∧ n < 1000000000 then -280 else if n > 2000000000 then -280 else 0

def tickCode (field : Option (BitVec 8)) : Int :=
  match field with
  | none => 0
  | some w =>
    let n := w.toNat
    if n ≠ 0 ∧ (n < 3 ∨ n > 16) then -269 else 0

def messageCode (strict : Bool) (field : Option Bytes) : Int :=
  let bytes := (field.getD []).map UInt8.toNat
  if bytes.isEmpty then 0
  else if !PaymentPacket.keyOK bytes then -396
  else if strict && FlightKey.weak bytes then -299
  else 0

def domainCode (field : Option Bytes) : Int :=
  if (field.getD []).length > 256 then -398 else 0

def minterCode (x : Change) (field : Option ID) : Int :=
  if x.setFlag == 10 && field.isNone then -299
  else if x.clearFlag == 10 && field.isSome then -299
  else 0

def preflight (rules : Rules) (t : Tx) : Int :=
  first [if conflict t.change then -276 else 0,rateCode t.fields.rate,
    tickCode t.fields.tick,messageCode (cleanup rules) t.fields.message,
    domainCode t.fields.domain,minterCode t.change t.fields.minter]

theorem rate_iff (x : Option Word) :
    rateCode x = 0 ↔ ∀ w, x = some w → rateOK w.toNat := by
  cases x <;> simp [rateCode,rateOK] <;> (repeat' split) <;> omega

theorem tick_iff (x : Option (BitVec 8)) :
    tickCode x = 0 ↔ ∀ w, x = some w → tickOK w.toNat := by
  cases x <;> simp [tickCode,tickOK] <;> (repeat' split) <;> omega

theorem message_iff (strict : Bool) (x : Option Bytes) :
    messageCode strict x = 0 ↔
    CommonFlight.keyOK strict FlightKey.weak ((x.getD []).map UInt8.toNat) = true := by
  let v := (x.getD []).map UInt8.toNat
  change (if v.isEmpty then 0 else if !PaymentPacket.keyOK v then -396
    else if strict && FlightKey.weak v then -299 else (0 : Int)) = 0 ↔ _
  cases e : v.isEmpty <;> cases k : PaymentPacket.keyOK v <;>
    cases weak : FlightKey.weak v <;> cases strict <;>
    simp only [CommonFlight.keyOK,show (x.getD []).map UInt8.toNat = v by rfl,e,k,weak] <;> decide

theorem domain_iff (x : Option Bytes) :
    domainCode x = 0 ↔ (x.getD []).length ≤ 256 := by
  simp [domainCode]

theorem minter_iff (x : Change) (m : Option ID) : minterCode x m = 0 ↔
    (x.setFlag = 10 → m.isSome = true) ∧ (x.clearFlag = 10 → m = none) := by
  cases m <;> simp [minterCode]

def WellFormed (r : Rules) (t : Tx) : Prop :=
  conflict t.change = false ∧
  (∀ w, t.fields.rate = some w → rateOK w.toNat) ∧
  (∀ w, t.fields.tick = some w → tickOK w.toNat) ∧
  CommonFlight.keyOK (cleanup r) FlightKey.weak
    ((t.fields.message.getD []).map UInt8.toNat) = true ∧
  (t.fields.domain.getD []).length ≤ 256 ∧
  (t.change.setFlag = 10 → t.fields.minter.isSome = true) ∧
  (t.change.clearFlag = 10 → t.fields.minter = none)

theorem preflight_iff (r : Rules) (t : Tx) : preflight r t = 0 ↔ WellFormed r t := by
  cases h : conflict t.change <;>
    simp only [preflight,WellFormed,CommonFlight.first_cons,h,rate_iff,tick_iff,message_iff,
      domain_iff,minter_iff] <;> simp [first]

/-- Full common preflight order specialized to AccountSet. The supplied
    context and transaction provide the other common observations. -/
def flightContext (r : Rules) (c : CommonFlight.Context) : CommonFlight.Context :=
  {c with
    mask := mask.toNat,txFeature := true,extraFeatures := true
    permission := enabled r AmendmentTable.featurePermissionDelegationV1_1.id
    delegable := false,granular := true
    sponsor := enabled r AmendmentTable.featureSponsor.id
    batch := enabled r AmendmentTable.featureBatchV1_1.id
    cleanup32 := enabled r AmendmentTable.fixCleanup3_2_0.id
    cleanup35 := cleanup r, weak := FlightKey.weak}

def flightTx (t : Tx) (base : CommonFlight.Tx) : CommonFlight.Tx :=
  {base with kind := 3, flags := t.change.flags.toNat}

def invoke (r : Rules) (t : Tx) (c : CommonFlight.Context) (base : CommonFlight.Tx) :=
  CommonFlight.invoke (flightContext r c) (flightTx t base) (preflight r t)

theorem invoke_iff (r : Rules) (t : Tx) (c : CommonFlight.Context) (base : CommonFlight.Tx) :
    invoke r t c base = 0 ↔
    let ctx := flightContext r c
    let tx := flightTx t base
    CommonFlight.preflight1 ctx tx = 0 ∧ CommonFlight.preflightUniversal ctx tx = 0 ∧
      WellFormed r t ∧ CommonFlight.preflight2 ctx tx = 0 := by
  simp [invoke,CommonFlight.invoke,CommonFlight.stages,CommonFlight.first_cons,
    preflight_iff,flightContext,show first [] = 0 by rfl]

theorem invoke_permitted {r : Rules} {t : Tx} {c : CommonFlight.Context}
    {base : CommonFlight.Tx} (pass : invoke r t c base = 0) :
    permitted t.change = true := by
  have one := ((invoke_iff r t c base).mp pass).1
  have zero := (CommonFlight.first_iff _).mp one
  have ok : CommonFlight.preflight0 3 c.network base.txNetwork base.zeroID
      t.change.flags.toNat mask.toNat = 0 :=
    zero _ (List.Mem.tail _ (List.Mem.head _))
  have test := (CommonFlight.first_iff _).mp ok
  have last : (if t.change.flags.toNat &&& mask.toNat != 0 then -276 else (0 : Int)) = 0 :=
    test _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  rw [permitted_nat]
  simpa [mask_value] using last

def needsAuth (x : Change) (w : Word) := on_ x 2 && !w.getLsbD 18

def recordClaim (c : Context) (x : Change) (w : Word) : Int :=
  if needsAuth x w && !empty c.root then if c.retry then -93 else 132
  else if x.setFlag == 16 then
    if w.getLsbD 21 then 139 else if !empty c.root then 132 else 0
  else if x.setFlag == 6 && w.getLsbD 31 then 139
  else 0

def preclaim (c : Context) (x : Change) : Option Row → Int
  | none => -96
  | some s => recordClaim c x s.flags

def Claimable (c : Context) (x : Change) (w : Word) : Prop :=
  (needsAuth x w = true → empty c.root = true) ∧
  (x.setFlag = 16 → w.getLsbD 21 = false ∧ empty c.root = true) ∧
  (x.setFlag = 6 → w.getLsbD 31 = false)

theorem claim_iff (c : Context) (x : Change) (w : Word) :
    recordClaim c x w = 0 ↔ Claimable c x w := by
  simp only [recordClaim,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Claimable]
  by_cases need : needsAuth x w = true ∧ empty c.root = false
  · rw [if_pos need]
    cases retry : c.retry <;> simp [need.1,need.2]
  rw [if_neg need]
  have auth : needsAuth x w = true → empty c.root = true := by
    intro b
    cases h : empty c.root
    · exact (need ⟨b,h⟩).elim
    · rfl
  by_cases claw : x.setFlag = 16
  · rw [if_pos claw]
    have other : x.setFlag ≠ 6 := by rw [claw]; decide
    simp only [auth,claw,other,true_implies,false_implies]
    cases w.getLsbD 21 <;> cases empty c.root <;> simp
  · rw [if_neg claw]
    simp only [auth,claw,false_implies]
    by_cases n : x.setFlag = 6 <;> cases w.getLsbD 31 <;> simp_all

theorem auth_priority {c : Context} {x : Change} {w : Word}
    (need : needsAuth x w = true) (owned : empty c.root = false) :
    recordClaim c x w = (if c.retry then -93 else 132) := by
  simp [recordClaim,need,owned]

def guardCode (c : Context) (x : Change) (s : Row) : Int :=
  if x.setFlag == 4 && !s.flags.getLsbD 20 then
    if !master c then 142 else if !s.regular && !c.signerList then 130 else 0
  else if x.setFlag == 6 && !master c && !s.flags.getLsbD 20 then 142
  else 0

def guardedApply (c : Context) (x : Change) : Option Row → Int
  | none => -192
  | some s => guardCode c x s

def Authorized (c : Context) (x : Change) (s : Row) : Prop :=
  (x.setFlag = 4 → s.flags.getLsbD 20 = false →
    master c = true ∧ (s.regular = true ∨ c.signerList = true)) ∧
  (x.setFlag = 6 → s.flags.getLsbD 20 = false → master c = true)

theorem authorized_iff (c : Context) (x : Change) (s : Row) :
    guardCode c x s = 0 ↔ Authorized c x s := by
  simp only [guardCode,Authorized,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  by_cases four : x.setFlag = 4
  · have six : x.setFlag ≠ 6 := by rw [four]; decide
    simp only [four,six,false_implies,true_implies]
    cases s.flags.getLsbD 20 <;> cases master c <;> simp
    <;> cases s.regular <;> cases c.signerList <;> decide
  · simp only [four,false_and,if_false,false_implies,true_and]
    cases s.flags.getLsbD 20 <;> cases master c <;> simp

def update {α : Type} (clear : α → Bool) (old value : Option α) :=
  match value with
  | none => old
  | some v => if clear v then none else some v

def updateFields (t : Tx) (old : Fields) : Fields :=
  let x := t.change
  let f := t.fields
  {email := update (· == 0) old.email f.email
   locator := update (· == 0) old.locator f.locator
   walletSize := old.walletSize
   message := update List.isEmpty old.message f.message
   domain := update List.isEmpty old.domain f.domain
   rate := update (fun w => w == 0 || w == 1000000000) old.rate f.rate
   tick := update (fun w => w == 0 || w == 16) old.tick f.tick
   minter := if x.clearFlag == 10 then none
             else if x.setFlag == 10 then f.minter else old.minter}

/-- Common apply refreshes an existing AccountTxnID before AccountSet runs.
    A new field is initialized by makeFieldPresent to the default UInt256. -/
def track (x : Change) (id : Digest) (old : Option Digest) : Option Digest :=
  if x.clearFlag == 5 then none
  else if old.isSome then some id
  else if x.setFlag == 5 then some 0
  else none

def effect (r : Rules) (c : Context) (t : Tx) (s : Row) : Row :=
  {flags := output t.change (escrow r) s.flags
   fields := updateFields t s.fields
   tracked := track t.change c.txid s.tracked
   regular := s.regular}

/-- Local projection with the common mask test, assuming the remaining
    common checks pass and preclaim and application see the same account. -/
def result (r : Rules) (c : Context) (t : Tx) (s : Option Row) : Int :=
  first [if permitted t.change then 0 else -276,preflight r t,preclaim c t.change s,
    guardedApply c t.change s]

def retain (r : Rules) (c : Context) (t : Tx) (s : Row) : Row :=
  if result r c t (some s) = 0 then effect r c t s else s

theorem accepted (r : Rules) (c : Context) (t : Tx) (s : Row) :
    result r c t (some s) = 0 ↔ permitted t.change = true ∧ WellFormed r t ∧
      Claimable c t.change s.flags ∧ Authorized c t.change s := by
  cases p : permitted t.change <;>
    simp only [result,p,CommonFlight.first_cons,preclaim,guardedApply,claim_iff,
      authorized_iff,preflight_iff,show first [] = 0 by rfl] <;> simp

theorem absent_account (r : Rules) (c : Context) (t : Tx) (p : permitted t.change = true)
    (pass : preflight r t = 0) : result r c t none = -96 := by
  simp [result,p,pass,preclaim,first]

def full (r : Rules) (c : Context) (t : Tx) (s : Option Row)
    (obs : CommonFlight.Context) (base : CommonFlight.Tx) : Int :=
  first [invoke r t obs base,preclaim c t.change s,guardedApply c t.change s]

theorem stage_link (r : Rules) (c : Context) (t : Tx) (s : Option Row)
    (obs : CommonFlight.Context) (base : CommonFlight.Tx)
    (pass : invoke r t obs base = 0) :
    full r c t s obs base = result r c t s := by
  have p := invoke_permitted pass
  have specific := (preflight_iff r t).mpr (((invoke_iff r t obs base).mp pass).2.2.1)
  simp [full,result,p,specific,pass,first]

theorem full_iff (r : Rules) (c : Context) (t : Tx) (s : Row)
    (obs : CommonFlight.Context) (base : CommonFlight.Tx) :
    full r c t (some s) obs base = 0 ↔
    invoke r t obs base = 0 ∧ Claimable c t.change s.flags ∧ Authorized c t.change s := by
  simp only [full,CommonFlight.first_cons,preclaim,guardedApply,claim_iff,authorized_iff,
    show first [] = 0 by rfl,and_true]

theorem message_change (field : Option Bytes) :
    messageCode false field = 0 ∧ messageCode true field ≠ 0 ↔
    messageCode false field = 0 ∧ FlightKey.weak ((field.getD []).map UInt8.toNat) = true := by
  let xs := (field.getD []).map UInt8.toNat
  have weakLen (h : FlightKey.weak xs = true) : xs.isEmpty = false := by
    have len : xs.length = 33 := by
      simp only [FlightKey.weak,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1
    cases eq : xs <;> simp [eq] at len ⊢
  rw [Ne,message_iff,message_iff]
  change CommonFlight.keyOK false _ xs = true ∧ _ ↔ _ ∧ FlightKey.weak xs = true
  cases w : FlightKey.weak xs
  · simp only [CommonFlight.keyOK,show (field.getD []).map UInt8.toNat = xs by rfl,w]
    simp
    exact fun h z => h.resolve_left z
  · have nonempty := weakLen w
    simp only [CommonFlight.keyOK,show (field.getD []).map UInt8.toNat = xs by rfl,w,nonempty]
    simp

theorem cleanup_change {off_ on : Rules} (old : cleanup off_ = false) (active : cleanup on = true)
    (t : Tx) :
    preflight off_ t = 0 ∧ preflight on t ≠ 0 ↔
    preflight off_ t = 0 ∧ FlightKey.weak ((t.fields.message.getD []).map UInt8.toNat) = true := by
  by_cases pre : preflight off_ t = 0
  · have v := (preflight_iff off_ t).mp pre
    obtain ⟨f,rate,tick,msg,d,ms,mc⟩ := v
    rw [old,← message_iff] at msg
    have iff : preflight on t = 0 ↔ messageCode true t.fields.message = 0 := by
      rw [preflight_iff,message_iff]
      refine ⟨fun h => ?_,fun h => ?_⟩
      · simpa only [active] using h.2.2.2.1
      · exact ⟨f,rate,tick,by rw [active]; exact h,d,ms,mc⟩
    simp only [pre,true_and,Ne,iff]
    simpa only [msg,true_and] using message_change t.fields.message
  · simp [pre]

theorem rejected {r : Rules} {c : Context} {t : Tx} {s : Row}
    (bad : result r c t (some s) ≠ 0) : retain r c t s = s := if_neg bad

theorem successful {r : Rules} {c : Context} {t : Tx} {s : Row}
    (pass : result r c t (some s) = 0) : retain r c t s = effect r c t s := if_pos pass

theorem tracking (x : Change) (id : Digest) (old : Option Digest) :
    (x.clearFlag = 5 → track x id old = none) ∧
    (x.clearFlag ≠ 5 → old.isSome = true → track x id old = some id) ∧
    (x.clearFlag ≠ 5 → old = none → x.setFlag = 5 → track x id old = some 0) := by
  simp only [track,beq_iff_eq]
  refine ⟨fun h => if_pos h,fun h m => ?_,fun h z t => ?_⟩
  · rw [if_neg h,if_pos m]
  · rw [if_neg h,z,if_pos t]; rfl

theorem minter_ignored (c : Change) (x : Fields) (m : Option ID) (old : Fields)
    (notSet : c.setFlag ≠ 10) (notClear : c.clearFlag ≠ 10) :
    (updateFields ⟨c,{x with minter := m}⟩ old).minter = old.minter := by
  simp only [updateFields,beq_iff_eq,if_neg notSet,if_neg notClear]

theorem update_repeat {α : Type} (clear : α → Bool) (old nv : Option α) :
    update clear (update clear old nv) nv = update clear old nv := by
  cases nv <;> rfl

theorem fields_repeat (t : Tx) (old : Fields) :
    updateFields t (updateFields t old) = updateFields t old := by
  simp only [updateFields,update_repeat]
  split <;> simp_all

theorem setting_frame (r : Rules) (c : Context) (t : Tx) (s : Row) :
    (retain r c t s).regular = s.regular ∧
    (retain r c t s).fields.walletSize = s.fields.walletSize ∧
    ∀ i, i < 17 ∨ i = 25 → (retain r c t s).flags.getLsbD i = s.flags.getLsbD i := by
  unfold retain
  split
  · exact ⟨rfl,rfl,unchanged _ _ _⟩
  · exact ⟨rfl,rfl,fun _ _ => rfl⟩

theorem set_again {r : Rules} {c d : Context} {t : Tx} {s : Row}
    (pass : result r c t (some s) = 0) :
    let s' := retain r c t s
    (retain r d t s').flags = s'.flags ∧ (retain r d t s').fields = s'.fields := by
  have good := ((accepted r c t s).mp pass).2.1.1
  rw [successful pass]
  dsimp only
  unfold retain
  split
  · simp only [effect,repeated _ _ _ good,fields_repeat,and_true]
  · exact ⟨rfl,rfl⟩

def Exclusive (s : Row) : Prop :=
  ¬(s.flags.getLsbD 21 = true ∧ s.flags.getLsbD 31 = true)

theorem exclusive_preserved {s : Row} (old : Exclusive s) (r : Rules) (c : Context) (t : Tx) :
    Exclusive (retain r c t s) := by
  by_cases pass : result r c t (some s) = 0
  · obtain ⟨_,_,⟨_,claw,freeze⟩,_⟩ := (accepted r c t s).mp pass
    rw [successful pass]
    simp only [Exclusive,effect,no_freeze,clawback,Bool.or_eq_true,beq_iff_eq]
    rintro ⟨a|a,b|b⟩
    · exact old ⟨a,b⟩
    · rw [(claw b).1] at a; contradiction
    · rw [freeze a] at b; contradiction
    · rw [a] at b; exact (by decide : (6 : Word) ≠ 16) b
  · rw [rejected pass]
    exact old

theorem require_auth_transition {s : Row} {r : Rules} {c : Context} {t : Tx}
    (initial : s.flags.getLsbD 18 = false)
    (final : (retain r c t s).flags.getLsbD 18 = true) :
    empty c.root = true ∧ on_ t.change 2 = true := by
  by_cases pass : result r c t (some s) = 0
  · obtain ⟨_,well,claim,_⟩ := (accepted r c t s).mp pass
    rw [successful pass] at final
    change (output _ _ _).getLsbD 18 = true at final
    rw [output_bit _ _ _ _ (by decide)] at final
    change guarded _ 2 (s.flags.getLsbD 18) = true at final
    rw [guarded_iff _ _ (by decide) well.1,initial] at final
    have set : on_ t.change 2 = true := by simpa using final
    exact ⟨claim.1 (by simp only [needsAuth,set,initial]; rfl),set⟩
  · rw [rejected pass,initial] at final; contradiction

theorem disable_transition {s : Row} {r : Rules} {c : Context} {t : Tx}
    (initial : s.flags.getLsbD 20 = false)
    (final : (retain r c t s).flags.getLsbD 20 = true) :
    t.change.setFlag = 4 ∧ master c = true ∧ (s.regular = true ∨ c.signerList = true) := by
  by_cases pass : result r c t (some s) = 0
  · obtain ⟨_,well,_,auth⟩ := (accepted r c t s).mp pass
    rw [successful pass] at final
    change (output _ _ _).getLsbD 20 = true at final
    rw [output_bit _ _ _ _ (by decide)] at final
    change guarded _ 4 (s.flags.getLsbD 20) = true at final
    rw [guarded_iff _ _ (by decide) well.1,initial] at final
    have set : t.change.setFlag = 4 := by simpa [on_,legacy] using final
    exact ⟨set,auth.1 set initial⟩
  · rw [rejected pass,initial] at final; contradiction

def All {α : Type} (p : α → Prop) (v : Option α) : Prop := ∀ a, v = some a → p a

def Stored (f : Fields) : Prop :=
  All (fun w => 1000000000 < w.toNat ∧ w.toNat ≤ 2000000000) f.rate ∧
  All (fun w => 3 ≤ w.toNat ∧ w.toNat < 16) f.tick ∧
  All (fun bytes => 0 < bytes.length ∧ bytes.length ≤ 256) f.domain ∧
  All (fun bytes => PaymentPacket.keyOK (bytes.map UInt8.toNat) = true) f.message

theorem all_update {α : Type} {p : α → Prop} {old tx : Option α} (clear : α → Bool)
    (prior : All p old) (fresh : ∀ a, tx = some a → clear a = false → p a) :
    All p (update clear old tx) := by
  cases tx with
  | none => exact prior
  | some a =>
    cases h : clear a
    · simpa [All,update,h] using fresh a rfl h
    · simp [All,update,h]

theorem stored_update {s : Fields} {r : Rules} {t : Tx}
    (prior : Stored s) (ok : WellFormed r t) : Stored (updateFields t s) := by
  obtain ⟨_,rate,tick,msg,domain,_⟩ := ok
  obtain ⟨a,b,d,m⟩ := prior
  refine ⟨all_update _ a ?_,all_update _ b ?_,all_update _ d ?_,all_update _ m ?_⟩
  · intro w set keep
    have h := rate w set
    have n : w.toNat ≠ 0 ∧ w.toNat ≠ 1000000000 := by
      rw [Bool.or_eq_false_iff] at keep
      simpa only [Bool.eq_false_iff,beq_iff_eq,Ne,BitVec.toNat_eq] using keep
    unfold rateOK at h
    omega
  · intro w set keep
    have h := tick w set
    have n : w.toNat ≠ 0 ∧ w.toNat ≠ 16 := by
      rw [Bool.or_eq_false_iff] at keep
      simpa only [Bool.eq_false_iff,beq_iff_eq,Ne,BitVec.toNat_eq] using keep
    unfold tickOK at h
    omega
  · intro v set keep
    rw [set] at domain
    have nz : v ≠ [] := by simpa using keep
    exact ⟨List.length_pos_iff.mpr nz,domain⟩
  · intro v set keep
    have nz : v ≠ [] := by simpa using keep
    simp [set,CommonFlight.keyOK,nz] at msg
    exact msg.1

theorem stored_preserved (r : Rules) (c : Context) (t : Tx) {s : Row}
    (prior : Stored s.fields) : Stored (retain r c t s).fields := by
  by_cases ok : result r c t (some s) = 0
  · rw [successful ok]
    exact stored_update prior (((accepted r c t s).mp ok).2.1)
  · rw [rejected ok]
    exact prior

def Persists (a b : Row) : Prop :=
  (a.flags.getLsbD 21 = true → b.flags.getLsbD 21 = true) ∧
  (a.flags.getLsbD 31 = true → b.flags.getLsbD 31 = true) ∧
  (a.flags.getLsbD 21 = true → a.flags.getLsbD 22 = true → b.flags.getLsbD 22 = true)

theorem persists (r : Rules) (c : Context) (t : Tx) (s : Row) :
    Persists s (retain r c t s) := by
  by_cases ok : result r c t (some s) = 0
  · rw [successful ok]
    have nf : s.flags.getLsbD 21 = true → (effect r c t s).flags.getLsbD 21 = true :=
      fun h => by simp only [effect,no_freeze,h,Bool.true_or]
    refine ⟨nf,?_,fun h g => cannot_thaw t.change (escrow r) s.flags g (nf h)⟩
    intro h
    simp only [effect,clawback,h,Bool.true_or]
  · rw [rejected ok]
    exact ⟨id,id,fun _ => id⟩

theorem persists_trans {a b d : Row} (h : Persists a b) (k : Persists b d) :
    Persists a d :=
  ⟨fun x => k.1 (h.1 x),fun x => k.2.1 (h.2.1 x),
    fun x y => k.2.2 (h.1 x) (h.2.2 x y)⟩

structure Event where
  rules : Rules
  context : Context
  tx : Tx

def step (s : Row) (e : Event) := retain e.rules e.context e.tx s

theorem history (events : List Event) {s : Row} (safe : Exclusive s) (fields : Stored s.fields) :
    let finalRow := events.foldl step s
    Exclusive finalRow ∧ Stored finalRow.fields ∧ Persists s finalRow ∧
    finalRow.regular = s.regular ∧ finalRow.fields.walletSize = s.fields.walletSize ∧
    ∀ i, i < 17 ∨ i = 25 → finalRow.flags.getLsbD i = s.flags.getLsbD i := by
  induction events generalizing s with
  | nil => exact ⟨safe,fields,⟨id,id,fun _ => id⟩,rfl,rfl,fun _ _ => rfl⟩
  | cons e rest ih =>
    have ex : Exclusive (step s e) := exclusive_preserved safe _ _ _
    have st : Stored (step s e).fields := stored_preserved _ _ _ fields
    obtain ⟨finalSafe,finalStored,ps,reg,wallet,frame⟩ := ih ex st
    obtain ⟨key,size,stable⟩ := setting_frame e.rules e.context e.tx s
    exact ⟨finalSafe,finalStored,persists_trans (persists e.rules e.context e.tx s) ps,
      reg.trans key,wallet.trans size,fun i h => (frame i h).trans (stable i h)⟩

theorem message_key_shape (r : Rules) (t : Tx) (ok : preflight r t = 0)
    {mk : Bytes} (present : t.fields.message = some mk) (supplied : mk ≠ [])
    (active : Active r fixCleanup3_5_0.id) :
    let bs := mk.map UInt8.toNat
    PaymentPacket.keyOK bs = true ∧
      (bs.head? = some 0xed → bs ∉ FlightKey.points ∧ FlightKey.Reduced bs) := by
  have msg := ((preflight_iff r t).mp ok).2.2.2.1
  have enabled := (activation r).2.1.mpr active
  simp [present,CommonFlight.keyOK,supplied,enabled] at msg
  have bytes : FlightKey.Bytes (mk.map UInt8.toNat) := by
    intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact a.toNat_lt
  exact ⟨msg.1,(FlightKey.acceptable bytes msg.1).mp msg.2⟩

theorem freeze_guard {s : Row} {r : Rules} {c : Context} {t : Tx}
    (pass : result r c t (some s) = 0) (request : t.change.setFlag = 6) :
    s.flags.getLsbD 31 = false ∧ (s.flags.getLsbD 20 = true ∨ master c = true) ∧
    (retain r c t s).flags.getLsbD 21 = true ∧
    (s.flags.getLsbD 22 = true → (retain r c t s).flags.getLsbD 22 = true) := by
  obtain ⟨_,_,claim,auth⟩ := (accepted r c t s).mp pass
  have key : s.flags.getLsbD 20 = true ∨ master c = true := by
    cases h : s.flags.getLsbD 20
    · exact .inr (auth.2 request h)
    · exact .inl rfl
  rw [successful pass]
  have nf : (output t.change (escrow r) s.flags).getLsbD 21 = true := by
    rw [no_freeze,request]
    simp
  exact ⟨claim.2.2 request,key,nf,fun frozen => cannot_thaw _ _ _ frozen nf⟩

theorem clawback_guard {s : Row} {r : Rules} {c : Context} {t : Tx}
    (pass : result r c t (some s) = 0) (request : t.change.setFlag = 16) :
    s.flags.getLsbD 21 = false ∧ empty c.root = true ∧
    (retain r c t s).flags.getLsbD 31 = true := by
  obtain ⟨_,_,claim,_⟩ := (accepted r c t s).mp pass
  obtain ⟨no,dir⟩ := claim.2.1 request
  refine ⟨no,dir,?_⟩
  rw [successful pass]
  change (output _ _ _).getLsbD 31 = true
  rw [clawback,request]
  simp

theorem tracking_transition {s : Row} {r : Rules} {c : Context} {t : Tx}
    (pass : result r c t (some s) = 0) (request : t.change.setFlag = 5) :
    (retain r c t s).tracked =
      if s.tracked.isSome then some c.txid else some 0 := by
  have good := ((accepted r c t s).mp pass).2.1.1
  have noClear : t.change.clearFlag ≠ 5 := by
    intro clear
    exact (compatible _).mp good 5 (by decide) (by simp [on_,off,request,clear])
  rw [successful pass]
  simp only [effect,track,beq_iff_eq,if_neg noClear,request,if_true]

end XRPL.AccountSettings
