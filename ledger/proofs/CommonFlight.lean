import PaymentPacket

/-! Ordered common preflight decisions for rippled 3.5.0. Numeric Int values
    encode the signed TER. See CommonFlight.md for inputs and boundaries. -/
namespace XRPL.CommonFlight
open PaymentPacket (Packet)

inductive Validity where
  | sigBad
  | sigGoodOnly
  | valid
  deriving BEq, DecidableEq, Repr

structure Signer where
  key : List Nat
  signature : Option (List Nat)
  deriving Repr

structure Sig where
  key : Option (List Nat) := none
  signature : Option (List Nat) := none
  signers : Option (List Signer) := none
  deriving Repr

inductive Amount where
  | other
  | xrp (value : Int)
  | mpt (negative : Bool) (exponent : Int) (mantissa : Nat)
  deriving Repr

/-- All switches are observations for this particular transaction. -/
structure Context where
  network : Nat := 0
  mask : Nat := 0x3fffffff
  txFeature : Bool := true
  extraFeatures : Bool := true
  permission : Bool := false
  delegable : Bool := false
  granular : Bool := false
  sponsor : Bool := false
  batch : Bool := false
  parent : Bool := false
  cleanup32 : Bool := false
  cleanup35 : Bool := false
  dry : Bool := false
  weak : List Nat → Bool := fun _ => false
  validity : Validity := .sigBad

structure Tx where
  kind : Nat := 0
  flags : Nat := 0
  txNetwork : Option Nat := none
  zeroID : Bool := false
  src : Nat := 0
  delegate : Option Nat := none
  fee : Option Int := some 0
  sig : Sig := {}
  ticket : Bool := false
  accountTxnID : Bool := false
  sponsor : Option Nat := none
  sponsorFlags : Option Nat := none
  sponsorSig : Option Sig := none
  arrayOK : Bool := true
  inspected : List (Nat × Amount) := []
  deriving Repr

def first : List Int → Int
  | [] => 0
  | x :: xs => if x = 0 then first xs else x

def pseudo (kind : Nat) : Bool := kind == 100 || kind == 101 || kind == 102
def inner (flags : Nat) : Bool := flags &&& 0x40000000 != 0

def networkCode (kind network : Nat) (txNetwork : Option Nat) : Int :=
  if pseudo kind && txNetwork.isNone then 0
  else if network ≤ 1024 then if txNetwork.isSome then -384 else 0
  else match txNetwork with
    | none => -385
    | some n => if n = network then 0 else -386

def preflight0 (kind network : Nat) (txNetwork : Option Nat) (zeroID : Bool)
    (flags mask : Nat) : Int :=
  first [if pseudo kind && inner flags then -276 else 0,
    networkCode kind network txNetwork, if zeroID then -277 else 0,
    if flags &&& mask != 0 then -276 else 0]

def delegation (enabled delegable granular : Bool) (src : Nat) (delegate : Option Nat) : Int :=
  match delegate with
  | none => 0
  | some d =>
    if !enabled then -273 else if d = src then -272
    else if !delegable && !granular then -277 else 0

def keyOK (cleanup : Bool) (weak : List Nat → Bool) (key : List Nat) : Bool :=
  key.isEmpty || (PaymentPacket.keyOK key && !(cleanup && weak key))

def keys (cleanup innerSig : Bool) (weak : List Nat → Bool) (obj : Sig) : Int :=
  let key := obj.key.getD []
  if innerSig && cleanup && key.isEmpty && obj.key.isSome && obj.signers.isSome then -282
  else if !keyOK cleanup weak key then -282
  else if (obj.signers.getD []).any (fun s => !keyOK cleanup weak s.key) then -282
  else 0

def simulation (dry : Bool) (obj : Sig) : Option Int :=
  if !dry then none
  else if !(obj.signature.getD []).isEmpty then some (-277)
  else match obj.signers with
    | none => some 0
    | some ss =>
      if ss.any (fun s => !(s.signature.getD []).isEmpty) then some (-277)
      else if !(obj.key.getD []).isEmpty then some (-277) else some 0

def reserveKinds : List Nat :=
  [64,19,0,12,18,17,16,4,1,2,15,13,14,30,57,54,55,56,20,59,58,60,3,5,90,95]

def sponsor (ctx : Context) (tx : Tx) : Int :=
  let a := tx.sponsor.isSome
  let b := tx.sponsorFlags.isSome
  let c := tx.sponsorSig.isSome
  let f := tx.sponsorFlags.getD 0
  if (a || b || c) && !ctx.sponsor then -273
  else if a != b then -276
  else if c && (!a || !b) then -299
  else if b && ((f &&& 0xfffffffc != 0) || f == 0) then -276
  else if b && (f &&& 2 != 0) && !reserveKinds.contains tx.kind then -276
  else if tx.sponsor == some tx.src then -299
  else match tx.sponsorSig with
    | none => 0
    | some obj => keys ctx.cleanup35 (!inner tx.flags) ctx.weak obj

def feeOK : Option Int → Bool
  | none => false
  | some n => decide (0 ≤ n ∧ n ≤ 10^17)

def preflight1 (ctx : Context) (tx : Tx) : Int :=
  first [delegation ctx.permission ctx.delegable ctx.granular tx.src tx.delegate,
    preflight0 tx.kind ctx.network tx.txNetwork tx.zeroID tx.flags ctx.mask,
    if tx.src = 0 then -281 else 0, if !feeOK tx.fee then -295 else 0,
    keys ctx.cleanup35 false ctx.weak tx.sig,
    if tx.ticket && tx.accountTxnID then -277 else 0,
    if inner tx.flags && !ctx.batch then -276 else 0,
    if inner tx.flags != ctx.parent then -250 else 0, sponsor ctx tx,
    if ctx.cleanup35 && !tx.arrayOK then -299 else 0]

def amountOK : Amount → Bool
  | .other => true
  | .xrp n => decide (n.natAbs ≤ 10^17)
  | .mpt negative exponent mantissa =>
    !negative && exponent == 0 && decide (mantissa ≤ 2^63-1)

def preflightUniversal (ctx : Context) (tx : Tx) : Int :=
  if ctx.cleanup32 &&
      tx.inspected.any (fun item => decide (10 < item.1) || !amountOK item.2)
  then -298 else 0

def preflight2 (ctx : Context) (tx : Tx) : Int :=
  match simulation ctx.dry tx.sig with
  | some verdict => verdict
  | none =>
    if inner tx.flags then
      if !ctx.batch then -276 else if !ctx.parent then -250 else 0
    else if ctx.validity == .sigBad then -277 else 0

def preflightSigValidated (_ : Context) (_ : Tx) : Int := 0

def stages (ctx : Context) (tx : Tx) (specific post : Int) : List Int :=
  [if !ctx.txFeature then -273 else 0, if !ctx.extraFeatures then -273 else 0,
    preflight1 ctx tx,preflightUniversal ctx tx,specific,preflight2 ctx tx,post]

def invoke (ctx : Context) (tx : Tx) (specific : Int) (post : Int := 0) : Int :=
  first (stages ctx tx specific post)

def paymentTx (p : Packet) (zeroID : Bool) : Tx :=
  {zeroID,src := p.src,fee := some p.fee,
   sig := {key := some p.key,signature := some p.sig},
   inspected := [(0,.other),(1,.other),(1,.other),(1,.xrp p.amount),(1,.xrp p.fee),
     (1,.other),(1,.other),(1,.other),(1,.other)]}

def paymentCtx (network : Nat) (cleanup32 cleanup35 : Bool) (weak : List Nat → Bool)
    (validity : Validity) : Context :=
  {network,mask := 0x3ff0ffff,delegable := true,cleanup32,cleanup35,weak,validity}

def direct (p : Packet) (network : Nat) (zeroID cleanup : Bool) (weak : List Nat → Bool)
    (validity : Validity) (specific : Int) : Int :=
  invoke (paymentCtx network true cleanup weak validity) (paymentTx p zeroID) specific

theorem first_cons (a : Int) (rest : List Int) :
    first (a :: rest) = 0 ↔ a = 0 ∧ first rest = 0 := by
  rw [first]
  split <;> simp_all

theorem first_iff (xs : List Int) : first xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih => simp [first_cons,ih]

theorem first_failure (before after : List Int) (bad : Int) (h : bad ≠ 0)
    (prior : ∀ a ∈ before, a = 0) : first (before ++ bad :: after) = bad := by
  induction before with
  | nil => simp [first,h]
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at prior
    simp [first,prior.1,ih prior.2]

variable {p : Packet} {network : Nat} {zeroID cleanup : Bool} {weak : List Nat → Bool}
  {validity : Validity} {specific : Int}

theorem payment_universal (v : PaymentPacket.Valid p) (ctx : Context) (zeroID : Bool) :
    preflightUniversal ctx (paymentTx p zeroID) = 0 := by
  have amount := v.amount
  have fee := v.fee
  simp only [NativeWire.legal,if_true,Bool.false_eq_true,if_false] at amount fee
  have a : p.amount.natAbs ≤ 10^17 := by omega
  have b : p.fee.natAbs ≤ 10^17 := by omega
  simp [preflightUniversal,paymentTx,amountOK,a,b]

theorem nonempty_key (v : PaymentPacket.Valid p) : p.key.isEmpty = false := by
  have shape := v.key.ok
  simp [PaymentPacket.keyOK] at shape
  by_cases h : p.key = []
  · simp [h] at shape
  · simpa using h

theorem payment_first (v : PaymentPacket.Valid p) (cleanup32 : Bool) :
    preflight1 (paymentCtx network cleanup32 cleanup weak validity) (paymentTx p zeroID) = 0 ↔
      network ≤ 1024 ∧ zeroID = false ∧ (cleanup = true → weak p.key = false) := by
  have good : feeOK (some p.fee) = true := decide_eq_true v.fee
  have source : p.src ≠ 0 := Nat.ne_of_gt v.src.1
  simp [first_iff,preflight1,preflight0,delegation,paymentCtx,paymentTx,networkCode,
    inner,pseudo,source,good,keys,keyOK,nonempty_key v,v.key.ok,sponsor]
  simp [and_assoc]

theorem direct_iff (v : PaymentPacket.Valid p) :
    direct p network zeroID cleanup weak validity specific = 0 ↔
      network ≤ 1024 ∧ zeroID = false ∧ (cleanup = true → weak p.key = false) ∧
      specific = 0 ∧ validity ≠ .sigBad := by
  have result : preflight2 (paymentCtx network true cleanup weak validity) (paymentTx p zeroID) = 0 ↔
      validity ≠ .sigBad := by
    cases validity <;> simp [preflight2,simulation,paymentCtx,paymentTx,inner] <;> rfl
  simp only [direct,invoke,stages,first_cons,payment_first v,result,payment_universal v]
  simp [paymentCtx,and_assoc,first]


theorem network_iff (kind n : Nat) (nid : Option Nat) :
    networkCode kind n nid = 0 ↔ match nid with
    | none => pseudo kind = true ∨ n ≤ 1024
    | some m => 1024 < n ∧ m = n := by
  cases nid <;> cases hp : pseudo kind <;> by_cases h : n ≤ 1024 <;> simp [networkCode,h,hp,← Nat.not_le]

theorem zero_iff (kind n : Nat) (nid : Option Nat) (zero : Bool) (flags mask : Nat) :
    preflight0 kind n nid zero flags mask = 0 ↔
      (pseudo kind = true → inner flags = false) ∧ networkCode kind n nid = 0 ∧
      zero = false ∧ flags &&& mask = 0 := by
  simp [first_iff,preflight0]

theorem choose_iff {α : Type} (q : Prop) [Decidable q] (a b val : α) :
    (if q then a else b) = val ↔ q ∧ a = val ∨ ¬q ∧ b = val := by
  by_cases h : q <;> simp [h]

theorem delegation_iff (enabled delegable granular : Bool) (src : Nat) (d : Option Nat) :
    delegation enabled delegable granular src d = 0 ↔
      ∀ x, d = some x → enabled = true ∧ x ≠ src ∧ (delegable = true ∨ granular = true) := by
  cases d <;> simp [delegation]
  cases delegable <;> simp [choose_iff]

theorem key_iff (key : List Nat) : keyOK cleanup weak key = true ↔
    key = [] ∨ PaymentPacket.keyOK key = true ∧ (cleanup = true → weak key = false) := by
  cases cleanup <;> simp [keyOK]

theorem keys_iff (inside : Bool) (obj : Sig) :
    keys cleanup inside weak obj = 0 ↔
      (inside = true → cleanup = true → obj.key = some [] → obj.signers = none) ∧
      keyOK cleanup weak (obj.key.getD []) = true ∧
      ∀ s ∈ obj.signers.getD [], keyOK cleanup weak s.key = true := by
  cases h : obj.key <;> simp [keys,h,and_assoc,choose_iff]

theorem simulation_iff (obj : Sig) :
    simulation true obj = some 0 ↔
      obj.signature.getD [] = [] ∧
      ∀ ss, obj.signers = some ss → (∀ s ∈ ss, s.signature.getD [] = []) ∧
        obj.key.getD [] = [] := by
  cases h : obj.signers <;> simp [simulation,h,and_assoc,choose_iff]



theorem mask_iff (f : Nat) (h : f < 2^32) :
    f &&& 0xfffffffc = 0 ∧ f ≠ 0 ↔ f = 1 ∨ f = 2 ∨ f = 3 := by
  constructor
  · rintro ⟨mask,_⟩
    have eq : f = f % 4 := by
      calc
        f = f &&& (0xfffffffc ||| 3) := (Nat.and_two_pow_sub_one_of_lt_two_pow h).symm
        _ = f % 4 := by
          rw [Nat.and_or_distrib_left,mask,Nat.zero_or]
          exact Nat.and_two_pow_sub_one_eq_mod f 2
    omega
  · rintro (rfl | rfl | rfl) <;> decide

def SponsorOK (ctx : Context) (tx : Tx) : Prop :=
  (tx.sponsor = none ∧ tx.sponsorFlags = none ∧ tx.sponsorSig = none) ∨
  ∃ id f, tx.sponsor = some id ∧ tx.sponsorFlags = some f ∧ ctx.sponsor = true ∧
    (f &&& 0xfffffffc = 0 ∧ f ≠ 0) ∧ (f &&& 2 ≠ 0 → tx.kind ∈ reserveKinds) ∧
    id ≠ tx.src ∧
    ∀ obj, tx.sponsorSig = some obj → keys ctx.cleanup35 (!inner tx.flags) ctx.weak obj = 0

theorem sponsor_iff (ctx : Context) (tx : Tx) : sponsor ctx tx = 0 ↔ SponsorOK ctx tx := by
  cases x : tx.sponsor <;> cases y : tx.sponsorFlags <;> cases z : tx.sponsorSig <;>
    simp [sponsor,SponsorOK,x,y,z,choose_iff,and_assoc]

theorem preflight1_iff (ctx : Context) (tx : Tx) : preflight1 ctx tx = 0 ↔
    delegation ctx.permission ctx.delegable ctx.granular tx.src tx.delegate = 0 ∧
    preflight0 tx.kind ctx.network tx.txNetwork tx.zeroID tx.flags ctx.mask = 0 ∧
    tx.src ≠ 0 ∧ feeOK tx.fee = true ∧ keys ctx.cleanup35 false ctx.weak tx.sig = 0 ∧
    (tx.ticket = true → tx.accountTxnID = false) ∧ (inner tx.flags = true → ctx.batch = true) ∧
    inner tx.flags = ctx.parent ∧ SponsorOK ctx tx ∧
    (ctx.cleanup35 = true → tx.arrayOK = true) := by
  simp [preflight1,first_iff,sponsor_iff]

theorem universal_iff (ctx : Context) (tx : Tx) : preflightUniversal ctx tx = 0 ↔
    (ctx.cleanup32 = true → ∀ x ∈ tx.inspected, x.1 ≤ 10 ∧ amountOK x.2 = true) := by
  simp [preflightUniversal]



theorem fee_iff (fee : Option Int) : feeOK fee = true ↔
    ∃ n, fee = some n ∧ 0 ≤ n ∧ n ≤ 10^17 := by
  cases fee <;> simp [feeOK]

theorem amount_iff (a : Amount) : amountOK a = true ↔ match a with
    | .other => True
    | .xrp n => -(10^17) ≤ n ∧ n ≤ 10^17
    | .mpt neg scale n => neg = false ∧ scale = 0 ∧ n < 2^63 := by
  cases a <;> simp [amountOK,and_assoc] <;> omega

theorem dry_iff (ctx : Context) (tx : Tx) (hd : ctx.dry = true) :
    preflight2 ctx tx = 0 ↔ simulation true tx.sig = some 0 := by
  have h : simulation true tx.sig ≠ none := by
    cases a : tx.sig.signers <;> simp [simulation,a,choose_iff]
  cases e : simulation true tx.sig
  · exact (h e).elim
  · simp [preflight2,hd,e]

theorem preflight2_iff (ctx : Context) (tx : Tx) : preflight2 ctx tx = 0 ↔
    if ctx.dry then simulation true tx.sig = some 0
    else if inner tx.flags then ctx.batch = true ∧ ctx.parent = true
    else ctx.validity ≠ .sigBad := by
  cases d : ctx.dry
  · cases v : ctx.validity <;> cases i : inner tx.flags <;>
      simp [preflight2,simulation,d,v,i,choose_iff] <;> rfl
  · simpa using dry_iff ctx tx d

theorem invoke_iff (ctx : Context) (tx : Tx) (specific post : Int) :
    invoke ctx tx specific post = 0 ↔ ctx.txFeature = true ∧ ctx.extraFeatures = true ∧
      preflight1 ctx tx = 0 ∧ preflightUniversal ctx tx = 0 ∧ specific = 0 ∧
      preflight2 ctx tx = 0 ∧ post = 0 := by
  simp [invoke,stages,first_iff]

theorem inner_consistent {ctx : Context} {tx : Tx} {specific post : Int}
    (h : invoke ctx tx specific post = 0) :
    (inner tx.flags = true ↔ ctx.parent = true) ∧ (ctx.parent = true → ctx.batch = true) := by
  obtain ⟨_,_,a,_⟩ := (invoke_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,enabled,present,_⟩ := (preflight1_iff ..).mp a
  rw [present] at enabled ⊢
  exact ⟨Iff.rfl,enabled⟩

theorem after_first {ctx : Context} {tx : Tx} (h : preflight1 ctx tx = 0)
    (d : ctx.dry = false) : preflight2 ctx tx = 0 ↔
      ctx.parent = true ∨ ctx.validity ≠ .sigBad := by
  obtain ⟨_,_,_,_,_,_,enabled,present,_⟩ := (preflight1_iff ..).mp h
  rw [preflight2_iff,present,d]
  rw [present] at enabled
  cases hp : ctx.parent <;> simp [hp] at enabled ⊢
  exact enabled

theorem direct_code (v : PaymentPacket.Valid p) (cleanup32 : Bool) :
    invoke (paymentCtx network cleanup32 cleanup weak validity) (paymentTx p zeroID) specific =
      if 1024 < network then -385 else if zeroID then -277
      else if cleanup && weak p.key then -282
      else if specific ≠ 0 then specific else if validity = .sigBad then -277 else 0 := by
  have good : feeOK (some p.fee) = true := decide_eq_true v.fee
  have source : p.src ≠ 0 := Nat.ne_of_gt v.src.1
  simp only [invoke,stages,payment_universal v]
  simp [preflight1,preflight0,delegation,paymentCtx,paymentTx,networkCode,
    inner,pseudo,source,good,keys,keyOK,nonempty_key v,v.key.ok,sponsor,
    preflight2,simulation,first,← Nat.not_le]
  by_cases h : network ≤ 1024 <;> simp [h]
  cases zeroID <;> simp
  cases cleanup <;> cases hk : weak p.key <;> simp [hk]
  all_goals cases validity <;> rfl



theorem invoke_payment_iff (v : PaymentPacket.Valid p) (cleanup32 : Bool) :
    invoke (paymentCtx network cleanup32 cleanup weak validity) (paymentTx p zeroID) specific = 0 ↔
      network ≤ 1024 ∧ zeroID = false ∧ (cleanup = true → weak p.key = false) ∧
      specific = 0 ∧ validity ≠ .sigBad := by
  rw [← direct_iff v,direct,direct_code v cleanup32,direct_code v true]

/-- Ticket chosen by STTx::getSeqProxy, prior to the AccountTxnID test. -/
def ticket (sequence : Nat) (ticketSequence : Option Nat) : Bool :=
  if sequence != 0 then false else ticketSequence.isSome

theorem ticket_iff (sequence : Nat) (ticketSequence : Option Nat) :
    ticket sequence ticketSequence = true ↔ sequence = 0 ∧ ticketSequence ≠ none := by
  cases ticketSequence <;> simp [ticket]

/-- Specialized invokePreflight<Change>. The dispatcher must select the
    pseudo-transaction class before calling this function. -/
def change (network : Nat) (lending : Bool) (tx : Tx) (sequence : Nat)
    (previousTxnID : Bool) : Int :=
  first [preflight0 tx.kind network tx.txNetwork tx.zeroID tx.flags
           (if lending then 0x3ffcffff else 0),
         if tx.src ≠ 0 then -281 else 0,
         if tx.fee != some 0 then -295 else 0,
         if !(tx.sig.key.getD []).isEmpty || !(tx.sig.signature.getD []).isEmpty ||
           tx.sig.signers.isSome then -282 else 0,
         if sequence ≠ 0 ∨ previousTxnID = true then -283 else 0]

theorem change_iff (network : Nat) (lending : Bool) (tx : Tx) (sequence : Nat)
    (previousTxnID : Bool) (h : pseudo tx.kind = true) :
    change network lending tx sequence previousTxnID = 0 ↔
    inner tx.flags = false ∧
    (∀ n, tx.txNetwork = some n → 1024 < network ∧ n = network) ∧
    tx.zeroID = false ∧ (lending = true → tx.flags &&& 0x3ffcffff = 0) ∧
    tx.src = 0 ∧ tx.fee = some 0 ∧ tx.sig.key.getD [] = [] ∧
    tx.sig.signature.getD [] = [] ∧ tx.sig.signers = none ∧
    sequence = 0 ∧ previousTxnID = false := by
  cases hn : tx.txNetwork <;> cases lending <;>
    simp [change,first_iff,zero_iff,h,hn,network_iff,and_assoc]

theorem change_exclusive {tx : Tx} {ctx : Context} {lending prev : Bool}
    {seq : Nat} {post : Int} (h : pseudo tx.kind = true)
    (pass : change network lending tx seq prev = 0) :
    invoke ctx tx specific post ≠ 0 := by
  obtain ⟨_,_,_,_,zero,_⟩ := (change_iff _ _ _ _ _ h).mp pass
  intro conflict
  obtain ⟨_,_,pass1,_⟩ := (invoke_iff ..).mp conflict
  exact ((preflight1_iff ..).mp pass1).2.2.1 zero

#print axioms change_iff
#print axioms mask_iff
#print axioms sponsor_iff
#print axioms invoke_iff
#print axioms after_first
#print axioms direct_code
#print axioms invoke_payment_iff


end XRPL.CommonFlight
