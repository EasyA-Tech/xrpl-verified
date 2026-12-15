import TicketBook

/-! Closed-ledger, sender-paid, top-level TicketCreate. The reservation byte
    vector, authorization result, page transcript and invariant outcomes are inputs. -/
namespace XRPL.TicketCreate
open TicketBook
open AccountCreation (Account View)
open CommonStages (Early)
open SHAMap (Digest)

structure Request where
  tx : Tx
  count : Nat
  flags : Nat := 0
  network : Option Nat := none
  zeroID : Bool := false
  sig : CommonFlight.Sig := {}
  prior : Option Digest := none
  last : Option Nat := none
  arrayOK : Bool := true
  inspected : List (Nat × CommonFlight.Amount) := []

inductive Invariant where
  | pass | soft | hard
  deriving DecidableEq

structure Context where
  view : View
  rules : CommonFlight.Context
  cosign : Bool
  seen : Bool
  sign : Early
  remove : Removals
  pages : Pages
  changes : Nat := 0
  full : Invariant := .pass
  protocol : Bool := true
  large : Bool := false
  retryLarge : Bool := false

def Context.oversized (c : Context) := decide (c.changes > 5200)

def header (s : State) (r : Request) : CommonFlight.Tx :=
  {kind := 10, flags := r.flags, txNetwork := r.network, zeroID := r.zeroID,
   src := owner s, fee := some r.tx.fee, sig := r.sig,
   ticket := CommonFlight.ticket r.tx.seq r.tx.ticket, accountTxnID := r.prior.isSome,
   arrayOK := r.arrayOK, inspected := r.inspected}

def rules (c : Context) : CommonFlight.Context :=
  {c.rules with
   mask := 0x3fffffff, txFeature := true, extraFeatures := true,
   delegable := true, granular := false, sponsor := c.view.enabled, parent := false, dry := false}

def specific (count : Nat) : Int := if count < 1 ∨ 250 < count then -266 else 0

def flight (s : State) (c : Context) (r : Request) :=
  CommonFlight.invoke (rules c) (header s r) (specific r.count)

def prior (s : State) (c : Context) (r : Request) :=
  CommonStages.checkPriorTxAndLastLedger (some s.prior) r.prior c.view.height r.last c.seen

def early (s : State) (c : Context) (r : Request) :=
  CommonStages.preSig (check s c.cosign r.tx) (prior s c r) .success .success c.sign

def gate (s : State) (c : Context) (r : Request) :=
  CommonFlight.first [flight s c r, CommonStages.code (early s c r)]

def checkFee (s : State) (r : Request) :=
  CommonStages.checkFee (some r.tx.fee) false none (.account (owner s))
    (some (.account s.source.row.balance 0))

def total (old add used : Nat) :=
  ((BitVec.ofNat 32 old + BitVec.ofNat 32 add) - BitVec.ofNat 32 used).toNat

def preclaim (s : State) (r : Request) : Int :=
  if total (s.count.getD 0) r.count (taken (proxy r.tx)) > 250 then 121 else 0

def owners (v : View) (a : Account) (n : Nat) :=
  if v.enabled then
    AccountCreation.confined a.row.owners
      (min (2^31-1) (max (-(2^31)) ((n : Int) - a.sponsoredOwners + a.sponsoringOwners)))
  else (a.row.owners + n) % 2^32

def requiredReserve (v : View) (a : Account) (n : Nat) : Int :=
  ↑(v.fees.baseReserve * (if v.enabled then AccountCreation.accounts a else 1) +
    v.fees.ownerIncrement * owners v a n)

def required (s : State) (c : Context) (r : Request) :=
  requiredReserve c.view (available s c.cosign (proxy r.tx)) r.count

def sanity (s : State) (x : Tx) : Int :=
  if x.seq ≠ 0 ∧ x.seq ≠ (first s (proxy x) + 2^32 - 1) % 2^32 then -192 else 0

def directory (n : Nat) (pages : Pages) : Int :=
  if (List.range n).all (fun i => (pages i).isSome) then 0 else 121

def issuance (s : State) (c : Context) (r : Request) : Int :=
  if s.source.row.balance < required s c r then 141
  else CommonFlight.first [sanity s r.tx, directory r.count c.pages]

def removal (s : State) (c : Context) (r : Request) :=
  consumeCode s c.cosign c.remove (proxy r.tx)

def localCode (s : State) (c : Context) (r : Request) :=
  CommonFlight.first [checkFee s r,preclaim s r,removal s c r,issuance s c r]

variable {s t : State} {r : Request} {c : Context}

theorem no_reserve_sponsor : 10 ∉ CommonFlight.reserveKinds := by decide

theorem specific_iff (n : Nat) : specific n = 0 ↔ 1 ≤ n ∧ n ≤ 250 := by
  unfold specific
  split <;> omega

theorem flight_count (ok : flight s c r = 0) : 1 ≤ r.count ∧ r.count ≤ 250 := by
  obtain ⟨_,_,_,_,h,_⟩ := (CommonFlight.invoke_iff ..).mp ok
  exact (specific_iff ..).mp h

theorem gate_iff (s : State) (c : Context) (r : Request) :
    gate s c r = 0 ↔ flight s c r = 0 ∧ check s c.cosign r.tx = .success ∧
      prior s c r = .success ∧ c.sign = .success := by
  simp [gate,CommonFlight.first_iff,CommonStages.code_zero,early,CommonStages.preSig_iff]

theorem fee_iff (hb : 0 ≤ s.source.row.balance) :
    checkFee s r = 0 ↔ 0 ≤ r.tx.fee ∧ r.tx.fee ≤ Accounting.cap ∧
      r.tx.fee ≤ s.source.row.balance := by
  simp [checkFee,CommonStages.fee_success,CommonStages.spendable]
  omega

theorem shortfall (s : State) (r : Request) :
    checkFee s r = 136 ↔ r.tx.fee ≤ Accounting.cap ∧ 0 < s.source.row.balance ∧
      s.source.row.balance < r.tx.fee := by
  simp [checkFee,CommonStages.fee_shortfall,CommonStages.spendable]

theorem cap_iff (hs : Coherent s) (ok : flight s c r = 0) :
    preclaim s r = 0 ↔ s.rows.length + r.count - taken (proxy r.tx) ≤ 250 := by
  obtain ⟨lo,hi⟩ := flight_count ok
  have one : taken (proxy r.tx) ≤ 1 := by cases proxy r.tx <;> simp [taken]
  have count : s.count.getD 0 = s.rows.length := by
    rw [hs.counted,field]
    split <;> simp_all
  rw [preclaim,count,total,Authorization.ticket_count_exact _ _ _ hs.cap lo hi one]
  split <;> omega

theorem undo_inc (n m : Nat) (width : n < m) :
    ((n + 1) % m + m - 1) % m = n := by
  rw [Nat.add_sub_assoc (by omega),Nat.mod_add_mod]
  rw [show n + 1 + (m - 1) = n + m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt width]

theorem sanity_ok (s : State) (x : Tx) (width : x.seq < 2^32) : sanity s x = 0 := by
  unfold sanity
  apply if_neg
  rintro ⟨nz,bad⟩
  apply bad
  rw [first,proxy,Authorization.decode.eq_def,if_pos nz,Authorization.first,undo_inc _ _ width]

theorem directory_iff (n : Nat) (pages : Pages) :
    directory n pages = 0 ↔ ∀ i < n, ∃ page, pages i = some page := by
  simp [directory,CommonStages.ite_eq_iff,Option.isSome_iff_exists]

theorem local_iff (s : State) (c : Context) (r : Request) :
    localCode s c r = 0 ↔ checkFee s r = 0 ∧ preclaim s r = 0 ∧ removal s c r = 0 ∧
      required s c r ≤ s.source.row.balance ∧ sanity s r.tx = 0 ∧
      (∀ i < r.count, ∃ page, c.pages i = some page) := by
  simp [localCode,CommonFlight.first_iff,issuance,CommonStages.ite_eq_iff,directory_iff]


inductive Decision where
  | exclude (code : Int)
  | full
  | feeOnly (code : Int)
  deriving DecidableEq

def Decision.committed : Decision → Bool
  | .exclude _ => false
  | _ => true

def Decision.count (r : Request) : Decision → Nat
  | .full => r.count
  | _ => 0

def claim (s : State) (r : Request) :=
  Accounting.resetFee .ordinary s.source.row.balance r.tx.fee

def Decision.charge (s : State) (r : Request) : Decision → Int
  | .exclude _ => 0
  | .full => r.tx.fee
  | .feeOnly _ => claim s r

/-- The second pass is reachable only after a first metadata overflow. -/
def metadata (c : Context) (err code : Int) : Decision :=
  if c.large then
    if err ≠ 0 then .exclude err
    else if !c.protocol then .exclude (-182)
    else if c.retryLarge then .exclude (-181) else .feeOnly 145
  else if code = 0 then .full else .feeOnly code

def invariants (c : Context) (err code : Int) : Decision :=
  match c.full with
  | .hard => .exclude (-182)
  | .soft =>
    if err ≠ 0 then .exclude err
    else if !c.protocol then .exclude (-182)
    else metadata c err 147
  | .pass => metadata c err code

def tentative (c : Context) (code : Int) := if c.oversized then 145 else code

def process (c : Context) (err code : Int) : Decision :=
  if code = 0 then invariants c err code
  else if code < 100 then .exclude code
  else if err ≠ 0 then .exclude err
  else invariants c err code

def route (s : State) (c : Context) (r : Request) : Decision :=
  let a := gate s c r
  if a ≠ 0 then .exclude a
  else if checkFee s r < 0 then .exclude (checkFee s r)
  else process c (removal s c r) (tentative c (localCode s c r))

def finish (s : State) (c : Context) (r : Request) (d : Decision) : State :=
  if d.committed then post s c.cosign r.tx (d.count r) c.pages (d.charge s r)
  else s

def run (s : State) (c : Context) (r : Request) := finish s c r (route s c r)

theorem metadata_full (c : Context) (err code : Int) :
    metadata c err code = .full ↔ c.large = false ∧ code = 0 := by
  simp [metadata,CommonStages.ite_eq_iff]

theorem invariants_full (c : Context) (err code : Int) :
    invariants c err code = .full ↔ c.full = .pass ∧ c.large = false ∧ code = 0 := by
  cases h : c.full <;> simp [invariants,h,CommonStages.ite_eq_iff,metadata_full]

theorem process_full (c : Context) (err code : Int) :
    process c err code = .full ↔ code = 0 ∧ c.full = .pass ∧ c.large = false := by
  by_cases good : code = 0 <;> simp [process,good,CommonStages.ite_eq_iff,invariants_full]

theorem route_full (s : State) (c : Context) (r : Request) :
    route s c r = .full ↔ gate s c r = 0 ∧ c.oversized = false ∧
      localCode s c r = 0 ∧ c.full = .pass ∧ c.large = false := by
  by_cases low : checkFee s r < 0
  · have bad : localCode s c r ≠ 0 := by rw [Ne,local_iff]; intro h; exact (Int.ne_of_lt low) h.1
    simp [route,CommonStages.ite_eq_iff,low,bad]
  cases h : c.oversized <;> simp [route,CommonStages.ite_eq_iff,process_full,tentative,h,low]

theorem success (hs : Coherent s) (hb : 0 ≤ s.source.row.balance)
    (width : r.tx.seq < 2^32) (c : Context) :
    route s c r = .full ↔ flight s c r = 0 ∧ check s c.cosign r.tx = .success ∧
      prior s c r = .success ∧ c.sign = .success ∧ c.oversized = false ∧
      0 ≤ r.tx.fee ∧ r.tx.fee ≤ Accounting.cap ∧ r.tx.fee ≤ s.source.row.balance ∧
      s.rows.length + r.count - taken (proxy r.tx) ≤ 250 ∧
      removal s c r = 0 ∧ required s c r ≤ s.source.row.balance ∧
      (∀ i < r.count, ∃ page, c.pages i = some page) ∧ c.full = .pass ∧ c.large = false := by
  by_cases h : flight s c r = 0
  · simp [route_full,gate_iff,h,local_iff,fee_iff hb,cap_iff hs h,sanity_ok s r.tx width,
      and_assoc]
  simp [route_full,gate_iff,h]

theorem full_effect (h : route s c r = .full) :
    run s c r = post s c.cosign r.tx r.count c.pages r.tx.fee ∧
    (run s c r).prior = s.prior.map (fun _ => r.tx.txid) := by
  have lo := (flight_count ((gate_iff ..).mp ((route_full ..).mp h).1).1).1
  have e : run s c r = post s c.cosign r.tx r.count c.pages r.tx.fee := by rw [run,h]; rfl
  exact ⟨e,by rw [e]; simp [post,show r.count ≠ 0 by omega]⟩

theorem fee_effect {k : Int} (h : route s c r = .feeOnly k) :
    run s c r = post s c.cosign r.tx 0 c.pages (claim s r) ∧
    (run s c r).rows = kept s (proxy r.tx) ∧
    (run s c r).prior = s.prior ∧
    (run s c r).source.row.balance = s.source.row.balance - claim s r ∧
    (run s c r).source.row.sequence = first s (proxy r.tx) := by
  have e : run s c r = post s c.cosign r.tx 0 c.pages (claim s r) := by rw [run,h]; rfl
  rw [e]
  simp [post,issue,first]

theorem discarded {k : Int} (h : route s c r = .exclude k) : run s c r = s := by
  rw [run,h]
  rfl



theorem both_large (c : Context) (err code : Int)
    (firstLarge : c.large = true) (secondLarge : c.retryLarge = true)
    (resetOK : err = 0) (proto : c.protocol = true) :
    metadata c err code = .exclude (-181) := by
  simp [metadata,firstLarge,secondLarge,resetOK,proto]

theorem protocol_exclusion (c : Context) (err code : Int)
    (firstLarge : c.large = true) (resetOK : err = 0) (proto : c.protocol = false) :
    metadata c err code = .exclude (-182) := by
  simp [metadata,firstLarge,resetOK,proto]

theorem claim_accounting (s : State) (r : Request)
    (hb : 0 ≤ s.source.row.balance) (upper : s.source.row.balance ≤ Accounting.cap)
    (hf : 0 ≤ r.tx.fee) (limit : r.tx.fee < Accounting.cap) :
    Accounting.accepts [Accounting.feeChange .ordinary s.source.row.balance (claim s r)]
      (claim s r) r.tx.fee = true :=
  Accounting.reset_accounting (payer := .ordinary) (by trivial) hb upper hf limit

theorem reset_again (s : State) (r : Request) :
    Accounting.resetFee .ordinary s.source.row.balance (claim s r) = claim s r := by
  simp [claim,Accounting.resetFee]
  repeat' split <;> omega

theorem charge_bounds (hb : 0 ≤ s.source.row.balance)
    (hf : 0 ≤ r.tx.fee) (c : Context) :
    let fee := (route s c r).charge s r
    (run s c r).source.row.balance + fee = s.source.row.balance ∧
      0 ≤ fee ∧ fee ≤ r.tx.fee ∧ fee ≤ s.source.row.balance := by
  cases h : route s c r with
  | exclude k => simp [discarded h,Decision.charge,hb,hf]
  | feeOnly k =>
    obtain ⟨_,_,_,e,_⟩ := fee_effect h
    simp only [Decision.charge,e,Int.sub_add_cancel,true_and]
    exact Accounting.reset_limits (payer := .ordinary) (by trivial) hb hf
  | full =>
    have hfee := ((local_iff ..).mp ((route_full ..).mp h).2.2.1).1
    have good := ((fee_iff hb).mp hfee).2.2
    simp [(full_effect h).1,Decision.charge,post,good,hf]

theorem persistent_reset {e : Int} (g : gate s c r = 0)
    (tec : localCode s c r = e) (positive : 100 ≤ e)
    (d : removal s c r = 0) (size : c.oversized = false)
    (pass : c.full = .pass) (fit : c.large = false) :
    route s c r = .feeOnly e := by
  have enough : ¬ checkFee s r < 0 := by
    intro low
    simp only [localCode,CommonFlight.first,if_neg (Int.ne_of_lt low)] at tec
    omega
  simp [route,g,tec,d,tentative,size,process,invariants,pass,metadata,fit,enough,
    show e ≠ 0 by omega,show ¬ e < 100 by omega]

theorem reserve_first (s : State) (c : Context) (r : Request)
    (short : s.source.row.balance < required s c r) : issuance s c r = 141 := by
  simp [issuance,short]

theorem partial_failure {j : Nat} (g : gate s c r = 0) (pay : checkFee s r = 0)
    (cap : preclaim s r = 0) (d : removal s c r = 0)
    (enough : required s c r ≤ s.source.row.balance) (width : r.tx.seq < 2^32)
    (hj : j < r.count) (failure : c.pages j = none) (size : c.oversized = false)
    (pass : c.full = .pass) (fit : c.large = false) :
    route s c r = .feeOnly 121 ∧ (run s c r).rows = kept s (proxy r.tx) := by
  have bad : directory r.count c.pages ≠ 0 := by
    intro done
    obtain ⟨page,e⟩ := (directory_iff ..).mp done j hj
    simp [failure] at e
  have dir : directory r.count c.pages = 121 := by
    unfold directory at bad ⊢
    split <;> simp_all
  have tec : localCode s c r = 121 := by
    simp [localCode,CommonFlight.first,pay,cap,d,issuance,
      Int.not_lt.mpr enough,sanity_ok s r.tx width,dir]
  have result := persistent_reset g tec (by decide) d size pass fit
  exact ⟨result,(fee_effect result).2.1⟩

theorem accepted (h : (route s c r).committed = true) :
    gate s c r = 0 ∧ check s c.cosign r.tx = .success ∧ removal s c r = 0 := by
  by_cases g : gate s c r = 0
  · refine ⟨g,((gate_iff ..).mp g).2.1,?_⟩
    by_cases result : tentative c (localCode s c r) = 0
    · have successCode : localCode s c r = 0 := by
        cases sz : c.oversized <;> simp [tentative,sz] at result
        exact result
      exact ((local_iff ..).mp successCode).2.2.1
    by_cases err : removal s c r = 0
    · exact err
    unfold route at h
    simp only [g,ne_eq,not_true_eq_false,if_false,process,result,err,not_false_eq_true,
      if_true] at h
    split at h
    · contradiction
    split at h <;> contradiction
  simp [route,g,Decision.committed] at h



def minted (s : State) (c : Context) (r : Request) := (route s c r).count r

def Fits (s : State) (c : Context) (r : Request) :=
  Authorization.Fits (project s) (proxy r.tx) (minted s c r)

theorem committed_post (h : (route s c r).committed = true) :
    run s c r = post s c.cosign r.tx (minted s c r) c.pages ((route s c r).charge s r) := by
  simp [run,finish,h,minted]

theorem mint_bound (hs : Coherent s) :
    s.rows.length + minted s c r - taken (proxy r.tx) ≤ 250 := by
  have base := hs.cap
  unfold minted
  cases h : route s c r with
  | full =>
    obtain ⟨g,_,ok,_⟩ := (route_full ..).mp h
    exact (cap_iff hs ((gate_iff ..).mp g).1).mp ((local_iff ..).mp ok).2.1
  | _ => simp only [Decision.count]; omega

theorem preserving (hs : Coherent s)
    (nowrap : (route s c r).committed = true → Fits s c r) :
    Coherent (run s c r) := by
  cases ok : (route s c r).committed with
  | false => simpa [run,finish,ok] using hs
  | true =>
    rw [committed_post ok]
    exact coherent hs (accepted ok).2.1 (nowrap ok) (mint_bound hs) _ _

theorem cleanup (hs : Coherent s) (ok : (route s c r).committed = true)
    (fit : Fits s c r) (hk : proxy r.tx = .ticket k) :
    find (run s c r) k = none ∧ reserved (run s c r) k = none := by
  rw [committed_post ok]
  exact no_orphan hs (accepted ok).2.1 fit hk _ _

/-- Arbitrary attempts for the same source. Rejections leave no consumed id. -/
inductive Trace : State → List Nat → State → Prop where
  | done (s : State) : Trace s [] s
  | attempt {s t : State} {c : Context} {r : Request} {ks : List Nat}
      (nowrap : (route s c r).committed = true → Fits s c r)
      (next : Trace (run s c r) ks t) :
      Trace s (if (route s c r).committed then (proxy r.tx).number :: ks else ks) t

theorem trace_projection {ks : List Nat} (tr : Trace s ks t) :
    Authorization.Trace (project s) ks (project t) := by
  induction tr with
  | done => exact .done _
  | @attempt s t c r ks fit _ ih =>
    cases h : (route s c r).committed with
    | false => simpa [run,finish,h] using ih
    | true =>
      rw [committed_post h,projection] at ih
      exact .commit ((check_iff ..).mp (accepted h).2.1) (fit h) ih

theorem trace_coherent {ks : List Nat} (tr : Trace s ks t) (hs : Coherent s) :
    Coherent t := by
  induction tr with
  | done => exact hs
  | attempt fit _ ih => exact ih (preserving hs fit)

theorem trace_no_replay {ks : List Nat} (tr : Trace s ks t) (hs : Coherent s) :
    ks.Nodup ∧ Coherent t ∧ ∀ k ∈ ks, Authorization.Spent (project t) k := by
  obtain ⟨nd,_,old⟩ := Authorization.trace_no_replay (trace_projection tr) hs.ordered
  exact ⟨nd,trace_coherent tr hs,old⟩

theorem trace_reject {ks : List Nat} (tr : Trace s ks t) (hs : Coherent s)
    (x : Tx) (cosign : Bool) (used : (proxy x).number ∈ ks) :
    check t cosign x ≠ .success := by
  rw [Ne,check_iff,Authorization.trace_rejects_old_ids (trace_projection tr) hs.ordered
    x.seq x.ticket (allowed t cosign x) used]
  decide



theorem fee_rejected (g : gate s c r = 0) (bad : checkFee s r < 0) :
    route s c r = .exclude (checkFee s r) ∧ run s c r = s := by
  have out : route s c r = .exclude (checkFee s r) := by simp [route,g,bad]
  exact ⟨out,discarded out⟩

theorem authorized (h : (route s c r).committed = true)
    (k : KeyManagement.Checks) (a : KeyManagement.State)
    (sender : a.account = s.source)
    (observed : c.sign = KeyManagement.sign k (header s r) a)
    (plain : k.ctx.parent = false) (real : k.ctx.dry = false)
    (solo : r.sig.signers = none) (noSponsor : k.sponsorSign = none)
    {id : Nat} (key : KeyManagement.derived k.derive (header s r) = some id) :
    a.regular = some id ∨ (StoredPolicy.disabled s.source.row = false ∧ owner s = id) := by
  have auth := ((gate_iff ..).mp (accepted h).1).2.2.2
  rw [observed] at auth
  have pass := (KeyManagement.single_gate (s := a) plain real solo noSponsor key).mp auth
  simpa only [KeyManagement.disabled,sender,header] using pass

def sample : State :=
  {source := {row := ⟨9,0,10,0,1210,50,SHAMap.zeroDigest⟩}}

def ctx : Context :=
  {view := ⟨⟨1000,100⟩,51,true⟩
   rules := {validity := .valid}
   cosign := true
   sign := .success
   seen := false
   remove := ⟨fun _ => true,fun _ _ => true⟩
   pages := fun _ => some 3}

def openTwo : Request :=
  {tx := ⟨10,none,[1],fun _ => 1,10⟩
   count := 2
   sig := {key := some PaymentPacket.fixture.key,signature := some PaymentPacket.fixture.sig}}

def spend : Request :=
  {openTwo with tx := ⟨0,some 12,[2],fun _ => 2,10⟩, count := 1}

def two := run sample ctx openTwo

theorem sample_success :
    route sample ctx openTwo = .full ∧ ids two = [11,12] ∧ two.source.row.sequence = 13 ∧
    route two ctx spend = .full ∧ ids (run two ctx spend) = [11,13] ∧
    (run two ctx spend).source.row.sequence = 14 ∧
    (run two ctx spend).source.row.balance = 1190 ∧ (run two ctx spend).count = some 2 := by
  decide

theorem sample_retry :
    let large := {ctx with large := true}
    route two large spend = .feeOnly 145 ∧ ids (run two large spend) = [11] ∧
      (run two large spend).source.row.sequence = 13 ∧
      (run two large spend).source.row.balance = 1190 ∧
      (run two large spend).source.row.owners = 1 ∧
      route two {large with retryLarge := true} spend = .exclude (-181) ∧
      ids (run two {large with retryLarge := true} spend) = [11,12] := by
  decide

theorem sample_failure :
    route sample {ctx with pages := fun i => if i = 0 then some 0 else none} openTwo =
      .feeOnly 121 ∧
    route two ctx {spend with count := 2} = .feeOnly 141 ∧
    route two ctx {spend with count := 250} = .feeOnly 121 ∧
    route two ctx {spend with count := 251} = .exclude (-266) ∧
    route two ctx {spend with tx := {spend.tx with fee := 1300}} = .feeOnly 136 := by
  decide



def held : State :=
  let p : Proposal := ⟨9,2,none,false,spend.tx.payload⟩
  {sample with
    source := {row := ⟨9,0,13,6,1100,50,SHAMap.zeroDigest⟩}
    count := some 1
    rows := [⟨9,12,1,none,some p⟩]}

theorem sample_reserved :
    route held ctx {spend with tx := {spend.tx with payload := [3]}} = .exclude (-82) ∧
    route held ctx spend = .full ∧ (run held ctx spend).source.row.owners = 1 ∧
    ids (run held ctx spend) = [13] ∧
    route held {ctx with full := .soft} spend = .feeOnly 147 ∧
    (run held {ctx with full := .soft} spend).count = none ∧
    (run held {ctx with full := .soft} spend).source.row.owners = 0 := by
  decide

theorem sample_history : Trace sample [10,12] (run two ctx spend) := by
  have h1 : (route sample ctx openTwo).committed = true → Fits sample ctx openTwo := by
    intro _
    unfold Fits Authorization.Fits
    decide
  have h2 : (route two ctx spend).committed = true → Fits two ctx spend := by
    intro _
    unfold Fits Authorization.Fits
    decide
  exact .attempt h1 (.attempt h2 (.done _))

theorem sample_safe : Coherent (run two ctx spend) ∧
    check (run two ctx spend) true spend.tx ≠ .success := by
  have hs : Coherent sample := by
    constructor <;> simp [sample,Authorization.WellFormed,project,ids,field]
  exact ⟨trace_coherent sample_history hs,trace_reject sample_history hs _ _ (by decide)⟩

#print axioms success
#print axioms charge_bounds
#print axioms partial_failure
#print axioms cleanup
#print axioms trace_no_replay
#print axioms trace_reject
#print axioms sample_safe


end XRPL.TicketCreate
