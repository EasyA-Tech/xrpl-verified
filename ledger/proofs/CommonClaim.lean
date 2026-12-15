import CommonStages

/-! Nonzero-source, single-signed direct XRP payment on an ordinary account.
    This is the common preclaim result, before the Payment-specific preclaim. -/
namespace XRPL.CommonClaim
open SHAMap
open CommonStages
open PaymentPacket (Packet)
open RootCodec (Row)
open Pipeline (Policy State)
open FeeSettings (Schedule)

def auth (x : Row) : Authorization.Root := ⟨StoredPolicy.disabled x,none⟩

def signature (e : Policy) (p : Packet) : Signature :=
  {signer := if PaymentPacket.keyOK p.key then some (e.signer p.key) else none}

def early (e : Policy) (p : Packet) (source : Option Row) (seen : Bool) : Early :=
  preSig
    (checkSeqProxy (source.map Row.sequence) p.seq none false false false)
    (checkPriorTxAndLastLedger (source.map fun _ => none) none 0 none seen)
    (checkSponsor none none)
    (invokeCheckPermission none ⟨false,false,false,false,false⟩ .noDelegate)
    (checkSign (initiator p.src none) (source.map auth) (signature e p))

/-- The ordinary payer branch uses the full balance regardless of reserve. -/
def feesFor (p : Packet) (source : Option Row) (minimum : Option Int) : Int :=
  checkFee (some p.fee) false minimum (getFeePayer p.src none none)
    (source.map fun x => .account x.balance 0)

def decision (e : Policy) (fees : Schedule) (p : Packet) (source : Option Row)
    (seen : Bool) (scale : Option (Int → Int)) : Int :=
  common p.src (early e p source seen) (.calculated (calculateBaseFee fees 0 0))
    (fun base => feesFor p source (scale.map fun f => f base))

def direct (e : Policy) (fees : Schedule) (p : Packet) (source : Option Row) (seen : Bool) : Int :=
  decision e fees p source seen none

def opened (e : Policy) (fees : Schedule) (p : Packet) (source : Option Row) (seen : Bool)
    (scale : Int → Int) : Int :=
  decision e fees p source seen (some scale)

variable {e : Policy} {fees : Schedule} {p : Packet} {x y : Row} {seen : Bool}
  {scale : Int → Int} {s : State} {t : Tree} {h : Hash} {f : StoredPolicy.Fees}

theorem signature_valid (valid : PaymentPacket.Valid p) (e : Policy) :
    signature e p = {signer := some (e.signer p.key)} := by simp [signature,valid.key.ok]

theorem early_success (valid : PaymentPacket.Valid p) :
    early e p (some x) seen = .success ↔
      p.seq = x.sequence ∧ seen = false ∧ StoredPolicy.disabled x = false ∧
        p.src = e.signer p.key := by
  rw [early,preSig_iff,signature_valid valid]
  change (checkSeqProxy (some x.sequence) p.seq none false false false = .success ∧
    checkPriorTxAndLastLedger (some none) none 0 none seen = .success ∧
    Early.success = .success ∧ Early.success = .success ∧
    checkSign p.src (some (auth x)) {signer := some (e.signer p.key)} = .success) ↔ _
  rw [prior_success,signer_gate,Authorization.single_iff]
  have ordinary : checkSeqProxy (some x.sequence) p.seq none false false false = .success ↔
      p.seq = x.sequence := by
    by_cases eq : p.seq = x.sequence
    · simp [checkSeqProxy,eq]
    simp [checkSeqProxy,eq,Ne.symm eq,ite_eq_iff]
  rw [ordinary]
  simp [auth]

theorem fee_formula (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (minimum : Option Int) :
    feesFor p (some x) minimum =
      if minimum.any (fun due => decide (p.fee < due)) then -394
      else paymentFunds minimum.isSome p.fee x.balance :=
  fee_decision valid.fee ok.balance.1 rfl minimum

theorem direct_eq (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    direct e fees p (some x) seen =
      if early e p (some x) seen ≠ .success then code (early e p (some x) seen)
      else paymentFunds false p.fee x.balance := by
  have nonzero := Nat.ne_of_gt valid.src.1
  simp [direct,decision,common,nonzero,fee_formula valid ok]

theorem missing_source (valid : PaymentPacket.Valid p) (e : Policy) (fees : Schedule)
    (seen : Bool) (mode : Option (Int → Int)) :
    decision e fees p none seen mode = -96 := by
  have nonzero := Nat.ne_of_gt valid.src.1
  simp [decision,common,nonzero,early,preSig,checkSeqProxy,code]

theorem direct_success (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    direct e fees p (some x) seen = 0 ↔
      p.seq = x.sequence ∧ seen = false ∧ StoredPolicy.disabled x = false ∧
        p.src = e.signer p.key ∧ p.fee ≤ x.balance := by
  rw [direct_eq valid ok]
  simp [ite_eq_iff,code_zero,funds_success]
  simp [early_success valid,and_assoc]

theorem direct_shortfall (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    direct e fees p (some x) seen = 136 ↔
      p.seq = x.sequence ∧ seen = false ∧ StoredPolicy.disabled x = false ∧
        p.src = e.signer p.key ∧ 0 < x.balance ∧ x.balance < p.fee := by
  rw [direct_eq valid ok]
  have ne : code (early e p (some x) seen) ≠ 136 :=
    fun eq => by have := nonpositive (early e p (some x) seen); omega
  simp [ite_eq_iff,ne,funds_shortfall,early_success valid,and_assoc]
  exact fun _ _ _ _ => and_comm

theorem pre (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (passed : direct e fees p (some x) seen = 0)
    (sig : e.verify p.key p.sig (PaymentPacket.signingBytes p) = true)
    (fits : p.seq + 1 < 2^32) (untagged : StoredPolicy.tagRequired y = false)
    (cap : p.fee < Accounting.cap) : StoredPolicy.Pre e p x y := by
  obtain ⟨seq,_,enabled,derived,funds⟩ := (direct_success valid ok).mp passed
  exact ⟨sig,enabled,derived,seq,fits,untagged,funds,cap⟩

theorem sign_order (valid : PaymentPacket.Valid p) :
    checkSign (initiator p.src none) (some (auth x)) (signature e p) =
      if p.src ≠ e.signer p.key then .badAuth
      else if StoredPolicy.disabled x then .masterDisabled else .success := by
  rw [signature_valid valid]
  change checkSingleSign p.src (e.signer p.key) (auth x) = _
  by_cases same : p.src = e.signer p.key <;> cases bit : StoredPolicy.disabled x <;>
    simp [checkSingleSign,auth,same,bit]

theorem early_order (valid : PaymentPacket.Valid p) :
    early e p (some x) seen =
      if x.sequence < p.seq then .preSeq
      else if p.seq < x.sequence then .pastSeq
      else if seen then .already
      else if p.src ≠ e.signer p.key then .badAuth
      else if StoredPolicy.disabled x then .masterDisabled else .success := by
  simp only [early,Option.map,sign_order valid,seq_ordinary]
  have prior : checkPriorTxAndLastLedger (some none) none 0 none seen =
      if seen then .already else .success := by cases seen <;> rfl
  rw [prior]
  by_cases future : x.sequence < p.seq
  · simp [future,preSig]
  by_cases past : p.seq < x.sequence
  · simp [future,past,preSig]
  cases seen <;> simp [future,past,preSig,checkSponsor,ordinary_permission]

theorem decision_order (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (mode : Option (Int → Int)) :
    decision e fees p (some x) seen mode =
      if x.sequence < p.seq then -92
      else if p.seq < x.sequence then -190
      else if seen then -198
      else if p.src ≠ e.signer p.key then -196
      else if StoredPolicy.disabled x then -188
      else if mode.any (fun fn => decide (p.fee < fn fees.base)) then -394
      else if x.balance < p.fee then
        if 0 < x.balance ∧ mode.isNone = true then 136 else -97
      else 0 := by
  rw [decision,common,if_neg (Nat.ne_of_gt valid.src.1),early_order valid,single_fee]
  by_cases future : x.sequence < p.seq
  · simp [future,code]
  by_cases past : p.seq < x.sequence
  · simp [future,past,code]
  by_cases dup : seen = true
  · simp [future,past,dup,code]
  by_cases signed : p.src = e.signer p.key
  · by_cases off : StoredPolicy.disabled x = true
    · simp [future,past,dup,signed,off,code]
    cases mode <;> simp [future,past,dup,signed,off,fee_formula valid ok,paymentFunds]
  simp [future,past,dup,signed,code]

theorem direct_order (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    direct e fees p (some x) seen =
      if x.sequence < p.seq then -92
      else if p.seq < x.sequence then -190
      else if seen then -198
      else if p.src ≠ e.signer p.key then -196
      else if StoredPolicy.disabled x then -188
      else if x.balance < p.fee then if 0 < x.balance then 136 else -97
      else 0 := by
  simp [direct,decision_order valid ok]

theorem direct_retry (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    direct e fees p (some x) seen = -97 ↔
      p.seq = x.sequence ∧ seen = false ∧ StoredPolicy.disabled x = false ∧
        p.src = e.signer p.key ∧ x.balance = 0 ∧ 0 < p.fee := by
  have lo := ok.balance.1
  rw [direct_order valid ok]
  simp [ite_eq_iff]
  constructor
  · rintro ⟨_,_,a,b,c,_,_⟩
    exact ⟨by omega,a,c,b,by omega,by omega⟩
  rintro ⟨_,a,c,b,_,_⟩
  exact ⟨by omega,by omega,a,b,c,by omega,by omega⟩

theorem direct_codes (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    direct e fees p (some x) seen ∈ ([-92,-190,-198,-196,-188,136,-97,0] : List Int) := by
  rw [direct_order valid ok]
  repeat' (first | decide | split)

theorem closed_independent (e : Policy) (a b : Schedule) (p : Packet) (source : Option Row)
    (seen : Bool) :
    direct e a p source seen = direct e b p source seen := rfl

theorem open_order (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    opened e fees p (some x) seen scale =
      if x.sequence < p.seq then -92
      else if p.seq < x.sequence then -190
      else if seen then -198
      else if p.src ≠ e.signer p.key then -196
      else if StoredPolicy.disabled x then -188
      else if p.fee < scale fees.base then -394
      else if x.balance < p.fee then -97
      else 0 := by
  simp [opened,decision_order valid ok]

theorem open_success (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    opened e fees p (some x) seen scale = 0 ↔
      direct e fees p (some x) seen = 0 ∧ scale fees.base ≤ p.fee := by
  rw [open_order valid ok,direct_order valid ok]
  simp [ite_eq_iff]
  repeat rw [← and_assoc]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,m⟩,n⟩
    exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,n⟩,m⟩
  rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,n⟩,m⟩
  exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,m⟩,n⟩

theorem open_no_tec (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) :
    opened e fees p (some x) seen scale ≤ 0 := by
  rw [open_order valid ok]
  repeat' (first | decide | split)

theorem direct_likely (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) (retry : Bool) :
    likely retry (direct e fees p (some x) seen) = true ↔
      direct e fees p (some x) seen = 0 ∨
        (direct e fees p (some x) seen = 136 ∧ retry = false) := by
  rw [likely_iff]
  have range := direct_codes (e := e) (fees := fees) (seen := seen) valid ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at range
  have only : 100 ≤ direct e fees p (some x) seen ↔ direct e fees p (some x) seen = 136 := by
    rcases range with a|a|a|a|a|a|a|a <;> rw [a] <;> decide
  rw [only]

theorem zero_sequence (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (txZero : p.seq = 0) (accountZero : x.sequence = 0) :
    direct e fees p (some x) seen = 0 ↔
      seen = false ∧ StoredPolicy.disabled x = false ∧
        p.src = e.signer p.key ∧ p.fee ≤ x.balance := by
  simp [direct_success valid ok,txZero,accountZero]

theorem wraps_separate (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x)
    (passed : direct e fees p (some x) seen = 0) :
    p.seq + 1 < 2^32 ↔ x.sequence ≠ 2^32 - 1 := by
  have equal := ((direct_success valid ok).mp passed).1
  have bound := valid.seq
  omega

theorem pre_iff (valid : PaymentPacket.Valid p) (ok : RootCodec.Valid x) (fees : Schedule) :
    StoredPolicy.Pre e p x y ↔
      direct e fees p (some x) false = 0 ∧
      e.verify p.key p.sig (PaymentPacket.signingBytes p) = true ∧
      p.seq + 1 < 2^32 ∧ StoredPolicy.tagRequired y = false ∧ p.fee < Accounting.cap := by
  constructor
  · intro pr
    exact ⟨(direct_success valid ok).mpr
      ⟨pr.seq,rfl,pr.masterEnabled,pr.derived,pr.feeFunds⟩,
      pr.signature,pr.fits,pr.untagged,pr.feeCap⟩
  rintro ⟨pass,sig,fit,tag,cap⟩
  exact pre valid ok pass sig fit tag cap

theorem application_iff (codec : Pipeline.CodecOK e) (ok : Mutation.canonical s.tree)
    (valid : PaymentPacket.Valid p) (snap : StoredPolicy.Snapshot e s t p x y)
    (fees : Schedule) (read : FeeSettings.policyFees fees = some f) (h : Hash) :
    (∃ u, Pipeline.step (StoredPolicy.policy e f h t) s (PaymentPacket.encode p) = some (p,u)) ↔
      direct e fees p (some x) false = 0 ∧
      e.verify p.key p.sig (PaymentPacket.signingBytes p) = true ∧
      p.seq + 1 < 2^32 ∧ StoredPolicy.tagRequired y = false ∧
      StoredPolicy.deposit f h t p y ∧
      p.amount + (fees.reserve + fees.increment * (x.owners : Int)) ≤ x.balance ∧
      p.amount + p.fee ≤ x.balance := by
  have v := (RootView.read_iff.mp snap.src).1
  rw [StoredPolicy.step_iff codec ok valid snap,StoredPolicy.admission_split valid snap,
    pre_iff valid v fees,StoredPolicy.local_success snap,FeeSettings.account_reserve read]
  constructor
  · rintro ⟨⟨passed,sig,fit,tag,_⟩,⟨reserve,budget⟩,deposit⟩
    exact ⟨passed,sig,fit,tag,deposit,reserve,budget⟩
  rintro ⟨passed,sig,fit,tag,deposit,reserve,budget⟩
  have cap : p.fee < Accounting.cap := by
    have total := snap.total
    have upper := snap.cap
    have dest := (RootView.read_iff.mp snap.dst).1.balance.1
    have pos := (show 0 < p.amount from valid.amount.1)
    omega
  exact ⟨⟨passed,sig,fit,tag,cap⟩,⟨reserve,budget⟩,deposit⟩

/-- On the same snapshot, a closed fee shortfall has a positive payable
    balance strictly below the supply cap. No destination record is needed. -/
theorem shortfall_ready (valid : PaymentPacket.Valid p)
    (source : RootView.read t (e.key p.src) = some x)
    (sourceAt : Pipeline.readAt e s (e.key p.src) = some (RootCodec.project x))
    (sig : e.verify p.key p.sig (PaymentPacket.signingBytes p) = true)
    (fit : p.seq + 1 < 2^32) (covered : x.balance ≤ s.supply) (cap : s.supply ≤ Accounting.cap)
    (low : direct e fees p (some x) seen = 136) (f : StoredPolicy.Fees) (h : Hash) :
    FeeOnly.Ready (StoredPolicy.policy e f h t) s (PaymentPacket.encode p) p
      (RootCodec.project x) := by
  have ok := (RootView.read_iff.mp source).1
  obtain ⟨seq,_,enabled,derived,pos,less⟩ := (direct_shortfall valid ok).mp low
  refine ⟨valid,rfl,sourceAt,⟨sig,(StoredPolicy.master source).mpr ⟨enabled,derived⟩,seq,fit,
    ok.balance.1,Or.inr pos,covered,cap,?_⟩⟩
  have bound : p.fee ≤ Accounting.cap := valid.fee.2
  rw [FeeOnly.charge_min]
  change min p.fee x.balance < Accounting.cap
  omega

/-- Conditional reset effect. The caller must reach the ordinary reset
    branch and discharge further invariant, size and metadata checks. -/
theorem shortfall_reset (codec : Pipeline.CodecOK e) (ok : Mutation.canonical s.tree)
    (valid : PaymentPacket.Valid p) (source : RootView.read t (e.key p.src) = some x)
    (sourceAt : Pipeline.readAt e s (e.key p.src) = some (RootCodec.project x))
    (sig : e.verify p.key p.sig (PaymentPacket.signingBytes p) = true)
    (fit : p.seq + 1 < 2^32) (covered : x.balance ≤ s.supply) (cap : s.supply ≤ Accounting.cap)
    (low : direct e fees p (some x) seen = 136) (f : StoredPolicy.Fees) (h : Hash)
    (tentative : State) :
    ∃ u, Settlement.attempt (StoredPolicy.policy e f h t) s
        ⟨PaymentPacket.encode p,.reset tentative none⟩ = some (.charged p x.balance,u) ∧
      Settlement.Commit (StoredPolicy.policy e f h t) s (PaymentPacket.encode p)
        (.charged p x.balance) u ∧
      Pipeline.readAt e u (e.key p.src) = some ⟨0,x.sequence+1,(RootCodec.project x).passwordSpent⟩ ∧
      u.supply + x.balance = s.supply := by
  have ready := shortfall_ready valid source sourceAt sig fit covered cap low f h
  have codec' : Pipeline.CodecOK (StoredPolicy.policy e f h t) :=
    ⟨codec.inverse,codec.canonical⟩
  obtain ⟨r,run,same,claim⟩ := FeeOnly.can_reset codec' ok ready tentative
  have less := ((direct_shortfall valid (RootView.read_iff.mp source).1).mp low).2.2.2.2.2
  have enough : (RootCodec.project x).balance < r.packet.fee := by rw [same]; exact less
  obtain ⟨_,paid,zero⟩ := FeeOnly.shortfall claim enough
  have seq := (FeeOnly.sequence claim).1
  have saved := (FeeOnly.source_only codec' ok claim).2.1
  have burn := claim.burn
  change r.fee = x.balance at paid
  have attempted : Settlement.attempt (StoredPolicy.policy e f h t) s
      ⟨PaymentPacket.encode p,.reset tentative none⟩ = some (.charged p x.balance,r.post) := by
    simp [Settlement.attempt,run,same,paid]
  refine ⟨r.post,attempted,Settlement.commit_of_attempt attempted,?_,by omega⟩
  rw [same] at saved zero seq
  change Pipeline.readAt e r.post (e.key p.src) = _ at saved
  rw [saved]
  let rowAfter := FeeOnly.debited (RootCodec.project x) p r.fee
  change some rowAfter = _
  change rowAfter.balance = 0 at zero
  change rowAfter.sequence = x.sequence + 1 at seq
  rw [← zero,← seq]
  rfl

/-- Membership in the transaction collection for this view. OpenView's
    txExists checks the view-local set, without a fallback to its parent. -/
def seenIn (h : Hash) (txs : Tree) (p : Packet) : Bool :=
  (TreeUpdate.get txs (TxMap.txID h (.paid p))).isSome

def stored (e : Policy) (fees : Schedule) (h : Hash) (accounts txs : Tree) (p : Packet) : Int :=
  direct e fees p (TreeUpdate.getRow accounts (e.key p.src)) (seenIn h txs p)

variable {rs : List Settlement.Receipt} {m : TxMap.Meta} {txs : Tree}

theorem same_id (h : Hash) (r : Settlement.Receipt) :
    TxMap.txID h (.paid (Settlement.packet r)) = TxMap.txID h r := by cases r <;> rfl

theorem seen_iff (built : TxMap.Built h m rs txs) :
    seenIn h txs p = true ↔ ∃ r ∈ rs, TxMap.txID h r = TxMap.txID h (.paid p) := by
  rw [seenIn,TreeUpdate.get_eq,Option.isSome_iff_exists]
  constructor
  · rintro ⟨a,hit⟩
    obtain ⟨r,mem,eq,_⟩ := (TxMap.lookup_iff built _ _).mp hit
    exact ⟨r,mem,eq⟩
  rintro ⟨r,mem,eq⟩
  exact ⟨_,by rw [← eq]; exact built.get r mem⟩

theorem seen_of_packet (built : TxMap.Built h m rs txs)
    (mem : p ∈ rs.map Settlement.packet) : seenIn h txs p = true := by
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem
  exact (seen_iff built).mpr ⟨r,member,(same_id h r).symm⟩

theorem unexpected_duplicate (valid : PaymentPacket.Valid p) (built : TxMap.Built h m rs txs)
    (found : seenIn h txs p = true) (missing : p ∉ rs.map Settlement.packet) :
    ∃ r ∈ rs, TxMap.idInput r ≠ TxMap.idInput (.paid p) ∧
      h (TxMap.idInput r) = h (TxMap.idInput (.paid p)) := by
  obtain ⟨r,mem,eq⟩ := (seen_iff built).mp found
  refine ⟨r,mem,?_,eq⟩
  intro same
  have bytes := TxMap.id_binding (built.valid r mem) (q := .paid p) valid same
  have equal := PaymentPacket.encode_injective (built.valid r mem) valid bytes
  exact missing (List.mem_map.mpr ⟨r,mem,equal⟩)

theorem fresh_prefix {r : Settlement.Receipt} {rest : List Settlement.Receipt}
    (built : TxMap.Built h m rs txs)
    (unique : ((rs ++ r :: rest).map (TxMap.txID h)).Nodup) :
    seenIn h txs (Settlement.packet r) = false := by
  rw [List.map_append,List.map_cons,List.Nodup,List.pairwise_append] at unique
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,mem,same⟩ := (seen_iff built).mp yes
  rw [same_id] at same
  exact unique.2.2 _ (List.mem_map_of_mem (f := TxMap.txID h) mem) _ List.mem_cons_self same

theorem stored_eq (e : Policy) (fees : Schedule) (h : Hash) (txs : Tree)
    (source : RootView.read t (e.key p.src) = some x) :
    stored e fees h t txs p = direct e fees p (some x) (seenIn h txs p) := by
  have found : TreeUpdate.getRow t (e.key p.src) = some x := by
    rw [TreeUpdate.getRow,TreeUpdate.get_eq]
    exact source
  rw [stored,found]

theorem stored_success (valid : PaymentPacket.Valid p)
    (source : RootView.read t (e.key p.src) = some x)
    (built : TxMap.Built h m rs txs) :
    stored e fees h t txs p = 0 ↔
      p.seq = x.sequence ∧
      (∀ r ∈ rs, TxMap.txID h r ≠ TxMap.txID h (.paid p)) ∧
      StoredPolicy.disabled x = false ∧ p.src = e.signer p.key ∧ p.fee ≤ x.balance := by
  rw [stored_eq e fees h txs source,direct_success valid (RootView.read_iff.mp source).1,
    ← Bool.not_eq_true,seen_iff built]
  simp

theorem tx_in_view (valid : PaymentPacket.Valid p)
    (source : RootView.read t (e.key p.src) = some x)
    (built : TxMap.Built h m rs txs)
    (mem : p ∈ rs.map Settlement.packet) (same : p.seq = x.sequence) :
    stored e fees h t txs p = -198 := by
  rw [stored_eq e fees h txs source,direct_order valid (RootView.read_iff.mp source).1,
    seen_of_packet built mem]
  simp [same]

theorem stored_pre (valid : PaymentPacket.Valid p)
    (source : RootView.read t (e.key p.src) = some x)
    (passed : stored e fees h t txs p = 0)
    (sig : e.verify p.key p.sig (PaymentPacket.signingBytes p) = true)
    (fits : p.seq + 1 < 2^32) (untagged : StoredPolicy.tagRequired y = false)
    (cap : p.fee < Accounting.cap) :
    seenIn h txs p = false ∧ StoredPolicy.Pre e p x y := by
  rw [stored_eq e fees h txs source] at passed
  have v := (RootView.read_iff.mp source).1
  exact ⟨((direct_success valid v).mp passed).2.1,pre valid v passed sig fits untagged cap⟩

/-- A synthetic table for the structurally valid PaymentPacket fixture.
    No cryptographic assertion is made about that fixture. -/
def sampleRow (seq flags : Nat) (balance : Int) : Row :=
  ⟨1,flags,seq,0,balance,0,zeroDigest⟩

def sampleResults (e : Policy) (fees : Schedule) : List Int :=
  let p := PaymentPacket.fixture
  let src := {e with signer := fun _ => 1}
  let other := {e with signer := fun _ => 2}
  [direct src fees p none true,
   direct src fees p (some (sampleRow 0 0 0)) true,
   direct src fees p (some (sampleRow 2 0 0)) true,
   direct other fees p (some (sampleRow 1 0 0)) true,
   direct other fees p (some (sampleRow 1 0x100000 0)) false,
   direct src fees p (some (sampleRow 1 0x100000 0)) false,
   direct src fees p (some (sampleRow 1 0 0)) false,
   direct src fees p (some (sampleRow 1 0 11)) false,
   direct src fees p (some (sampleRow 1 0 12)) false,
   opened src fees p (some (sampleRow 1 0 0)) false (fun _ => 13),
   opened src fees p (some (sampleRow 1 0 11)) false (fun _ => 12),
   opened src fees p (some (sampleRow 1 0 12)) false (fun _ => 12)]

theorem sample_codes (e : Policy) (fees : Schedule) :
    sampleResults e fees = [-96,-92,-190,-198,-196,-188,-97,136,0,-394,-97,0] := by
  rfl

#print axioms direct_order
#print axioms direct_success
#print axioms direct_shortfall
#print axioms open_success
#print axioms direct_likely
#print axioms application_iff
#print axioms shortfall_reset
#print axioms unexpected_duplicate
#print axioms stored_success
#print axioms sample_codes

end XRPL.CommonClaim
