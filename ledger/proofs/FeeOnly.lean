import Pipeline

/-! Plain closed-ledger fee-only replacement. No ticket, sponsorship, delegation,
    preserved deletions or other side effects. The caller selects this path after
    a resettable result and assumes the additional protocol checks and size fit. -/
namespace XRPL.FeeOnly

open PaymentPacket AccountJournal SHAMap Pipeline
open scoped Classical
noncomputable section

structure Context where
  original : State
  tentative : State

def discard (c : Context) : State := c.original

structure Result where
  packet : Packet
  post : State
  fee : Int

def charge (a : Account) (requested : Int) : Int :=
  Accounting.resetFee .ordinary a.balance requested

theorem charge_min (a : Account) (requested : Int) :
    charge a requested = min requested a.balance := by
  simp only [charge,Accounting.resetFee]
  split <;> omega

/-- Authorization and state premises supplied by the caller. The fee
    invariant applies to the amount actually charged. -/
structure Checks (e : Policy) (s : State) (p : Packet) (a : Account) : Prop where
  signature : e.verify p.key p.sig (signingBytes p) = true
  authorized : Authorization.single p.src (e.signer p.key) (e.root s.tree p.src) = true
  seqEq : p.seq = a.sequence
  fits : p.seq + 1 < 2^32
  nonnegative : 0 ≤ a.balance
  payable : p.fee = 0 ∨ 0 < a.balance
  covered : a.balance ≤ s.supply
  upper : s.supply ≤ Accounting.cap
  limit : charge a p.fee < Accounting.cap

structure Ready (e : Policy) (s : State) (bs : List Nat) (p : Packet) (a : Account) : Prop where
  valid : Valid p
  wire : bs = PaymentPacket.encode p
  source : readAt e s (e.key p.src) = some a
  checks : Checks e s p a

def debited (a : Account) (p : Packet) (f : Int) : Account :=
  {a with balance := a.balance - f, sequence := (p.seq + 1) % 2^32}

def edits (e : Policy) (p : Packet) (a : Account) (f : Int) : List Mutation.Edit :=
  [.update (e.key p.src) (e.pack (e.key p.src) (debited a p f))]

/-- A retry may supply the already capped fee. It never takes the source
    balance or the ledger supply from the tentative state. -/
def reset (e : Policy) (c : Context) (bs : List Nat) (prior : Option Int) :
    Option Result := do
  let s := discard c
  let p ← PaymentPacket.decode bs
  let a ← readAt e s (e.key p.src)
  let requested := prior.getD p.fee
  if Checks e s p a ∧ (requested = p.fee ∨ requested = charge a p.fee) then
    let f := charge a requested
    let t ← Mutation.commit s.tree (edits e p a f)
    some ⟨p,⟨t,s.supply - f⟩,f⟩
  else none

variable {e : Policy} {s t u : State} {bs : List Nat} {p : Packet} {a b : Account}
  {prior : Option Int} {r : Result}

theorem discard_independent (e : Policy) (s t u : State) (bs : List Nat) (prior : Option Int) :
    reset e ⟨s,t⟩ bs prior = reset e ⟨s,u⟩ bs prior := rfl

theorem capped_once (a : Account) (p : Packet) (requested : Int)
    (ok : requested = p.fee ∨ requested = charge a p.fee) :
    charge a requested = charge a p.fee := by
  rcases ok with rfl | rfl
  · rfl
  · exact Accounting.reset_idempotent .ordinary _ _

structure Claim (e : Policy) (s : State) (bs : List Nat) (r : Result) (a : Account) : Prop where
  ready : Ready e s bs r.packet a
  capped : r.fee = charge a r.packet.fee
  writes : Mutation.commit s.tree (edits e r.packet a r.fee) = some r.post.tree
  burn : r.post.supply = s.supply - r.fee

theorem reset_iff :
    reset e ⟨s,t⟩ bs prior = some r ↔
      ∃ a, Claim e s bs r a ∧ (prior.getD r.packet.fee = r.packet.fee ∨
        prior.getD r.packet.fee = charge a r.packet.fee) := by
  constructor
  · intro run
    simp only [reset,discard,Option.bind_eq_bind,Option.bind_eq_some] at run
    obtain ⟨q,hq,x,hx,h⟩ := run
    split at h
    · rename_i pass
      simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq] at h
      obtain ⟨tree,write,rfl⟩ := h
      obtain ⟨v,wire⟩ := (decode_iff ..).mp hq
      exact ⟨x,⟨⟨v,wire,hx,pass.1⟩,capped_once _ _ _ pass.2,write,rfl⟩,pass.2⟩
    · contradiction
  · rintro ⟨x,ok,accept⟩
    have dec := (decode_iff ..).mpr ⟨ok.ready.valid,ok.ready.wire⟩
    have eq := (capped_once _ _ _ accept).trans ok.capped.symm
    simp only [reset,discard,dec,Option.bind_eq_bind,Option.some_bind,ok.ready.source,
      if_pos (And.intro ok.ready.checks accept),eq,ok.writes,← ok.burn]

theorem can_reset (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Ready e s bs p a) (tentative : State) :
    ∃ r, reset e ⟨s,tentative⟩ bs none = some r ∧ r.packet = p ∧ Claim e s bs r a := by
  have reads := (read_iff codec ..).mp h.source
  let f := charge a p.fee
  have enough : Mutation.ready s.tree (edits e p a f) := by
    simp [Mutation.ready, edits, Mutation.Edit.key, Mutation.Edit.enabled, reads]
  obtain ⟨tree,done⟩ := (Mutation.ready_iff ok.1 enough.1).mp enough
  let r : Result := ⟨p,⟨tree,s.supply-f⟩,f⟩
  have applied : Claim e s bs r a := ⟨h,rfl,done,rfl⟩
  exact ⟨r,reset_iff.mpr ⟨a,applied,Or.inl rfl⟩,rfl,applied⟩

/-- Both original and reduced fee inputs reconstruct the identical state
    and fee. This holds even when the discarded view already contains a burn. -/
theorem no_double_charge (run : reset e ⟨s,t⟩ bs prior = some r) (u : State) :
    reset e ⟨s,u⟩ bs (some r.fee) = some r ∧
    reset e ⟨s,u⟩ bs (some r.packet.fee) = some r ∧
    reset e ⟨s,r.post⟩ bs none = some r ∧
    r.post.supply + r.fee = s.supply := by
  obtain ⟨x,ok,_⟩ := reset_iff.mp run
  exact ⟨reset_iff.mpr ⟨x,ok,Or.inr ok.capped⟩,
    reset_iff.mpr ⟨x,ok,Or.inl rfl⟩,reset_iff.mpr ⟨x,ok,Or.inl rfl⟩,
    by rw [ok.burn]; omega⟩

theorem source_only (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Claim e s bs r a) :
    Mutation.canonical r.post.tree ∧
    readAt e r.post (e.key r.packet.src) = some (debited a r.packet r.fee) ∧
    ∀ k, k ≠ e.key r.packet.src →
      lookup k 0 r.post.tree = lookup k 0 s.tree ∧ readAt e r.post k = readAt e s k := by
  have law := (Mutation.commit_correct ok.1 h.writes).2
  refine ⟨Mutation.commit_canonical ok h.writes,(read_iff codec ..).mpr ?_,fun k ne => ?_⟩
  · rw [law]
    simp [edits,Mutation.replay,Mutation.Edit.key,Mutation.Edit.value]
  · have same : lookup k 0 r.post.tree = lookup k 0 s.tree := by
      rw [law]
      simp [edits,Mutation.replay,Mutation.Edit.key,Ne.symm ne]
    exact ⟨same,by simp only [readAt,same]⟩

theorem sequence (h : Claim e s bs r a) :
    (debited a r.packet r.fee).sequence = a.sequence + 1 ∧
    (debited a r.packet r.fee).sequence < 2^32 ∧
    (debited a r.packet r.fee).passwordSpent = a.passwordSpent := by
  have check := h.ready.checks
  simp only [debited,Nat.mod_eq_of_lt check.fits]
  exact ⟨by rw [check.seqEq],check.fits,trivial⟩

theorem limits (h : Claim e s bs r a) :
    r.fee = min r.packet.fee a.balance ∧ 0 ≤ r.fee ∧ r.fee ≤ r.packet.fee ∧
    0 ≤ (debited a r.packet r.fee).balance ∧
    (debited a r.packet r.fee).balance + r.fee = a.balance ∧
    0 ≤ r.post.supply ∧ r.post.supply ≤ s.supply ∧
    r.post.supply + r.fee = s.supply := by
  have paid : 0 ≤ r.packet.fee := h.ready.valid.fee.1
  have covered := h.ready.checks.covered
  obtain ⟨lo,auth,funds⟩ := Accounting.reset_limits (payer := .ordinary)
    True.intro h.ready.checks.nonnegative paid
  rw [h.burn,h.capped]
  refine ⟨charge_min _ _,lo,auth,?_,?_,?_,?_,?_⟩ <;>
    simp only [debited,charge] <;> omega

theorem shortfall (h : Claim e s bs r a) (low : a.balance < r.packet.fee) :
    0 < a.balance ∧ r.fee = a.balance ∧ (debited a r.packet r.fee).balance = 0 := by
  have z := h.ready.checks.nonnegative
  have hz := h.ready.checks.payable
  have eq : r.fee = a.balance := by rw [(limits h).1]; omega
  exact ⟨by omega,eq,by simp [debited,eq]⟩

theorem accounting (h : Claim e s bs r a) (frame : List Accounting.Entry) :
    Accounting.Commit ⟨.account a.balance :: frame,s.supply⟩
      ⟨.account (debited a r.packet r.fee).balance :: frame,r.post.supply⟩
      r.fee r.packet.fee := by
  have check := h.ready.checks
  obtain ⟨lo,auth,funds⟩ := Accounting.reset_limits (payer := .ordinary)
    True.intro check.nonnegative (show 0 ≤ r.packet.fee from h.ready.valid.fee.1)
  have pass := Accounting.fee_accounting (payer := .ordinary)
    (Int.le_trans check.covered check.upper) lo check.limit funds auth
  rw [h.burn,h.capped]
  exact .apply _ frame (.refl _) (.refl _) pass rfl

theorem stale_after_claim (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Claim e s bs r a) (tentative : State) (fee : Option Int) :
    reset e ⟨r.post,tentative⟩ bs fee = none := by
  cases next : reset e ⟨r.post,tentative⟩ bs fee with
  | none => rfl
  | some out =>
    obtain ⟨x,hx,_⟩ := reset_iff.mp next
    have eq := encode_injective hx.ready.valid h.ready.valid
      (hx.ready.wire.symm.trans h.ready.wire)
    have read := hx.ready.source
    rw [eq,(source_only codec ok h).2.1] at read
    have bad := hx.ready.checks.seqEq
    rw [eq,← Option.some.inj read,(sequence h).1,h.ready.checks.seqEq] at bad
    omega

/-- Match the numeric retry model using any external verdicts. This
    identifies its candidate before the external checks select a result. -/
theorem retry_candidate (h : Claim e s bs r a) (frame : List Accounting.Entry)
    (extra fits : Int → Bool) :
    let retry : Accounting.Retry := ⟨.ordinary,a.balance,frame,extra,fits⟩
    let base : Accounting.State := ⟨.account a.balance :: frame,s.supply⟩
    let candidate := retry.claim r.packet.fee
    candidate.basedAt base ∧ candidate.fee = r.fee ∧
      candidate.post base =
        ⟨.account (debited a r.packet r.fee).balance :: frame,r.post.supply⟩ ∧
      candidate.passes r.packet.fee = extra r.fee ∧ candidate.fit = fits r.fee := by
  have check := h.ready.checks
  obtain ⟨lo,auth,funds⟩ := Accounting.reset_limits (payer := .ordinary)
    True.intro check.nonnegative (show 0 ≤ r.packet.fee from h.ready.valid.fee.1)
  have pass := Accounting.fee_accounting (payer := .ordinary)
    (Int.le_trans check.covered check.upper) lo check.limit funds auth
  dsimp only
  rw [h.burn,h.capped]
  exact ⟨.refl _,rfl,rfl,by simp only [Accounting.Candidate.passes,
    Accounting.Retry.claim,charge,pass,Bool.and_true],rfl⟩

/-- An otherwise successful Payment satisfies the local reset premises.
    Which result is selected is a distinct question. -/
theorem payment_ready (run : Applied e s bs p t a b) : Ready e s bs p a := by
  obtain ⟨_,signed,auth,seq,fit,_,_,_,funds,dest,total,cap⟩ := run.checks
  have pos : 0 < p.amount := run.valid.amount.1
  have fee : 0 ≤ p.fee := run.valid.fee.1
  exact ⟨run.valid,run.wire,run.source,⟨signed,auth,seq,fit,by omega,Or.inr (by omega),
    by omega,cap,by rw [charge_min]; omega⟩⟩

/-- Compare the payment's hypothetical post-state to the replacement
    constructed from the original. Both deduct exactly the same single fee. -/
theorem replace_payment (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : Applied e s bs p t a b) :
    ∃ out, reset e ⟨s,t⟩ bs none = some out ∧
      out.packet = p ∧ out.fee = p.fee ∧ out.post.supply = t.supply ∧
      readAt e out.post (e.key p.src) =
        some {srcAfter a p with balance := (srcAfter a p).balance + p.amount} ∧
      readAt e out.post (e.key p.dst) = some b ∧
      readAt e t (e.key p.dst) = some (dstAfter b p) ∧
      out.post.tree ≠ t.tree := by
  obtain ⟨out,done,packet,h⟩ := can_reset codec ok (payment_ready run) t
  have amount : 0 < p.amount := run.valid.amount.1
  obtain ⟨_,_,_,_,_,_,_,_,funds,_⟩ := run.checks
  have fee : out.fee = p.fee := by rw [(limits h).1,packet]; omega
  obtain ⟨_,hs,other⟩ := source_only codec ok h
  rw [packet,fee] at hs
  rw [packet] at other
  have oldDest := ((other (e.key p.dst) (Ne.symm run.checks.1)).2).trans run.dest
  have newDest := (effects codec ok run).2.2.1
  refine ⟨out,done,packet,fee,by rw [h.burn,fee,run.burn],?_,oldDest,newDest,?_⟩
  · rw [hs]
    simp [debited,srcAfter]
  · intro eq
    unfold readAt at oldDest
    rw [eq] at oldDest
    have bad := congrArg Account.balance (Option.some.inj (oldDest.symm.trans newDest))
    simp only [dstAfter] at bad
    omega

/-- Once the first candidate is oversized, external protocol verdicts and
    the size check determine whether the replacement survives. A second
    failure produces no accounting candidate. -/
theorem oversize_resolution (h : Claim e s bs r a) (frame : List Accounting.Entry)
    (extra fits : Int → Bool) (first selected : Accounting.Candidate)
    (picked : Accounting.choose first ⟨.ordinary,a.balance,frame,extra,fits⟩ r.packet.fee =
      some selected)
    (large : selected.fit = false)
    (input : selected.fee = r.packet.fee ∨ selected.fee = r.fee) :
    let retry : Accounting.Retry := ⟨.ordinary,a.balance,frame,extra,fits⟩
    Accounting.resolve first retry r.packet.fee =
      if extra r.fee && fits r.fee then some (retry.claim r.packet.fee) else none := by
  let retry : Accounting.Retry := ⟨.ordinary,a.balance,frame,extra,fits⟩
  have same : retry.claim selected.fee = retry.claim r.packet.fee := by
    have cost : Accounting.resetFee .ordinary a.balance selected.fee =
        Accounting.resetFee .ordinary a.balance r.packet.fee :=
      capped_once a r.packet _ (input.imp_right (fun hf => hf.trans h.capped))
    simp only [retry,Accounting.Retry.claim,cost]
  obtain ⟨_,_,_,pass,fit⟩ := retry_candidate h frame extra fits
  dsimp only [Accounting.resolve]
  rw [picked]
  simp only [large,Bool.false_eq_true,if_false]
  rw [same,pass,fit]

theorem changed (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Claim e s bs r a) : r.post.tree ≠ s.tree := by
  intro same
  have post := (source_only codec ok h).2.1
  unfold readAt at post
  rw [same] at post
  have eq := congrArg Account.sequence (Option.some.inj (post.symm.trans h.ready.source))
  rw [(sequence h).1] at eq
  omega

end

#print axioms reset_iff
#print axioms can_reset
#print axioms no_double_charge
#print axioms source_only
#print axioms sequence
#print axioms limits
#print axioms shortfall
#print axioms accounting
#print axioms stale_after_claim
#print axioms retry_candidate
#print axioms replace_payment
#print axioms oversize_resolution
#print axioms changed

end XRPL.FeeOnly
