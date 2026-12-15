import InvariantRouting
import StateCell

/-! Explicit normal returns from reset, including ticket and proposal cleanup.
    All inputs reflect the original view after discard, or the observation at
    the stated point inside its subsequent cleanup. -/
namespace XRPL.ResetSafety
open InvariantDispatch InvariantFallback
open Authorization (Proxy)

/-- One proposal key, just after the ticket erase. The same type predicate
    is used for the immediate existence check on the peeked item's key. -/
structure Lookup where
  base : Option Accounting.Entry
  cell : StateCell.Cell
  token : Nat
  matchesType : Bool

def peek (q : Lookup) := StateCell.peek q.base q.cell q.token q.matchesType

def found (q : Lookup) := (peek q).2.isSome

def validProposal (q : Lookup) :=
  found q && q.matchesType && StateCell.existsAt q.base (peek q).1 q.matchesType

theorem typed_hit (q : Lookup) : validProposal q = found q := by
  rcases q with ⟨base,c,t,m⟩
  cases c <;> cases base <;> cases m <;>
    simp [validProposal,found,peek,StateCell.peek,StateCell.existsAt]

structure Cleanup where
  ticket : Bool
  ticketRemoved : Bool
  owner : Bool
  count : Bool
  cosign : Bool
  proposal : Lookup
  proposalRemoved : Bool
  proposalOwner : Bool

def deleteProposal (d : Cleanup) : Int :=
  if !validProposal d.proposal then 144
  else if !d.proposalRemoved then -195
  else if !d.proposalOwner then -195
  else 0

def consume (d : Cleanup) : Proxy → Int
  | .seq _ => 0
  | .ticket _ =>
    if !d.ticket then -195
    else if !d.ticketRemoved then -195
    else if !d.owner then -195
    else if !d.count then -195
    else if d.cosign && found d.proposal then deleteProposal d
    else 0

theorem guarded (d : Cleanup) (hit : found d.proposal = true) :
    deleteProposal d = if d.proposalRemoved && d.proposalOwner then 0 else -195 := by
  cases h : d.proposalRemoved <;> cases o : d.proposalOwner <;>
    simp [deleteProposal,typed_hit,hit,h,o]

theorem ticket_result (d : Cleanup) (k : Nat) :
    consume d (.ticket k) =
      if d.ticket && d.ticketRemoved && d.owner && d.count &&
         (!(d.cosign && found d.proposal) || (d.proposalRemoved && d.proposalOwner))
      then 0 else -195 := by
  by_cases yes : d.ticket && d.ticketRemoved && d.owner && d.count
  · simp only [Bool.and_eq_true] at yes
    obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := yes
    cases f : d.cosign <;> cases g : found d.proposal <;>
      simp [consume,a,b,c,e,f,g,deleteProposal,typed_hit]
    cases r : d.proposalRemoved <;> cases o : d.proposalOwner <;> simp [r,o]
  simp [consume,show (d.ticket && d.ticketRemoved && d.owner && d.count) = false
    from Bool.eq_false_iff.mpr yes]
  split <;> intro a b c e <;> simp [a,b,c,e] at yes

theorem consume_range (d : Cleanup) (p : Proxy) :
    consume d p = 0 ∨ consume d p = -195 := by
  cases p with
  | seq _ => exact Or.inl rfl
  | ticket k => rw [ticket_result]; split <;> simp

/-- A TicketBook view supplies known sender, counts and linked proposal.
    Page removal decisions retain the actual row and proposal arguments. -/
def observeBook (s : TicketBook.State) (c : Bool) (r : TicketBook.Removals)
    (k : Nat) (q : Lookup) : Cleanup :=
  let t := TicketBook.find s k
  let p := TicketBook.reserved s k
  ⟨t.isSome,t.all r.ticket,true,s.count.isSome,c,q,p.all (r.proposal k),
    p.all fun v => (TicketBook.rootAt s v.owner).isSome⟩

theorem book_agreement (s : TicketBook.State) (c : Bool) (r : TicketBook.Removals)
    (k : Nat) (q : Lookup) (joined : found q = (TicketBook.reserved s k).isSome) :
    consume (observeBook s c r k q) (.ticket k) =
      TicketBook.consumeCode s c r (.ticket k) := by
  simp only [consume,observeBook,joined,TicketBook.consumeCode,TicketBook.linked,
    deleteProposal,typed_hit]
  cases t : TicketBook.find s k with
  | none => simp
  | some v =>
    simp only [Option.isSome_some, Option.all]
    have splitP : TicketBook.reserved s k = none ∨ ∃ a, TicketBook.reserved s k = some a := by
      cases TicketBook.reserved s k <;> simp
    rcases splitP with p|⟨a,p⟩ <;> cases count : s.count <;> cases c <;>
      simp [p,TicketBook.delProposal,Option.all]
    cases owner : TicketBook.rootAt s a.owner <;> simp [p,owner]

structure Input where
  src : Nat
  delegate : Option Nat
  sponsor : Option CommonStages.Sponsor
  sourcePresent : Bool
  payerPresent : Bool
  amount : Option Int
  maxFee : Option Int
  reserve : Int
  proxy : Proxy
  cleanup : Cleanup

def payer (s : Input) := CommonStages.getFeePayer s.src s.delegate s.sponsor

def isPool (s : Input) : Bool :=
  match payer s with
  | .preFunded .. => true
  | _ => false

def policy (s : Input) : Accounting.Payer :=
  match payer s with
  | .preFunded .. => .prefunded s.maxFee
  | .coSigned .. => .cosigned s.reserve
  | _ => .ordinary

def balance (s : Input) := s.amount.getD 0

def charge (s : Input) (fee : Int) := Accounting.resetFee (policy s) (balance s) fee

def ready (s : Input) : Bool :=
  s.sourcePresent && s.payerPresent && (s.amount.isSome || isPool s)

def field (s : Input) (left : Int) : Option Int :=
  if left = 0 ∧ isPool s then none else some left

/-- No write, removal, and setting the field are distinct.
    The write is tentative until outer acceptance. -/
structure Returned where
  code : Int
  fee : Int
  write : Option (Option Int)

def reset (s : Input) (fee : Int) : Returned :=
  if !s.sourcePresent then ⟨-192,0,none⟩
  else if !s.payerPresent then ⟨-192,0,none⟩
  else if s.amount.isNone && !isPool s then ⟨-192,0,none⟩
  else
    let paid := charge s fee
    ⟨consume s.cleanup s.proxy,paid,some (field s (balance s - paid))⟩

theorem reset_eq (s : Input) (fee : Int) :
    reset s fee = if ready s then
      ⟨consume s.cleanup s.proxy,charge s fee,some (field s (balance s - charge s fee))⟩
    else ⟨-192,0,none⟩ := by
  cases a : s.sourcePresent <;> cases b : s.payerPresent <;> cases c : s.amount <;>
    cases d : isPool s <;> simp [reset,ready,a,b,c,d]

theorem result_cases (s : Input) (fee : Int) :
    (reset s fee).code = 0 ∨ (reset s fee).code = -195 ∨ (reset s fee).code = -192 := by
  rw [reset_eq]
  split
  · exact (consume_range s.cleanup s.proxy).imp_right Or.inl
  exact Or.inr (Or.inr rfl)

theorem success_iff (s : Input) (fee : Int) :
    (reset s fee).code = 0 ↔ ready s ∧ consume s.cleanup s.proxy = 0 := by
  cases h : ready s <;> simp [reset_eq,h]

theorem early_iff (s : Input) (fee : Int) :
    (reset s fee).code = -192 ↔ ready s = false := by
  have h := consume_range s.cleanup s.proxy
  cases a : ready s <;> simp [reset_eq,a] <;> omega

theorem repeat_reset (s : Input) (fee : Int) :
    reset s (reset s fee).fee = reset s fee := by
  cases a : ready s <;> simp [reset_eq,a,charge,Accounting.reset_idempotent]

theorem fee_bounds (s : Input) (fee : Int)
    (pol : Accounting.policyOK (policy s)) (bal : 0 ≤ balance s) (nz : 0 ≤ fee) :
    0 ≤ (reset s fee).fee ∧ (reset s fee).fee ≤ fee ∧ (reset s fee).fee ≤ balance s := by
  rw [reset_eq]
  split
  · exact Accounting.reset_limits pol bal nz
  exact ⟨Int.le_refl _,nz,bal⟩

theorem batch_fee (s : Input) (paid : Int) (minimum : Option Int)
    (row : Option CommonStages.PayerRow)
    (check : CommonStages.checkFee (some paid) true minimum (payer s) row = 0)
    (pol : Accounting.policyOK (policy s)) (bal : 0 ≤ balance s) :
    (reset s paid).fee = 0 := by
  have z := (CommonStages.batch_iff paid minimum (payer s) row).mp check
  subst paid
  obtain ⟨a,b,_⟩ := fee_bounds s 0 pol bal (Int.le_refl _)
  omega

theorem co_signed (s : Input) (fee : Int) (id : Nat) (co : payer s = .coSigned id) :
    min (balance s) s.reserve ≤ balance s - (reset s fee).fee := by
  rw [reset_eq]
  split
  · simp only [charge,policy,co]
    exact Accounting.reset_sponsor_reserve _ _ _
  simp; omega

theorem pre_funded (s : Input) (fee : Int) (id user : Nat)
    (pre : payer s = .preFunded id user) (ok : ready s = true)
    (m : Int) (limit : s.maxFee = some m) : (reset s fee).fee ≤ m := by
  simp only [reset_eq,ok,if_true,charge,policy,pre,limit]
  exact Accounting.reset_prefund_cap _ _ _

theorem absent_iff (s : Input) (fee : Int) :
    (reset s fee).write = some none ↔
      ready s ∧ isPool s ∧ balance s = (reset s fee).fee := by
  cases a : ready s <;> simp [reset_eq,a,field,Int.sub_eq_zero,and_comm]

theorem empty_pool (s : Input) (fee : Int) (ok : ready s = true)
    (empty : s.amount = none) (pol : Accounting.policyOK (policy s)) (nz : 0 ≤ fee) :
    (reset s fee).fee = 0 ∧ (reset s fee).write = some none := by
  have b : balance s = 0 := by simp [balance,empty]
  have pool : isPool s = true := by simp [ready,empty] at ok; exact ok.2
  obtain ⟨h,_,k⟩ := fee_bounds s fee pol (by omega) nz
  rw [absent_iff]
  exact ⟨by omega,ok,pool,by omega⟩

theorem field_value (s : Input) (fee : Int) (good : ready s = true) :
    ∃ value, (reset s fee).write = some value ∧
      balance s - value.getD 0 = (reset s fee).fee := by
  rw [reset_eq,if_pos good]
  refine ⟨_,rfl,?_⟩
  simp only [field]
  split <;> simp <;> omega

theorem fee_entry (s : Input) (fee : Int) (ok : ready s = true)
    (pol : Accounting.policyOK (policy s)) (lo : 0 ≤ balance s) (hi : balance s ≤ Accounting.cap)
    (nz : 0 ≤ fee) (limit : fee < Accounting.cap) :
    Accounting.accepts [Accounting.feeChange (policy s) (balance s) (reset s fee).fee]
      (reset s fee).fee fee = true := by
  rw [reset_eq,if_pos ok]
  exact Accounting.reset_accounting pol lo hi nz limit

def observed (s : Input) (fee : Int) (p : Pass) : Reset :=
  ⟨(reset s fee).code,(reset s fee).fee,p⟩

theorem below (s : Input) (fee : Int) (p : Pass) : (observed s fee p).result < 100 := by
  have h := result_cases s fee
  simp only [observed]
  omega

theorem ordinary_sequence (s : Input) (fee : Int) (p : Pass) (k : Nat)
    (seq : s.proxy = .seq k) (ok : ready s = true)
    (ordinary : policy s = .ordinary) :
    observed s fee p = InvariantRouting.reset false fee (balance s) p := by
  simp [observed,InvariantRouting.reset,reset_eq,ok,seq,consume,charge,ordinary,Accounting.resetFee]
  split <;> omega

theorem claim_iff (s : Input) (fee : Int) (p : Pass) (k : Int) (tec : 100 ≤ k) :
    (resetToFeeClaim k (observed s fee p)).code = k ↔
      (ready s ∧ consume s.cleanup s.proxy = 0) ∧ Correct .protocolOnly p := by
  rw [successful_reset_checked (Or.inr tec) _ (below s fee p) tec]
  exact and_congr (success_iff s fee) Iff.rfl

theorem persist_iff (s : Input) (fee : Int) (p : Pass) (k : Int) (tec : 100 ≤ k) :
    (persist k (observed s fee p)).canApply = true ↔
      ready s ∧ consume s.cleanup s.proxy = 0 := by
  rw [← success_iff s fee]
  have h := below s fee p
  simp only [persist,observed,decide_eq_true_eq] at h ⊢
  split <;> omega

/-- Reset pass oracles come from f. Reset results and returned fees are
    computed at each site, with the selected fee threading into metadata. -/
def attach (e : Entry) (f : Config) (one two : Input) : Config :=
  let soft := observed one e.fee f.invariantReset.tests
  let prior := firstPass e f.tests soft
  {f with invariantReset := soft, metadataReset := observed two prior.fee f.metadataReset.tests}

theorem safe (e : Entry) (f : Config) (one two : Input) :
    ResetSafe (attach e f one two) :=
  ⟨below one _ _,below two _ _⟩

theorem matched (f : Config) (one two : Input) (fee₁ fee₂ : Int)
    (first : f.invariantReset.result = (reset one fee₁).code)
    (second : f.metadataReset.result = (reset two fee₂).code) : ResetSafe f := by
  unfold ResetSafe
  rw [first,second]
  exact ⟨below one fee₁ f.tests,below two fee₂ f.tests⟩

/-- Per-attempt observations are independent here. -/
def route (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s one two : Input) (f : Config) : Outcome :=
  let e := enter result fee changes failHard retry (observed s fee f.tests)
  run e (attach e f one two)

theorem route_certified (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s one two : Input) (f : Config) (b : Candidate)
    (posted : route result fee changes failHard retry s one two f = .applied b) :
    Certified b := by
  let e := enter result fee changes failHard retry (observed s fee f.tests)
  exact applied_checks result fee changes failHard retry (observed s fee f.tests) _
    b (safe e f one two) posted

/-- Ordinary success keeps the requested fee. Every claim uses one
    successful reset of that fee on the discarded view. -/
def Priced (s : Input) (requested code paid : Int) : Prop :=
  (code = 0 ∧ paid = requested) ∨
  (100 ≤ code ∧ (reset s requested).code = 0 ∧ paid = (reset s requested).fee)

theorem entry_price (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s : Input) (p : Pass) :
    let e := enter result fee changes failHard retry (observed s fee p)
    e.canApply = true → Priced s fee e.code e.fee := by
  have h := result_cases s fee
  simp only [enter]
  split
  · cases failHard <;> simp [Priced,persist,special,observed] <;> omega
  split
  · simp
  split
  · simp [Priced,persist,observed]
    split <;> omega
  simp [Priced]; omega

theorem price_repeat {s : Input} {fee code paid : Int} (h : Priced s fee code paid) :
    reset s paid = reset s fee := by
  rcases h with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · rfl
  exact repeat_reset s fee

theorem claim_price (s : Input) (fee paid k : Int) (p : Pass) (tec : 100 ≤ k)
    (same : reset s paid = reset s fee)
    (ok : Allowed (resetToFeeClaim k (observed s paid p)).code) :
    Priced s fee (resetToFeeClaim k (observed s paid p)).code
      (resetToFeeClaim k (observed s paid p)).fee := by
  have h := result_cases s fee
  simp only [Priced,resetToFeeClaim,observed,same,Allowed] at ok ⊢
  by_cases z : (reset s fee).code = 0
  · by_cases good : check .protocolOnly k p = k <;> simp [z,good] at ok ⊢ <;> omega
  simp [z] at ok
  omega

theorem primary_price {s : Input} {fee : Int} {e : Entry}
    (h : Priced s fee e.code e.fee) (p a : Pass)
    (ok : Allowed (firstPass e p (observed s e.fee a)).code) :
    Priced s fee (firstPass e p (observed s e.fee a)).code
      (firstPass e p (observed s e.fee a)).fee := by
  unfold firstPass at ok ⊢
  simp only at ok ⊢
  split
  · rename_i soft
    rw [if_pos soft] at ok
    exact claim_price s fee e.fee 147 a (by decide) (price_repeat h) ok
  rename_i ordinary
  rw [if_neg ordinary] at ok
  have allowed : Allowed e.code := by unfold Allowed; unfold Priced at h; omega
  rcases first_certified (soft := observed s e.fee a) (p := p) allowed
    (by simpa [firstPass,ordinary] using ok) with ⟨sc,scope,_,pass⟩|⟨_,bad⟩
  · simp [firstPass,ordinary] at scope pass
    subst sc
    rw [(legal_iff allowed).mpr pass]
    exact h
  exact False.elim ((Int.not_le_of_gt (below _ _ _)) bad)

theorem applied_price {s : Input} {fee : Int} {e : Entry} {f : Config} {b : Candidate}
    (h : Priced s fee e.code e.fee)
    (posted : run e (attach e f s s) = .applied b) :
    Priced s fee b.code b.fee := by
  obtain ⟨_,ok,_,_,alternatives⟩ := applied_iff.mp posted
  have price := primary_price h f.tests f.invariantReset.tests ok
  rcases alternatives with ⟨_,eq⟩|⟨_,code,_,eq⟩
  · rw [eq]
    exact price
  rw [eq]
  have good : Allowed (resetToFeeClaim 145 (attach e f s s).metadataReset).code := by
    rw [code]
    exact Or.inr (by decide)
  exact claim_price s fee _ 145 f.metadataReset.tests (by decide) (price_repeat price) good

theorem route_price (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s : Input) (f : Config) (b : Candidate)
    (posted : route result fee changes failHard retry s s s f = .applied b) :
    Priced s fee b.code b.fee := by
  let e := enter result fee changes failHard retry (observed s fee f.tests)
  change run e (attach e f s s) = .applied b at posted
  exact applied_price (entry_price result fee changes failHard retry s f.tests
    (applied_iff.mp posted).1) posted

theorem route_batch (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s : Input) (f : Config) (minimum : Option Int) (row : Option CommonStages.PayerRow)
    (passed : CommonStages.checkFee (some fee) true minimum (payer s) row = 0)
    (pol : Accounting.policyOK (policy s)) (bal : 0 ≤ balance s) :
    (route result fee changes failHard retry s s s f).burn f.openView = 0 := by
  cases h : route result fee changes failHard retry s s s f with
  | applied b =>
    have z := (CommonStages.batch_iff fee minimum (payer s) row).mp passed
    have rz := batch_fee s fee minimum row passed pol bal
    have p := route_price result fee changes failHard retry s f b h
    have eq : b.fee = 0 := by unfold Priced at p; omega
    simp [Outcome.burn,eq]
  | _ => rfl

theorem route_claim (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s : Input) (f : Config) (b : Candidate)
    (posted : route result fee changes failHard retry s s s f = .applied b)
    (claim : 100 ≤ b.code) :
    ready s ∧ consume s.cleanup s.proxy = 0 ∧ b.fee = charge s fee ∧
    (reset s fee).write = some (field s (balance s - b.fee)) := by
  rcases route_price result fee changes failHard retry s f b posted with ⟨_,_⟩|⟨_,ok,eq⟩
  · omega
  obtain ⟨funds,consumed⟩ := (success_iff s fee).mp ok
  exact ⟨funds,consumed,by simpa [reset_eq,funds] using eq,
    by rw [eq]; simp [reset_eq,funds]⟩

/-- Preserve the distinction between an absent and an explicit zero fee
    amount on the old sponsorship record. -/
def record (s : Input) (value : Option Int) : Accounting.Entry :=
  if isPool s then .sponsorship value else .account (value.getD 0)

theorem actual_entry (s : Input) (fee : Int) (v : Option Int)
    (write : (reset s fee).write = some v)
    (pol : Accounting.policyOK (policy s)) (lo : 0 ≤ balance s) (hi : balance s ≤ Accounting.cap)
    (nz : 0 ≤ fee) (limit : fee < Accounting.cap) :
    Accounting.accepts [Accounting.change (record s s.amount) (record s v)]
      (reset s fee).fee fee = true := by
  have ok : ready s = true := by
    cases h : ready s <;> simp [reset_eq,h] at write ⊢
  obtain ⟨value,w,loss⟩ := field_value s fee ok
  rw [write] at w
  cases Option.some.inj w
  obtain ⟨low,auth,high⟩ := fee_bounds s fee pol lo nz
  unfold balance at lo hi loss high
  cases pool : isPool s <;>
    simp [record,pool,Accounting.accepts,Accounting.change,Accounting.debit,Accounting.credit,
      Accounting.visit,Accounting.balancesOK,Accounting.clean,Accounting.accountOK,Accounting.held] <;>
    omega

theorem claim_accounted (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (s : Input) (f : Config) (b : Candidate)
    (posted : route result fee changes failHard retry s s s f = .applied b)
    (claim : 100 ≤ b.code)
    (pol : Accounting.policyOK (policy s)) (lo : 0 ≤ balance s) (hi : balance s ≤ Accounting.cap)
    (nz : 0 ≤ fee) (limit : fee < Accounting.cap) :
    ∃ v, (reset s fee).write = some v ∧ balance s - v.getD 0 = b.fee ∧
      Accounting.accepts [Accounting.change (record s s.amount) (record s v)] b.fee fee = true := by
  obtain ⟨ok,_,_,_⟩ := route_claim result fee changes failHard retry s f b posted claim
  rcases route_price result fee changes failHard retry s f b posted with ⟨_,_⟩|⟨_,_,eq⟩
  · omega
  rw [eq]
  obtain ⟨v,w,loss⟩ := field_value s fee ok
  exact ⟨v,w,loss,actual_entry s fee v w pol lo hi nz limit⟩

end XRPL.ResetSafety
