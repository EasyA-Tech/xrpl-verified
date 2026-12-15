import ProposalBook

/-! Authorization, timing and reservation boundaries for one retained effect. -/
namespace XRPL.ProposalPolicy

open ProposalBook ProposalHelpers ProposalCreate

def At (k : Ticket) (r : Row) : Prop :=
  proxy r.tx = some k ∧ (∃ t, r.expiration = some t ∧ 0 < t) ∧
  isValidProposalTxnType r.tx = true ∧ hasSignatureField r.tx = false ∧
  hasEmptySigningPubKey r.tx = true

def Sound (s : State) : Prop :=
  ∀ k r, s.rows k = some r → s.tickets k = true ∧ At k r

variable {c : Config} {s : State} {e : Event} {u : Launch} {b : Cancel}
    {k : Ticket} {r : Effect} {why : Use} {f : DeleteFacts} {pass : Bool} {q : Row}

theorem authorized (g : attempt c s (.create u) = some r) :
    u.request.dry = false ∧ (reads s u).accounts u.tx.tx.account = some false ∧
    ProposalAuthority.Eligible u.tx (reads s u) ∧
    s.tickets (key u.tx) = true ∧ s.rows (key u.tx) = none ∧
    u.tx.ticket.map (fun n => (u.tx.account,n)) ≠ some (key u.tx) ∧
    ∃ fresh, r.row = some fresh ∧ At (key u.tx) fresh ∧
      isTerminal u.ledger.close (u.ledger.seq+1) fresh.expiration fresh.tx = false ∧
      fresh.owner = u.tx.account ∧ fresh.sponsor = u.facts.sponsor ∧
      fresh.tx = u.tx.tx ∧ r.consumed = false ∧ r.delta = proposalOwnerCount fresh.tx := by
  obtain ⟨dry,ok,_,_,page,_,rfl⟩ := created.mp g
  obtain ⟨_,_,pos,shape,_,_,_,account,perm,ticket,empty⟩ := ProposalAdmission.admission_iff.mp ok
  have fl : flight u.tx (some 0) true = 0 := by simp [flight, Nat.ne_of_gt pos,shape]
  have hc : claim u.tx (ProposalAuthority.view u.tx (reads s u)) = 0 := by
    unfold admitCode ProposalAdmission.admission at ok
    split at ok
    · contradiction
    · exact ok
  obtain ⟨kind,nosig,emptyKey,_⟩ := shape_iff.mp shape
  exact ⟨dry,account,perm,ticket,empty,ticket_distinct fl,_,rfl,
    ⟨(proxy_key fl).1,⟨_,rfl,pos⟩,kind,nosig,emptyKey⟩,live_next hc,
    rfl,rfl,rfl,rfl,rfl⟩

theorem cancellation (g : attempt c s (.cancel b) = some r) :
    c.id b.slot ≠ 0 ∧ ∃ q, s.rows b.slot = some q ∧
    ProposalCancel.Eligible b.who b.close b.seq q ∧
    r = ⟨none,false,-(proposalOwnerCount q.tx : Int)⟩ := by
  have a := selected.mp g
  obtain ⟨nz, ⟨q,eq,can⟩,_⟩ := ProposalCancel.execute_iff.mp a.1
  refine ⟨nz,q,eq,can,?_⟩
  unfold cancel at a
  rw [eq] at a
  exact a.2.trans (by rw [ProposalCancel.effect a.1])

theorem released (g : (cleanup s k f).code = 0) :
    (cleanup s k f).row = none ∧
    (cleanup s k f).delta = -(s.rows k |>.map (fun q => (proposalOwnerCount q.tx : Int)) |>.getD 0) := by
  cases eq : s.rows k with
  | none => simp [cleanup,eq]
  | some q =>
    simp only [cleanup,eq] at *
    rw [deleted g]
    exact ⟨rfl,rfl⟩

theorem consume (g : attempt c s (.consume why pass f) = some r) :
    s.tickets why.slot = true ∧ allowed s why = true ∧ pass = true ∧
    r.consumed = true ∧ r.row = none ∧
    r.delta = -(s.rows why.slot |>.map (fun q => (proposalOwnerCount q.tx : Int)) |>.getD 0) := by
  obtain ⟨t,ok,a,b,rfl⟩ := action_consume.mp g
  exact ⟨t,ok,a,rfl,released b⟩

theorem ordinary {tx : Tx} {n : Nat} (g : attempt c s (.consume (.ordinary tx n) pass f) = some r) :
    ∃ k, proxy tx = some k ∧ k.2 < n ∧ s.tickets k = true ∧
      ∀ q, s.rows k = some q → binding q.tx = binding tx := by
  obtain ⟨t,ok,_⟩ := consume g
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,consume_iff] at ok
  obtain ⟨lt,k,eq,same⟩ := ok
  have slotEq : (Use.ordinary tx n).slot = k := by
    obtain ⟨_,a,b⟩ := proxy_iff.mp eq
    simp [Use.slot,a,b]
  rw [slotEq] at t
  refine ⟨k,eq,?_,t,?_⟩
  · rw [(proxy_iff.mp eq).2.1] at lt
    exact lt
  · exact fun q h => of_decide_eq_true (same q h)

theorem allowed_iff {tx : Tx} {n : Nat} :
    allowed s (.ordinary tx n) = true ↔
    tx.ticket.getD 0 < n ∧ proxy tx = some (tx.account,tx.ticket.getD 0) ∧
    ∀ q, s.rows (tx.account,tx.ticket.getD 0) = some q → binding q.tx = binding tx := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,consume_iff,payloadMatches]
  constructor
  · rintro ⟨lt,k,h,ok⟩
    have eq : (tx.account,tx.ticket.getD 0) = k := by
      obtain ⟨_,a,b⟩ := proxy_iff.mp h
      simp [a,b]
    rw [eq]
    exact ⟨lt,h,ok⟩
  · rintro ⟨lt,h,ok⟩
    exact ⟨lt,_,h,ok⟩

theorem ticket_check {tx : Tx} {tb : TicketBook.State} {n : Nat}
    (paid : proxy tx = some (tx.account,n))
    (agree : s.tickets (tx.account,n) = (TicketBook.find tb n).isSome) :
    (s.tickets (tx.account,n) = true ∧ allowed s (.ordinary tx (TicketBook.project tb).next) = true)
      ↔ ProposalSpend.check tb s.rows tx true = .success := by
  rw [agree,allowed_iff,ProposalSpend.check_ticket paid]
  have h : tx.ticket.getD 0 = n := by rw [(proxy_iff.mp paid).2.1]; rfl
  simp [h,paid,and_comm,and_left_comm]

theorem uses_retained (ok : Sound s) (g : decision c s e = some r) : s.tickets (slot e) = true ∧
    (∀ q, r.row = some q → At (slot e) q ∧ r.consumed = false ∧ s.rows (slot e) = none) ∧
    (r.consumed = false → r.row = none → s.rows (slot e) ≠ none) := by
  obtain ⟨_,_,hit⟩ := decision_iff.mp g
  rcases e with ⟨act,keep⟩
  simp only [slot] at *
  cases act with
  | create u =>
    obtain ⟨_,_,_,tk,abs,_,new,eq,valid,_,_,_,_,no,_⟩ := authorized hit
    refine ⟨tk,?_,fun _ h => by rw [eq] at h; contradiction⟩
    intro q a
    rw [eq] at a
    cases a
    exact ⟨valid,no,abs⟩
  | cancel b =>
    obtain ⟨_,q,eq,_,rfl⟩ := cancellation hit
    simp [Action.slot,eq,(ok b.slot q eq).1]
  | consume why pass f =>
    obtain ⟨tk,_,_,yes,no,_⟩ := consume hit
    simp [Action.slot,tk,yes,no]

theorem preserved (ok : Sound s) (e : Event) : Sound (step c s e) := by
  intro k q installed
  by_cases atKey : k = slot e
  · subst k
    cases h : decision c s e with
    | none => simp only [step,h] at *; exact ok _ _ installed
    | some r =>
      simp only [step,h,put,if_true] at installed
      obtain ⟨tk,law,_⟩ := uses_retained ok h
      obtain ⟨valid,no,_⟩ := law q installed
      exact ⟨by simp [step,h,put,no,tk],valid⟩
  · rw [(frame (c := c) (s := s) atKey).2] at installed
    rw [(frame atKey).1]
    exact ok _ _ installed

theorem unavailable (ok : Sound s) (no : s.tickets (slot e) = false) : decision c s e = none := by
  cases h : decision c s e with
  | none => rfl
  | some r => have := (uses_retained ok h).1; simp_all

theorem live_action {account close seq id : Nat}
    (live : isTerminal close seq q.expiration q.tx = false)
    (ok : (ProposalCancel.execute id account close seq (some q) f).code = 0) :
    account = q.owner ∨ account = q.tx.account ∨ q.tx.delegate = some account := by
  obtain ⟨nz,hit,_⟩ := ProposalCancel.execute_iff.mp ok
  exact (ProposalCancel.live nz live).mp (ProposalCancel.claim_iff.mpr ⟨nz,hit⟩)

end XRPL.ProposalPolicy
