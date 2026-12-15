import ProposalHelpers

/-! TransactionProposalCancel with independent preclaim read and application
    peek. The execution proof specializes to a stable proposal row. -/
namespace XRPL.ProposalCancel

open ProposalHelpers

def flight (id : Nat) : Int := if id = 0 then -299 else 0

def participant (account : Nat) (r : Row) :=
  account == r.owner || account == r.tx.account || r.tx.delegate == some account

def claim (id account close seq : Nat) (row : Option Row) : Int :=
  if id = 0 then -192
  else match row with
    | none => 140
    | some r =>
      if !isTerminal close seq r.expiration r.tx && !participant account r then 139 else 0

def apply (id : Nat) (row : Option Row) (f : DeleteFacts) : DeleteResult :=
  if id = 0 || row.isNone then ⟨-192,row,0⟩
  else deleteProposal row f

def execute (id account close seq : Nat) (row : Option Row) (f : DeleteFacts) : DeleteResult :=
  if flight id ≠ 0 then ⟨flight id,row,0⟩
  else if claim id account close seq row ≠ 0 then ⟨claim id account close seq row,row,0⟩
  else apply id row f

def Eligible (account close seq : Nat) (r : Row) :=
  (∃ t, r.expiration = some t ∧ t ≤ close) ∨
  (∃ n, r.tx.lastLedger = some n ∧ n < seq) ∨
  account = r.owner ∨ account = r.tx.account ∨ r.tx.delegate = some account

variable {id account close seq : Nat} {r : Row} {row : Option Row} {f : DeleteFacts}

theorem flight_iff : flight id = 0 ↔ id ≠ 0 := by simp [flight]

theorem participant_iff : participant account r = true ↔
    account = r.owner ∨ account = r.tx.account ∨ r.tx.delegate = some account := by
  simp [participant,or_assoc]

theorem claim_some : claim id account close seq (some r) = 0 ↔
    id ≠ 0 ∧ Eligible account close seq r := by
  have he : Eligible account close seq r ↔
      isTerminal close seq r.expiration r.tx = true ∨ participant account r = true := by
    simp [participant_iff,terminal_iff,Eligible,or_assoc]
  rw [he]
  by_cases h : id = 0 <;> cases t : isTerminal close seq r.expiration r.tx <;>
    cases a : participant account r <;> simp [claim,h,t,a]

theorem claim_iff : claim id account close seq row = 0 ↔
    id ≠ 0 ∧ ∃ r, row = some r ∧ Eligible account close seq r := by
  cases row
  · by_cases h : id = 0 <;> simp [claim,h]
  simp [claim_some]

theorem zero_internal : claim 0 account close seq row = -192 ∧
    apply 0 row f = ⟨-192,row,0⟩ := by simp [claim,apply]

theorem absent (h : id ≠ 0) : claim id account close seq none = 140 ∧
    apply id none f = ⟨-192,none,0⟩ := by simp [claim,apply,h]

theorem live (h : id ≠ 0) (active : isTerminal close seq r.expiration r.tx = false) :
    claim id account close seq (some r) = 0 ↔
      account = r.owner ∨ account = r.tx.account ∨ r.tx.delegate = some account := by
  simp [claim,h,active,participant_iff]

theorem ended (h : id ≠ 0) (terminal : isTerminal close seq r.expiration r.tx = true)
    (account : Nat) : claim id account close seq (some r) = 0 := by
  simp [claim,h,terminal]

theorem deny_iff : claim id account close seq row = 139 ↔ id ≠ 0 ∧
    ∃ r, row = some r ∧ isTerminal close seq r.expiration r.tx = false ∧
      participant account r = false := by
  cases row <;> by_cases h : id = 0 <;> simp [claim,h]

theorem apply_present (h : id ≠ 0) (r : Row) (f : DeleteFacts) :
    apply id (some r) f = deleteProposal (some r) f := by simp [apply,h]

theorem execute_iff : (execute id account close seq row f).code = 0 ↔
    id ≠ 0 ∧ (∃ r, row = some r ∧ Eligible account close seq r) ∧
      f.rightType = true ∧ f.existsRow = true ∧ f.removed = true ∧ f.ownerPresent = true := by
  by_cases h : flight id = 0
  · have nz := flight_iff.mp h
    by_cases hc : claim id account close seq row = 0
    · obtain ⟨_,r,rfl,ok⟩ := claim_iff.mp hc
      simp [execute,h,hc,apply_present nz,delete_iff,nz,ok]
    have bad := mt claim_iff.mpr hc
    simp [nz] at bad
    simp [execute,h,hc,nz]
    intro r hr e; exact (bad r hr e).elim
  simp [execute,h,←flight_iff]

theorem effect (h : (execute id account close seq (some r) f).code = 0) :
    execute id account close seq (some r) f = ⟨0,none,-(proposalOwnerCount r.tx : Int)⟩ := by
  obtain ⟨nz,ok,_⟩ := execute_iff.mp h
  have hf := flight_iff.mpr nz
  have hc := claim_iff.mpr ⟨nz,ok⟩
  simp only [execute,hf,hc,ne_eq,not_true_eq_false,if_false,apply_present nz] at h ⊢
  exact deleted h

theorem rollback (h : (execute id account close seq row f).code ≠ 0) :
    (execute id account close seq row f).row = row ∧
    (execute id account close seq row f).delta = 0 := by
  unfold execute at *
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  simp_all only [apply]
  split
  · exact ⟨rfl,rfl⟩
  apply delete_rollback
  simp_all

theorem exact_release (h : (execute id account close seq (some r) f).code = 0) :
    (execute id account close seq (some r) f).delta = if r.tx.kind = some 71 then -10 else -5 := by
  rw [effect h]; simp [proposalOwnerCount]; split <;> rfl

end XRPL.ProposalCancel
