import MPTSecretPolicy
import MPTIssuePolicy

/-! Release slots 16 and 26 on the token rows already shared by slots
    15, 27 and 29. The visitor and the finalizer use the same rules. -/
namespace XRPL.JointMPT
open Activation (Rules)
open MPTFacts (newToken oldToken newIssue new prior post old held deleted modern privacy)
open MPTSecretScan (Recorded items Phase Metric Flag)
open MPTSecretPolicy (resolve Local)

abbrev Fields := MPTFacts.Fields
abbrev Env := MPTFacts.Env
abbrev Row := SHAMap.Key × InvariantCleanup.Event × (TokenProjection.Fields × Fields)

def issue (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Bool :=
  MPTIssuePolicy.check r tx rc env rs

def confidential (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Bool :=
  MPTSecretPolicy.check r tx rc env rs

abbrev IssueOK := MPTIssuePolicy.Good
abbrev ConfidentialOK := MPTSecretPolicy.Good

variable {r : Rules} {tx : Nat} {rc : Int} {env : Env} {rs : List Row} {v : Row}
  {k : MPTIndex.Issue} {a : MPTFacts.Issuance}

theorem issue_iff (size : rs.length < 2^32) :
    issue r tx rc env rs = true ↔ IssueOK r tx rc env rs := MPTIssuePolicy.check_iff size

theorem confidential_iff :
    confidential r tx rc env rs = true ↔ ConfidentialOK r tx rc env rs := MPTSecretPolicy.check_iff

theorem table {x : InvariantView.Context} {t : InvariantView.Attempt} {fee : Int}
    {token : SHAMap.Key → TokenProjection.Fields} {fields : SHAMap.Key → Fields}
    (ready : InvariantView.Ready x t rc fee) :
    let journal := MPTFacts.rows x t token fields
    (issue x.rules x.tx rc env journal = true ∧ confidential x.rules x.tx rc env journal = true) ↔
      IssueOK x.rules x.tx rc env journal ∧ ConfidentialOK x.rules x.tx rc env journal := by
  dsimp only
  rw [issue_iff (MPTFacts.size ready token fields),confidential_iff]

theorem resolved (ok : ConfidentialOK r tx 0 env rs)
    (found : resolve env k (items rs) = some a) :
    Local r tx k (items rs) a := ok rfl k a found

theorem previous_item (mem : v ∈ rs) (was : oldToken v = true) :
    (Phase.oldHolding,v) ∈ items rs := MPTSecretScan.membership.mpr ⟨mem,was⟩

theorem terminal_item (mem : v ∈ rs) (now : newToken v = true) :
    (Phase.newHolding,v) ∈ items rs := MPTSecretScan.membership.mpr ⟨mem,now⟩

theorem consistency (ok : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (now : newToken v = true)
    (found : resolve env (post v).side.issuanceID (items rs) = some a) :
    MPTCipher.Consistent (new v).cipher := by
  apply MPTCipher.consistency_iff.mp
  apply Bool.eq_false_iff.mpr
  intro bad
  exact (resolved ok found).consistent ⟨_,terminal_item mem now,rfl,bad⟩

theorem field_permission (ok : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (now : newToken v = true)
    (found : resolve env (post v).side.issuanceID (items rs) = some a)
    (off : privacy a = false) : MPTCipher.Preserved v := by
  apply MPTCipher.modified_iff.mp
  apply Bool.eq_false_iff.mpr
  intro bad
  have allowed := (resolved ok found).permission ⟨_,terminal_item mem now,rfl,bad⟩
  rw [off] at allowed
  contradiction

theorem version (ok : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (now : newToken v = true)
    (found : resolve env (post v).side.issuanceID (items rs) = some a) :
    MPTCipher.Current v := by
  apply MPTCipher.stale_iff.mp
  apply Bool.eq_false_iff.mpr
  intro bad
  exact (resolved ok found).version ⟨_,terminal_item mem now,rfl,bad⟩

theorem no_new_cipher (ok : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (missing : oldToken v = false) (now : newToken v = true)
    (found : resolve env (post v).side.issuanceID (items rs) = some a)
    (off : privacy a = false) : MPTCipher.encrypted (new v).cipher = false :=
  MPTCipher.no_creation (field_permission ok mem now found off) missing

theorem bounded (ok : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (now : newIssue v = true)
    (found : resolve env (InvariantMPTBalance.makeID (post v).side) (items rs) = some a) :
    held (new v).toIssuance ≤ (post v).side.outstanding := by
  have item : (Phase.newIssuance,v) ∈ items rs := MPTSecretScan.membership.mpr ⟨mem,now⟩
  rw [BitVec.le_def]
  apply Nat.le_of_not_gt
  intro bad
  apply (resolved ok found).bound
  refine ⟨_,item,rfl,?_⟩
  exact decide_eq_true ((BitVec.lt_def ..).mpr bad)

theorem deletion (ok : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (was : oldToken v = true) (gone : deleted v = true)
    (found : resolve env (prior v).side.issuanceID (items rs) = some a)
    (positive : held a ≠ 0) :
    MPTCipher.encrypted (old v).cipher = false ∧
      (modern r = false → (prior v).side.amount = 0) := by
  have guard := (resolved ok found).removed
  constructor
  · apply Bool.eq_false_iff.mpr
    intro bad
    exact positive (guard (Or.inl ⟨_,previous_item mem was,rfl,Bool.and_eq_true _ _ |>.mpr ⟨gone,bad⟩⟩))
  · intro legacy
    apply Classical.byContradiction
    intro bad
    apply positive
    apply guard
    refine Or.inr ⟨legacy,_,previous_item mem was,rfl,?_⟩
    change (deleted v && !modern r && (prior v).side.amount != 0) = true
    rw [gone,legacy]; exact bne_iff_ne.mpr bad

theorem terminal_zero (ok : IssueOK r tx rc env rs) (fix : modern r = true)
    (mem : v ∈ rs) (now : newToken v = true) (gone : deleted v = true) :
    (post v).side.amount = 0 :=
  (ok.2.1 fix).2 v mem ((Bool.and_eq_true _ _).mpr ⟨now,gone⟩)

theorem both (ok : IssueOK r tx 0 env rs) (encrypted : ConfidentialOK r tx 0 env rs)
    (mem : v ∈ rs) (was : oldToken v = true) (now : newToken v = true) (gone : deleted v = true)
    (found : resolve env (prior v).side.issuanceID (items rs) = some a)
    (positive : held a ≠ 0) :
    MPTCipher.encrypted (old v).cipher = false ∧
    (if modern r then (post v).side.amount = 0 else (prior v).side.amount = 0) := by
  obtain ⟨clear,previous⟩ := deletion encrypted mem was gone found positive
  refine ⟨clear,?_⟩
  cases fix : modern r
  · exact previous fix
  · exact terminal_zero ok fix mem now gone

/-- Discharge the public-balance part of the independent erased-row
    assumption for the live-state conservation theorem. -/
theorem clearance (ok : IssueOK r tx rc env rs) (fix : modern r = true)
    (issued : ∀ u ∈ rs, deleted u = true → newIssue u = true → (post u).side.outstanding = 0)
    (locked : ∀ u ∈ rs, deleted u = true → newToken u = true → (post u).side.locked.getD 0 = 0) :
    MPTConservation.Erased (rs.map MPTFacts.balance) := by
  intro y mem gone
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
  rw [MPTConservation.erased_iff]
  exact ⟨fun h => issued u m gone (beq_iff_eq.mpr h),
    fun h => ⟨terminal_zero ok fix m (beq_iff_eq.mpr h) gone,locked u m gone (beq_iff_eq.mpr h)⟩⟩

end XRPL.JointMPT
