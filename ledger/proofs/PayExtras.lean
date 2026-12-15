import PayRows

/-! Ordinary Payment journals for the five finalizers in ProtocolView.
    The list lemmas do not require a length bound or key uniqueness. -/
namespace XRPL.PayExtras
open SHAMap (Key)
open InvariantCleanup (Event source target)
open Activation (Rules)
open InvariantView (Context Attempt)

def Root (e : Event) := source e = some 97 ∧ target e = 97
def Accounts {α : Type} (rs : List (Key × Event × α)) := ∀ u ∈ rs, Root u.2.1

variable {r : Rules} {rc : Int} {tx : Nat} {rs : List JointMPT.Row}

theorem issue_skips (r : Rules) (u : JointMPT.Row) (h : Root u.2.1) (s : MPTIssueScan.Scan) :
    MPTIssueScan.visit r s u = s := by
  have marks (k : MPTIssueScan.Kind) : MPTIssueScan.mark k u = false := by
    cases k <;> simp [MPTIssueScan.mark,MPTFacts.newIssue,MPTFacts.newToken,h.2]
  simp [MPTIssueScan.visit,marks,MPTIssueScan.dropped,MPTIssueScan.capture,
    MPTIssueScan.changed,MPTIssueScan.assigned,MPTIssueScan.revised,MPTIssueScan.self,
    MPTFacts.newIssue,MPTFacts.newLine,h.2]

theorem issue_unchanged (r : Rules) (h : Accounts rs) (s : MPTIssueScan.Scan) :
    MPTIssueScan.fold r rs s = s := by
  induction rs with
  | nil => rfl
  | cons u us ih =>
    change MPTIssueScan.fold r us (MPTIssueScan.visit r s u) = _
    rw [issue_skips r u (h u (by simp))]
    exact ih (fun a m => h a (List.mem_cons_of_mem _ m))

theorem auto_privilege :
    PrivilegeMasks.has 0 PrivilegeMasks.create = false ∧
    PrivilegeMasks.has 0 PrivilegeMasks.destroy = false ∧
    PrivilegeMasks.has 0 (PrivilegeMasks.must ||| PrivilegeMasks.may) = false ∧
    PrivilegeMasks.has 0 PrivilegeMasks.autoCreate = true := by
  simp only [← Bool.not_eq_true,PrivilegeMasks.has_iff,PrivilegeMasks.issuance.1,
    PrivilegeMasks.issuance.2,PrivilegeMasks.authorization.2.2,PrivilegeMasks.others.2]
  decide

theorem payment_effects (r : Rules) (holder : Bool) :
    MPTIssuePolicy.effects r 0 holder (MPTIssuePolicy.snapshot {}) = !holder := by
  obtain ⟨a,b,c,d⟩ := auto_privilege
  simp only [MPTIssuePolicy.effects,MPTIssuePolicy.auth,a,b,c,d]
  cases holder <;> rfl

theorem issuance_iff (h : Accounts rs) (env : JointMPT.Env) :
    JointMPT.issue r 0 rc env rs = true ↔
      ((rc = 0 ∨ Activation.Active r AmendmentTable.featureMPTokensV2.id ∧ rc = 169) →
        env.holder = false) := by
  rw [JointMPT.issue,MPTIssuePolicy.check,issue_unchanged r h,← MPTIssuePolicy.eligible_iff]
  cases m : MPTIssuePolicy.eligible r rc <;>
    simp [MPTIssuePolicy.finalize,MPTIssueScan.protectsReference,
      MPTIssueScan.protectsBalance,m]
  · rfl
  exact payment_effects r env.holder

theorem no_confidential_items (h : Accounts rs) : MPTSecretScan.items rs = [] := by
  induction rs with
  | nil => rfl
  | cons u us ih =>
    have root := h u (by simp)
    have skip : MPTSecretScan.expand u = [] := by
      simp [MPTSecretScan.expand,MPTSecretScan.active,MPTSecretScan.phases,
        MPTFacts.oldIssue,MPTFacts.newIssue,MPTFacts.oldToken,MPTFacts.newToken,root.1,root.2]
    change MPTSecretScan.expand u ++ MPTSecretScan.items us = []
    rw [skip,ih (fun a m => h a (List.mem_cons_of_mem _ m))]
    rfl

theorem confidential (h : Accounts rs) (env : JointMPT.Env) :
    JointMPT.confidential r tx rc env rs = true := by
  rw [JointMPT.confidential,MPTSecretPolicy.check,no_confidential_items h]
  simp [MPTSecretPolicy.finish,MPTSecretScan.scan]

theorem amm_rows {xs : List InvariantAMM.Row} (h : Accounts xs) :
    (AMMTrace.summary xs).live = none ∧ (AMMTrace.summary xs).old = none ∧
    (AMMTrace.summary xs).deleted = none := by
  simp only [AMMTrace.summary,AMMTrace.last_none]
  refine ⟨?_,?_,?_⟩ <;> intro u m <;>
    simp [AMMTrace.live,AMMTrace.old,AMMTrace.deleted,AMMTrace.amm,(h u m).1,(h u m).2]

theorem amm {xs : List InvariantAMM.Row} (h : Accounts xs) (env : InvariantAMM.Env) :
    InvariantAMM.check r 0 rc env xs = true := by
  obtain ⟨none,_,gone⟩ := amm_rows h
  simp [InvariantAMM.check_iff,InvariantAMM.Accepts,InvariantAMM.Criteria,
    InvariantAMM.classify,none,gone]

theorem vault_rows {xs : List VaultData.Row} (h : Accounts xs) (env : VaultData.Env) :
    (VaultJournal.scan env xs).oldV = [] ∧ (VaultJournal.scan env xs).newV = [] ∧
    (VaultJournal.scan env xs).oldS = [] ∧ (VaultJournal.scan env xs).newS = [] := by
  obtain ⟨a,b,c,d,rest⟩ := VaultJournal.scanned env xs
  rw [a,b,c,d]
  clear a b c d rest
  induction xs with
  | nil => simp
  | cons u us ih =>
    have root := h u (by simp)
    obtain ⟨p,q,m,n⟩ := ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
    cases g : u.2.1.edit.deleted <;> simp [List.filterMap_cons,p,q,m,n,
      VaultData.oldVault,VaultData.newVault,VaultData.oldShares,VaultData.newShares,
      VaultData.prior,VaultData.post,g,root.1,root.2]

theorem vault {xs : List VaultData.Row} (h : Accounts xs) (c : VaultData.Context)
    (pay : c.tx = 0) : InvariantVault.check c rc xs = true := by
  obtain ⟨a,b,_⟩ := vault_rows h c.env
  simp [InvariantVault.check,InvariantVault.finalize,a,b,pay,InvariantVault.must]

variable {xs : List InvariantBroker.Row} {i : LoanSchedule.Index}

theorem no_direct (h : Accounts xs) :
    ∀ x ∈ xs, ¬ BrokerVisit.Direct i x := by
  intro x m direct
  have bad := (h x m).2.symm.trans direct.1
  contradiction

theorem no_removed (h : Accounts xs) : xs.filter BrokerVisit.removed = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x m
  simp [BrokerVisit.removed,(h x m).1]

theorem named (h : Accounts xs) (env : InvariantBroker.Env) :
    BrokerVisit.Discovered env xs i ↔
      ∃ x ∈ xs, BrokerAssets.brokerRef (BrokerVisit.final x) = some i := by
  constructor
  · rintro (⟨x,m,d|⟨_,a⟩⟩|⟨x,m,t,_⟩|⟨x,m,t,_⟩)
    · exact (no_direct h x m d).elim
    · exact ⟨x,m,a⟩
    · have bad := (h x m).2.symm.trans t; contradiction
    have bad := (h x m).2.symm.trans t; contradiction
  rintro ⟨x,m,a⟩
  exact .inl ⟨x,m,.inr ⟨(h x m).2,a⟩⟩

theorem broker_iff (h : Accounts xs) (env : InvariantBroker.Env) :
    InvariantBroker.check r tx rc env xs = true ↔
      ∀ x ∈ xs, ∀ j, BrokerAssets.brokerRef (BrokerVisit.final x) = some j →
        InvariantBroker.Fetched r tx env j := by
  rw [InvariantBroker.check_iff]
  constructor
  · exact fun ok x m j link => ok.fetched j ((named h env).mpr ⟨x,m,link⟩) (no_direct h)
  intro fetch
  refine ⟨?_,?_,?_⟩
  · intro _
    rw [no_removed h]
    refine ⟨by decide,?_⟩
    intro x m gone
    have bad := (h x m).1.symm.trans gone.2
    contradiction
  · intro j x latest
    obtain ⟨p,q,eq,_⟩ := latest.2
    exact (no_direct h x (by simp [eq]) latest.1).elim
  intro j seen _
  obtain ⟨x,m,link⟩ := (named h env).mp seen
  exact fetch x m j link

theorem broker (h : Accounts xs) (env : InvariantBroker.Env)
    (absent : ∀ x ∈ xs, BrokerAssets.brokerRef (BrokerVisit.final x) = none) :
    InvariantBroker.check r tx rc env xs = true := by
  rw [broker_iff h]
  intro x m j hit
  simp [absent x m] at hit

open PayRows (Ordinary Roots)
open ProtocolInputs (Extra)

variable {x : Context} {t : Attempt} {z : Roots}

theorem root_rows (h : Ordinary x t z) {α : Type} (f : Key → α) :
    Accounts (JournalChecks.rows x t f) := by
  intro u mem
  obtain ⟨kc,m,rfl⟩ := List.mem_map.mp mem
  change Root ⟨kc.2,t.lookups kc.1⟩
  rw [h.edits kc m]
  exact ⟨rfl,rfl⟩

/-- The only constraints on extra observations, before using payment fields.
    Only keys in the current journal contribute broker references. -/
theorem checks_iff (h : Ordinary x t z) (o : Extra) :
    ProtocolView.Checks x o t rc ↔
      ((rc = 0 ∨ Activation.Active x.rules AmendmentTable.featureMPTokensV2.id ∧ rc = 169) →
        o.raw.tokens.holder = false) ∧
      (∀ kc ∈ PayRows.events x t, ∀ j, BrokerAssets.brokerRef (o.prev.fields kc.1).new = some j →
        InvariantBroker.Fetched x.rules x.tx o.raw.brokers j) := by
  have a : Accounts (ProtocolInputs.tokens x t o) := root_rows h _
  have b : Accounts (ProtocolInputs.pools x t o) := root_rows h _
  have c : Accounts (ProtocolInputs.brokers x t o) := root_rows h _
  have d : Accounts (ProtocolInputs.vaults x t o) := root_rows h _
  constructor
  · intro ok
    have issue := ok.issue
    rw [h.tx] at issue
    refine ⟨(issuance_iff a o.raw.tokens).mp issue,?_⟩
    intro kc m j hit
    have need := (broker_iff c o.raw.brokers).mp ok.broker
    exact need _ (List.mem_map_of_mem m) j hit
  rintro ⟨holder,brokerOK⟩
  refine ⟨?_,?_,?_,vault d _ h.tx, confidential a _⟩
  · rw [h.tx]
    exact (issuance_iff a _).mpr holder
  · rw [h.tx]
    exact amm b _
  apply (broker_iff c _).mpr
  intro u m j hit
  obtain ⟨kc,mem,rfl⟩ := List.mem_map.mp m
  exact brokerOK kc mem j hit

theorem checks (h : Ordinary x t z) (height : Nat) (p : ResetSafety.Input)
    (s : GuardRoute.Stage) (rc : Int) :
    ProtocolView.Checks x (ProtocolInputs.data (PayRows.data z height) p s) t rc := by
  apply (checks_iff h _).mpr
  refine ⟨fun _ => rfl,?_⟩
  intro kc _ j hit
  change BrokerAssets.brokerRef (PayRows.tree (z.new kc.1)) = some j at hit
  rw [PayRows.no_broker] at hit
  contradiction

def holderField : Nat := 8*65536 + 11

theorem payment_no_holder {fs : List Template.Field} {out : List Template.Slot}
    (passed : FormatCheck.check true 0 fs = some (.ok out)) :
    fs.any (fun f => f.code == holderField) = false := by
  have absent : (FormatCheck.select true 0).any
      (fun f => (f.fields.map Template.Spec.code).contains holderField) = false := by decide
  obtain ⟨f,member,tag,_⟩ := FormatCheck.accepts_iff.mp passed
  have sel := FormatCheck.select_iff.mpr (show f ∈ FormatCheck.table true ∧ f.kind = 0 from
    ⟨member,tag⟩)
  rw [sel,Option.any_some] at absent
  rw [List.any_eq_false]
  intro x mem yes
  have eq := beq_iff_eq.mp yes
  have bin : Template.discardable x.code = false := by rw [eq]; decide
  have coverage := ((FormatCheck.exact_rules member).mp
    (show ∃ slots, FormatCheck.check true f.kind fs = some (.ok slots) from
      ⟨out,by rw [tag]; exact passed⟩)).2 x mem bin
  rw [eq] at coverage
  simp [coverage] at absent

/-- A typed Payment with a format-checked transaction and the ordinary
    terminal trees can use arbitrary unrelated extra observations. -/
theorem with_fields (h : Ordinary x t z) (o : Extra) {fs : List Template.Field}
    {out : List Template.Slot} (passed : FormatCheck.check true 0 fs = some (.ok out))
    (holder : o.raw.tokens.holder = fs.any (fun f => f.code == holderField))
    (account : ∀ kc ∈ PayRows.events x t, (o.prev.fields kc.1).new = PayRows.tree (z.new kc.1))
    (rc : Int) : ProtocolView.Checks x o t rc := by
  apply (checks_iff h _).mpr
  refine ⟨fun _ => holder.trans (payment_no_holder passed),?_⟩
  intro kc mem j ref
  rw [account kc mem,PayRows.no_broker] at ref
  contradiction

theorem retry (h : Ordinary x t z) (o : Extra) (failed : rc ≠ 0) (complete : rc ≠ 169)
    (account : ∀ kc ∈ PayRows.events x t, (o.prev.fields kc.1).new = PayRows.tree (z.new kc.1)) :
    ProtocolView.Checks x o t rc := by
  apply (checks_iff h _).mpr
  refine ⟨by simp [failed,complete],?_⟩
  intro kc mem j ref
  rw [account kc mem,PayRows.no_broker] at ref
  contradiction

theorem fee_irrelevant (h : Ordinary x t z) (o : Extra) (fee : Int) (rc : Int) :
    InvariantVault.check {ProtocolInputs.vault x o with fee} rc
      (ProtocolInputs.vaults x t o) = true :=
  vault (root_rows h _) _ h.tx

theorem root_delta (a b : RootCodec.Row) (k : Key) (f : InvariantCleanup.Facts)
    (p : FieldPolicy.Fields) (u : TokenProjection.Fields) (m : VaultMath.Math) :
    VaultJournal.effect m (k,⟨PayRows.change a b,f⟩,p,u) =
      some ⟨-m.sub a.balance b.balance,some 0⟩ := rfl

theorem delta_drops (a b : RootCodec.Row) (k : Key) (f : InvariantCleanup.Facts)
    (p : FieldPolicy.Fields) (u : TokenProjection.Fields) (m : VaultMath.Math)
    (sub : m.sub a.balance b.balance = a.balance - b.balance) :
    VaultJournal.effect m (k,⟨PayRows.change a b,f⟩,p,u) =
      some ⟨b.balance - a.balance,some 0⟩ := by
  rw [root_delta,sub,Int.neg_sub]

end XRPL.PayExtras
