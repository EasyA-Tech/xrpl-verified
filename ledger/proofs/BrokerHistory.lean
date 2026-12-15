import InvariantBroker

/-! Cross-check consequences on the same edited key and on aligned loan rows. -/
namespace XRPL.BrokerHistory
open InvariantBroker
open BrokerVisit (tag key prior final before Removed)
open BrokerAssets (sequenceNo accountID vaultRef domain)
open BrokerPolicy (Sound)
open Activation (Rules)
open FieldPolicy (active v11 v12 Stable)
open AmountWalk (Tree)
open SHAMap (Key)

/-- One projection of the ordered state journal. -/
def rows (c : InvariantView.Context) (t : InvariantView.Attempt)
    (data : Key → FieldPolicy.Fields × Fields) : List Row :=
  (StateTable.events c.base t.table (StateTable.domain t.ops [])).map fun kc =>
    (kc.1,⟨kc.2,t.lookups kc.1⟩,data kc.1)

theorem aligned (c : InvariantView.Context) (t : InvariantView.Attempt)
    (data : Key → FieldPolicy.Fields × Fields) :
    (rows c t data).map (fun x => x.2.1) = InvariantView.records c t := by
  rw [rows,List.map_map]
  rfl

theorem unique (c : InvariantView.Context) (t : InvariantView.Attempt)
    (data : Key → FieldPolicy.Fields × Fields) :
    ((rows c t data).map Prod.fst).Nodup := by
  rw [rows,List.map_map]
  exact StateTable.event_unique ..

theorem checked_erase {c : InvariantView.Context} {t : InvariantView.Attempt}
    {data : Key → FieldPolicy.Fields × Fields} {env : Env} {rc : Int} {x : Row}
    (rule : v11 c.rules = true)
    (accept : check c.rules c.tx rc env (rows c t data) = true)
    (typed : (InvariantView.records c t).all InvariantCleanup.typeOK = true)
    (mem : x ∈ rows c t data) (del : Removed x) :
    BrokerPolicy.MayRemove c.tx env (prior x) ∧
      Sound c.rules c.tx env (some (prior x)) (final x) := by
  apply both_states (check_iff.mp accept) rule (unique ..) mem del
  apply List.all_eq_true.mp typed
  rw [← aligned c t data]
  exact List.mem_map_of_mem mem

/-- The sign and value constraints refer to each step's own post-view.
    Histories carry the same retained key and both of its decoded trees. -/
def Edit (r : Rules) (k : Key) (a b : Tree) : Prop :=
  ∃ (tx : Nat) (rc : Int) (env : Env) (rs : List Row) (x : Row),
    (rs.map Prod.fst).Nodup ∧ x ∈ rs ∧ x.1 = k ∧ tag x = 136 ∧
    x.2.1.edit.deleted = false ∧ x.2.1.edit.before ≠ none ∧ prior x = a ∧ final x = b ∧
    check r tx rc env rs = true ∧ FieldPolicy.check r (rs.map shared) = true

inductive History (r : Rules) (k : Key) : Tree → Tree → Nat → Prop where
  | nil (a) : History r k a a 0
  | cons {a b c n} (step : Edit r k a b) (tail : History r k b c n) :
      History r k a c ((if sequenceNo a = sequenceNo b then 0 else 1) + n)

variable {r : Rules} {k : Key} {a b : Tree} {n : Nat}

theorem checked (edit : Edit r k a b) :
    ∃ tx env, Sound r tx env (some a) b := by
  obtain ⟨tx,_,env,rs,x,un,mem,_,kind,_,old,rfl,rfl,accept,_⟩ := edit
  have opt : before x = some (prior x) := by
    cases h : x.2.1.edit.before <;> simp [before,h] at old ⊢
  rw [← opt]
  exact ⟨tx,env,directly_checked (check_iff.mp accept) un mem kind⟩

theorem advance (edit : Edit r k a b) :
    (sequenceNo a).toNat + (if sequenceNo a = sequenceNo b then 0 else 1) ≤
      (sequenceNo b).toNat := by
  obtain ⟨_,_,s⟩ := checked edit
  have h := BitVec.le_def.mp (s.monotone a rfl)
  split
  · omega
  · rename_i ne
    have diff := mt BitVec.eq_of_toNat_eq ne
    omega

theorem budget (h : History r k a b n) :
    (sequenceNo a).toNat + n ≤ (sequenceNo b).toNat ∧ (sequenceNo a).toNat + n < 2^32 := by
  induction h with
  | nil a => exact ⟨Nat.le_refl _,(sequenceNo a).isLt⟩
  | cons edit _ ih =>
    have := advance edit
    omega

theorem stable (onRule : active r = true) (edit : Edit r k a b) : Stable r 136 a b := by
  obtain ⟨_,_,_,rs,x,_,mem,_,kind,live,old,rfl,rfl,_,fields⟩ := edit
  have test : FieldPolicy.includeRow (shared x) = true := by
    cases p : x.2.1.edit.before <;> simp [FieldPolicy.includeRow,shared,live,p] at old ⊢
  have ok := FieldPolicy.check_iff.mp fields onRule _ (List.mem_map_of_mem mem) test
  have eq : FieldPolicy.tag (shared x) = 136 := kind
  rw [eq] at ok
  exact ok

theorem carried (onRule : active r = true) (h : History r k a b n) : Stable r 136 a b := by
  induction h with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => ⟨rfl,id⟩⟩
  | cons step _ ih => exact FieldPolicy.stable_trans (stable onRule step) ih

theorem identity (onRule : active r = true) (h : History r k a b n) :
    accountID a = accountID b ∧ vaultRef a = vaultRef b ∧
      (v12 r = true → FieldPolicy.flags a = FieldPolicy.flags b) := by
  have eq := (carried onRule h).1
  have broker : ∀ j ∈ FixedTable.broker, j ∈ FieldPolicy.required r 136 := by
    intro j mem
    simp [FieldPolicy.required,mem]
  have acc := eq _ (broker FixedTable.sfAccount (by decide))
  have vault := eq _ (broker FixedTable.sfVaultID (by decide))
  refine ⟨by rw [accountID,acc]; rfl,by rw [vaultRef,LoanSchedule.index,vault]; rfl,?_⟩
  intro later
  have flags := eq FixedTable.sfFlags (by simp [FieldPolicy.required,later,FixedTable.later])
  rw [FieldPolicy.flags,flags]; rfl

theorem public_stays (onRule : active r = true) (modern : v12 r = true)
    (h : History r k a b n) (public : FieldPolicy.flags a = 0) (clean : domain a = none) :
    FieldPolicy.flags b = 0 ∧ domain b = none := by
  induction h with
  | nil => exact ⟨public,clean⟩
  | cons step _ ih =>
    have eq := (identity onRule (.cons step (.nil _))).2.2 modern
    obtain ⟨_,_,sound⟩ := checked step
    have next := eq.symm.trans public
    exact ih next (BrokerPolicy.public_absent sound modern next)

/-- Relate ValidLoan to ValidLoanBroker using a common ordered list.
    Extra observations may differ by key, but the broker and vault reads
    must describe the same tentative view. -/
def loan (env : Env) (x : Row) : InvariantLoan.Row :=
  (x.1,x.2.1,x.2.2.1,{numbers := env.math.numbers,broker := env.broker,vault := env.vault})

theorem shared_fields (env : Env) (rs : List Row) :
    (rs.map (loan env)).map InvariantLoan.shared = rs.map shared := by
  rw [List.map_map]; rfl

variable {env : Env} {rs : List Row} {tx : Nat} {rc : Int} {x y : Row}

theorem deletion_separates (onRule : v11 r = true) (broker : check r tx rc env rs = true)
    (loans : InvariantLoan.check r tx rc (rs.map (loan env)) = true)
    (mem : x ∈ rs) (gone : Removed x) (other : y ∈ rs) :
    ¬InvariantLoan.Removed (loan env y) ∧
      (InvariantLoan.Retained (loan env y) → InvariantLoan.prior (loan env y) = true) := by
  have typ := (may_remove (check_iff.mp broker) onRule mem gone).1
  have present := List.mem_map_of_mem (f := loan env) other
  constructor
  · intro del
    cases typ.symm.trans (InvariantLoan.delete_only loans onRule present del)
  · intro live
    cases p : InvariantLoan.prior (loan env y)
    · cases typ.symm.trans (InvariantLoan.create_only loans onRule present live p)
    · rfl

theorem no_retained_reference (onRule : v11 r = true)
    (loans : InvariantLoan.check r tx rc (rs.map (loan env)) = true)
    (absent : env.broker (key x) = none) (other : y ∈ rs)
    (live : InvariantLoan.Retained (loan env y)) :
    LoanSchedule.index (final y) FixedTable.sfLoanBrokerID ≠ key x := by
  have present := List.mem_map_of_mem (f := loan env) other
  obtain ⟨_,⟨t,resolved,_⟩,_⟩ := (InvariantLoan.strict_entry loans onRule present live).lender
  intro eq
  change env.broker (LoanSchedule.index (final y) FixedTable.sfLoanBrokerID) = some t at resolved
  rw [eq,absent] at resolved
  cases resolved

theorem cover_direct_xrp {v : InvariantLoan.Vault} {t : Tree} {i : LoanSchedule.Index}
    (pass : check r tx rc env rs = true) (un : (rs.map Prod.fst).Nodup)
    (mem : x ∈ rs) (broker : tag x = 136)
    (fix : BrokerPolicy.cleanup r = true) (other : tx ≠ 75)
    (found : env.vault (vaultRef (final x)) = some v) (asset : v.asset = .xrp)
    (account : env.holdings.account (accountID (final x)) = some t)
    (ref : BrokerAssets.brokerRef t = some i)
    (hook : env.holdings.xrpHook (accountID (final x)) (BrokerAssets.balance env.holdings t) =
      BrokerAssets.balance env.holdings t)
    (nn : 0 ≤ BrokerAssets.balance env.holdings t) :
    BrokerScale.cover env.math (final x) = BrokerAssets.balance env.holdings t :=
  (BrokerPolicy.cover_equal (directly_checked (check_iff.mp pass) un mem broker) found fix other).trans
    (BrokerAssets.xrp_broker asset account ref hook nn)

end XRPL.BrokerHistory
