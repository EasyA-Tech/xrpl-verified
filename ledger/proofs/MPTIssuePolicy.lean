import MPTIssueScan
import PrivilegeMasks

/-! Privilege order and count constraints in the issuance finalizer. -/
namespace XRPL.MPTIssuePolicy
open MPTFacts
open MPTIssueScan
open MPTIssueScan.Kind
open PrivilegeMasks (has create destroy must may erase autoCreate)
open Activation (Rules enabled)
open AmendmentTable (featureSingleAssetVault featureLendingProtocol featureMPTokensV2 fixCleanup3_4_0)

structure Tally where
  created : Nat
  destroyed : Nat
  added : Nat
  removed : Nat
  total : Nat
  deriving DecidableEq, Repr

def snapshot (s : Scan) : Tally :=
  ⟨(s.tally openIssue).toNat,(s.tally closeIssue).toNat,(s.tally openToken).toNat,
    (s.tally closeToken).toNat,(s.tally openToken + s.tally closeToken).toNat⟩

def tally (rs : List Row) : Tally :=
  ⟨count rs openIssue,count rs closeIssue,count rs openToken,count rs closeToken,
    count rs openToken + count rs closeToken⟩

theorem exact_tally {rs : List Row} (small : rs.length < 2^32) (r : Rules) :
    snapshot (fold r rs) = tally rs := by
  rw [snapshot,counts r small,counts r small,counts r small,counts r small,total r small]; rfl

def v2 (r : Rules) := enabled r featureMPTokensV2.id
def lending (r : Rules) := enabled r featureLendingProtocol.id
def fix340 (r : Rules) := enabled r fixCleanup3_4_0.id
def enforce (r : Rules) := enabled r featureSingleAssetVault.id || lending r
def eligible (r : Rules) (rc : Int) := rc == 0 || (v2 r && rc == 169)
def pool (r : Rules) (tx : Nat) := v2 r && has tx may && (tx == 37 || tx == 31)
def auth (r : Rules) (tx : Nat) := has tx (must ||| may) || (tx == 2 && enforce r)

def exceeded (r : Rules) (tx : Nat) (n : Tally) :=
  if !lending r then false
  else if fix340 r && tx == 80 then n.removed != 0 || decide (n.added > 2)
  else if fix340 r && tx == 69 then decide (n.added > 1) || decide (n.removed > 1)
  else if modern r && tx == 75 then decide (n.added > 1) || decide (n.removed > 1)
  else decide (n.total > 1)

def authorize (r : Rules) (tx : Nat) (holder : Bool) (n : Tally) : Bool :=
  if n.created > 0 || decide (n.destroyed > 0) then false
  else if pool r tx then
    if holder && tx == 37 && decide (n.added > 0) then false
    else !(decide (n.added > 2) || decide (n.removed > 2))
  else
    if exceeded r tx n then false
    else if holder && (decide (n.added > 0) || decide (n.removed > 0)) then false
    else !(!holder && has tx must && n.total != 1)

def automatic (tx : Nat) (holder : Bool) (n : Tally) : Bool :=
  if n.created > 0 || decide (n.destroyed > 0) || decide (n.removed > 0) then false
  else if (tx == 35 && decide (n.added > 2)) || (tx == 17 && decide (n.added > 1)) then false
  else !holder

def idle (n : Tally) :=
  n.created == 0 && n.destroyed == 0 && n.added == 0 && n.removed == 0

def effects (r : Rules) (tx : Nat) (holder : Bool) (n : Tally) :=
  if has tx create then n.created == 1 && n.destroyed == 0
  else if has tx destroy then n.created == 0 && n.destroyed == 1
  else if auth r tx then authorize r tx holder n
  else if has tx autoCreate then automatic tx holder n
  else if tx == 2 then true
  else if has tx erase && ((tx == 40 && decide (n.removed ≤ 2)) || n.removed == 1) &&
      n.added == 0 && n.created == 0 && n.destroyed == 0 then true
  else idle n

def finalize (r : Rules) (tx : Nat) (rc : Int) (env : Env) (s : Scan) :=
  if !protectsReference r tx env s then false
  else if !protectsBalance r s then false
  else if eligible r rc then
    if s.issuerToken && enforce r then false
    else effects r tx env.holder (snapshot s)
  else idle (snapshot s)

def check (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) :=
  finalize r tx rc env (fold r rs)

def Limit (r : Rules) (tx : Nat) (n : Tally) : Prop :=
  lending r = true →
    if fix340 r = true ∧ tx = 80 then n.removed = 0 ∧ n.added ≤ 2
    else if fix340 r = true ∧ tx = 69 then n.added ≤ 1 ∧ n.removed ≤ 1
    else if modern r = true ∧ tx = 75 then n.added ≤ 1 ∧ n.removed ≤ 1
    else n.total ≤ 1

def Authorized (r : Rules) (tx : Nat) (holder : Bool) (n : Tally) : Prop :=
  n.created = 0 ∧ n.destroyed = 0 ∧
    if pool r tx then
      (holder = true → tx = 37 → n.added = 0) ∧ n.added ≤ 2 ∧ n.removed ≤ 2
    else
      Limit r tx n ∧ (holder = true → n.added = 0 ∧ n.removed = 0) ∧
      (holder = false → has tx must = true → n.total = 1)

def Automatic (tx : Nat) (holder : Bool) (n : Tally) : Prop :=
  n.created = 0 ∧ n.destroyed = 0 ∧ n.removed = 0 ∧
    (tx = 35 → n.added ≤ 2) ∧ (tx = 17 → n.added ≤ 1) ∧ holder = false

def Idle (n : Tally) : Prop :=
  n.created = 0 ∧ n.destroyed = 0 ∧ n.added = 0 ∧ n.removed = 0

def Effects (r : Rules) (tx : Nat) (holder : Bool) (n : Tally) : Prop :=
  if has tx create then n.created = 1 ∧ n.destroyed = 0
  else if has tx destroy then n.created = 0 ∧ n.destroyed = 1
  else if auth r tx then Authorized r tx holder n
  else if has tx autoCreate then Automatic tx holder n
  else if tx = 2 then True
  else Idle n ∨ (has tx erase = true ∧ ((tx = 40 ∧ n.removed ≤ 2) ∨ n.removed = 1) ∧
    n.added = 0 ∧ n.created = 0 ∧ n.destroyed = 0)

def Good (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop :=
  Reference r tx env rs ∧ Balance r rs ∧
    if eligible r rc then
      (enforce r = true → ExcludesIssuer rs) ∧ Effects r tx env.holder (tally rs)
    else Idle (tally rs)

variable {r : Rules} {tx : Nat} {rc : Int} {env : Env} {rs : List Row} {n : Tally} {holder : Bool}

theorem eligible_iff :
    eligible r rc = true ↔ rc = 0 ∨ Activation.Active r featureMPTokensV2.id ∧ rc = 169 := by
  simp [eligible,v2,Activation.enabled_iff]

theorem limit_iff : exceeded r tx n = false ↔ Limit r tx n := by
  unfold exceeded Limit
  cases h : lending r
  · simp
  · simp only [forall_const,Bool.not_true,Bool.false_eq_true,if_false,
      Bool.and_eq_true,beq_iff_eq]
    split <;> first | simp | skip
    all_goals split <;> simp
    all_goals split <;> simp

theorem authorize_iff :
    authorize r tx holder n = true ↔ Authorized r tx holder n := by
  rw [authorize,Authorized,← limit_iff]
  cases a : pool r tx <;> cases holder <;> cases hm : has tx must <;>
    by_cases ht : tx = 37 <;> simp [hm,ht,and_assoc]

theorem automatic_iff : automatic tx holder n = true ↔ Automatic tx holder n := by
  by_cases a : tx = 35 <;> by_cases b : tx = 17 <;> simp [automatic,Automatic,a,b,and_assoc]

theorem idle_iff : idle n = true ↔ Idle n := by simp [idle,Idle,and_assoc]

theorem effects_iff : effects r tx holder n = true ↔ Effects r tx holder n := by
  unfold effects Effects
  cases a : has tx create
  · cases b : has tx destroy
    · cases c : auth r tx
      · cases d : has tx autoCreate
        · by_cases h : tx = 2 <;> simp [h,idle_iff,and_assoc,or_comm]
        · simp [automatic_iff]
      · simp [authorize_iff]
    · simp
  · simp

theorem check_iff (small : rs.length < 2^32) :
    check r tx rc env rs = true ↔ Good r tx rc env rs := by
  rw [check,finalize,exact_tally small,Good,← reference_iff,← balance_iff,
    ← issuer_iff (r := r),← effects_iff,← idle_iff]
  cases e : eligible r rc <;> cases s : enforce r <;> simp [and_assoc]

theorem fallback (good : Good r tx rc env rs) (ineligible : eligible r rc = false) :
    Idle (tally rs) := by
  simpa only [ineligible,Bool.false_eq_true,if_false] using good.2.2

theorem effective (good : Good r tx rc env rs) (hit : eligible r rc = true) :
    (enforce r = true → ExcludesIssuer rs) ∧ Effects r tx env.holder (tally rs) := by
  simpa only [hit,if_true] using good.2.2

theorem absent {k : Kind} : count rs k = 0 ↔ ∀ v ∈ rs, mark k v = false := by
  simp [count,List.filter_eq_nil_iff]

theorem failed (good : Good r tx rc env rs) (fail : rc ≠ 0)
    (complete : rc ≠ 169 ∨ v2 r = false) (v : Row) (mem : v ∈ rs) (k : Kind) :
    mark k v = false := by
  have disabled : eligible r rc = false := by
    rcases complete with a | a <;> simp [eligible,fail,a]
  obtain ⟨a,b,c,d⟩ := fallback good disabled
  cases k
  · exact absent.mp a v mem
  · exact absent.mp b v mem
  · exact absent.mp c v mem
  · exact absent.mp d v mem

theorem notice_issuer (good : Good r tx rc env rs) (hit : eligible r rc = true)
    (onRule : enforce r = true) {v : Row} (mem : v ∈ rs) (fresh : mark openToken v = true) :
    issuer (post v).side.issuanceID ≠ (post v).holder :=
  (effective good hit).1 onRule v mem fresh

theorem create_case (good : Good r tx rc env rs) (hit : eligible r rc = true)
    (actor : tx = 54 ∨ tx = 65) :
    count rs openIssue = 1 ∧ count rs closeIssue = 0 := by
  have key : has tx create = true := by rw [PrivilegeMasks.has_iff,PrivilegeMasks.issuance.1]; simpa
  have e := (effective good hit).2
  rw [Effects,if_pos key] at e
  exact e

theorem destroy_case (good : Good r tx rc env rs) (hit : eligible r rc = true)
    (actor : tx = 55 ∨ tx = 67) :
    count rs openIssue = 0 ∧ count rs closeIssue = 1 := by
  have no : has tx create = false := by rcases actor with h|h <;> subst tx <;> decide
  have key : has tx destroy = true := by
    rw [PrivilegeMasks.has_iff,PrivilegeMasks.issuance.2]; simpa
  have e := (effective good hit).2
  simp only [Effects,no,key,Bool.false_eq_true,if_false,if_true] at e
  exact e

theorem no_issuance (good : Good r tx rc env rs) (normal : tx ≠ 2 ∨ enforce r = true)
    (noCreate : has tx create = false) (noDelete : has tx destroy = false) :
    count rs openIssue = 0 ∧ count rs closeIssue = 0 := by
  cases hit : eligible r rc with
  | false => exact ⟨(fallback good hit).1,(fallback good hit).2.1⟩
  | true =>
    have e := (effective good hit).2
    simp only [Effects,noCreate,noDelete,Bool.false_eq_true,if_false] at e
    split at e
    · exact ⟨e.1,e.2.1⟩
    · next no =>
      split at e
      · exact ⟨e.1,e.2.1⟩
      · have notEscrow : tx ≠ 2 := by
          intro eq
          have rule := normal.resolve_left (by exact fun h => h eq)
          exact no (by simp [auth,rule,eq])
        rw [if_neg notEscrow] at e
        rcases e with idle|gone
        · exact ⟨idle.1,idle.2.1⟩
        · exact gone.2.2.2

theorem actor (good : Good r tx rc env rs) {v : Row} (mem : v ∈ rs)
    (written : mark openIssue v = true ∨ mark closeIssue v = true) :
    tx = 54 ∨ tx = 65 ∨ tx = 55 ∨ tx = 67 ∨ (tx = 2 ∧ enforce r = false) := by
  cases a : has tx create with
  | true =>
    rw [PrivilegeMasks.has_iff,PrivilegeMasks.issuance.1] at a
    simp at a; exact a.elim Or.inl (fun b => Or.inr (Or.inl b))
  | false =>
    cases b : has tx destroy with
    | true =>
      rw [PrivilegeMasks.has_iff,PrivilegeMasks.issuance.2] at b
      simp at b
      exact Or.inr (Or.inr (b.elim Or.inl (fun c => Or.inr (Or.inl c))))
    | false =>
      by_cases legacyEscrow : tx = 2 ∧ enforce r = false
      · exact Or.inr (Or.inr (Or.inr (Or.inr legacyEscrow)))
      have normal : tx ≠ 2 ∨ enforce r = true := by
        by_cases t : tx = 2
        · cases h : enforce r
          · exact (legacyEscrow ⟨t,h⟩).elim
          · exact Or.inr rfl
        · exact Or.inl t
      obtain ⟨u,w⟩ := no_issuance good normal a b
      rw [absent.mp u v mem,absent.mp w v mem] at written
      simp at written

theorem required_actor (good : Good r 57 rc env rs) (hit : eligible r rc = true) :
    (env.holder = true → count rs openToken = 0 ∧ count rs closeToken = 0) ∧
    (env.holder = false → count rs openToken + count rs closeToken = 1) := by
  have e := (effective good hit).2
  have c : has 57 create = false := by decide
  have d : has 57 destroy = false := by decide
  have m : has 57 must = true := by decide
  have a : auth r 57 = true := by
    rw [auth,PrivilegeMasks.either,m]; rfl
  have p : pool r 57 = false := by simp [pool]
  simp only [Effects,c,d,a,Bool.false_eq_true,if_false,if_true,Authorized,p] at e
  exact ⟨e.2.2.2.1,fun absent => e.2.2.2.2 absent m⟩

theorem pool_limit (good : Good r tx rc env rs) (hit : eligible r rc = true)
    (poolTx : tx = 31 ∨ tx = 37) (onRule : v2 r = true) :
    count rs openToken ≤ 2 ∧ count rs closeToken ≤ 2 ∧
      (env.holder = true → tx = 37 → count rs openToken = 0) := by
  have c : has tx create = false := by rcases poolTx with h|h <;> subst tx <;> decide
  have d : has tx destroy = false := by rcases poolTx with h|h <;> subst tx <;> decide
  have yes : has tx may = true := by rcases poolTx with h|h <;> subst tx <;> decide
  have a : auth r tx = true := by rw [auth,PrivilegeMasks.either,yes]; simp
  have p : pool r tx = true := by
    rw [pool,onRule,yes]
    rcases poolTx with h|h <;> simp [h]
  have e := (effective good hit).2
  simp only [Effects,c,d,a,Bool.false_eq_true,if_false,if_true,Authorized,p] at e
  exact ⟨e.2.2.2.1,e.2.2.2.2,e.2.2.1⟩

end XRPL.MPTIssuePolicy
