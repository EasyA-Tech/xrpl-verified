import AMMTrace

/-! Slot 20, ValidAMM, for the normal returns of the pinned release. -/
namespace XRPL.InvariantAMM
open AMMTrace (Acc summary)
open Activation (Rules enabled)
open AMMNumber (normal creation)
open AMMChecks
open ClawAmount (units Canonical)

abbrev Fields := AMMTrace.Fields
abbrev Row := AMMTrace.Row
abbrev attach := AMMTrace.attach

structure Env where
  hash : SHAMap.Hash := SHAHalf.hash
  view : AMMPool.View := {}
  amounts : AMMPool.Pair := (.xrp,.xrp)
  assets : AMMPool.Pair := (.xrp,.xrp)
  math : AMMNumber.Math := {}

inductive Branch where
  | create | deposit | withdraw | bid | vote | delete | dex | other
  deriving DecidableEq, Repr

def classify : Nat → Branch
  | 35 => .create
  | 36 => .deposit
  | 31 | 37 => .withdraw
  | 39 => .bid
  | 38 => .vote
  | 40 => .delete
  | 17 | 7 | 0 => .dex
  | _ => .other

def enforce (r : Rules) := enabled r AmendmentTable.fixAMMv1_3.id
def cleanup (r : Rules) := enabled r AmendmentTable.fixCleanup3_3_0.id
def floorEnabled (r : Rules) := enabled r AmendmentTable.fixCleanup3_5_0.id
def selected (rc : Int) := rc == 0 || rc == 169
def permits (tx : Nat) := tx == 37 || tx == 31 || tx == 40

def before (e : Row) := e.2.2.oldLP
def after (e : Row) := e.2.2.newLP

def balances (r : Rules) (env : Env) (e : Row) (a : AMMPool.Pair) :=
  AMMPool.pool r env.hash env.view e.2.2.account a (after e)

def vote (r : Rules) (s : Acc) :=
  if s.live.map after != s.old.map before || s.pool then !enforce r else true

def burnt (s : Acc) :=
  match s.old, s.live with
  | some b, some a =>
    ClawAmount.less (before b).amount (after a).amount ||
      decide (ClawAmount.signum (after a).amount ≤ 0)
  | _,_ => false

def bid (r : Rules) (env : Env) (s : Acc) :=
  if s.pool then !enforce r
  else if burnt s then !enforce r
  else if floorEnabled r then
    s.live.all fun e => floorCheck (normal env.math r) (balances r env e env.assets)
  else true

def create (r : Rules) (env : Env) (s : Acc) :=
  if s.live.any (fun e => created (creation env.math r) (balances r env e env.amounts))
  then true else !enforce r

def deposit (r : Rules) (env : Env) (s : Acc) :=
  if s.live.any (fun e => general (normal env.math r) (balances r env e env.assets) false)
  then true else !enforce r

def withdraw (r : Rules) (env : Env) (s : Acc) :=
  if cleanup r && s.deleted.isSome then true
  else if s.live.all (fun e => general (normal env.math r) (balances r env e env.assets) true)
  then true else !enforce r

def dex (r : Rules) (s : Acc) := if s.live.isSome then !enforce r else true

/-- Includes the inconsistent optional-field branch in finalizeDelete. -/
def confirmDelete (rc : Int) (flag : Bool) (lp : Option AMMPool.LP) :=
  if rc = 0 then
    if !flag then false
    else match lp with
      | none => false
      | some l => l.amount.mantissa == 0
  else !flag

def delete (r : Rules) (rc : Int) (s : Acc) :=
  if s.live.isSome && enforce r then false
  else if cleanup r then confirmDelete rc s.deleted.isSome (s.deleted.map before)
  else true

def branch (r : Rules) (rc : Int) (env : Env) (s : Acc) : Branch → Bool
  | .create => create r env s
  | .deposit => deposit r env s
  | .withdraw => withdraw r env s
  | .bid => bid r env s
  | .vote => vote r s
  | .delete => delete r rc s
  | .dex => dex r s
  | .other => true

def finalize (r : Rules) (tx : Nat) (rc : Int) (env : Env) (s : Acc) :=
  if !selected rc then true
  else if cleanup r && s.deleted.isSome && !permits tx then false
  else branch r rc env s (classify tx)

def check (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Bool :=
  finalize r tx rc env (rs.foldl AMMTrace.visit {})

def CreateOK (r : Rules) (env : Env) (e : Row) : Prop :=
  let c := creation env.math r
  let b := balances r env e env.amounts
  Positive b ∧ ∃ mean, AMMRoot.root2 c (radicand c b) = some mean ∧ AMMNumber.lp c mean = b.share

def GeneralOK (r : Rules) (env : Env) (e : Row) (z : Bool) : Prop :=
  let c := normal env.math r
  let b := balances r env e env.assets
  (Positive b ∨ (z = true ∧ Empty b)) ∧ ∃ mean,
    AMMRoot.root2 c (radicand c b) = some mean ∧ Precision c mean b.share

def FloorOK (r : Rules) (env : Env) (e : Row) : Prop :=
  let c := normal env.math r
  let b := balances r env e env.assets
  AMMNumber.less (square c b.share) (radicand c b) = false

def Early (s : Acc) := s.pool = true ∨ ∃ b a, s.old = some b ∧ s.live = some a ∧
  (ClawAmount.less (before b).amount (after a).amount = true ∨ units (after a).amount ≤ 0)

def DeleteOK (s : Acc) (rc : Int) : Prop :=
  if rc = 0 then ∃ e, s.deleted = some e ∧ units (before e).amount = 0
  else s.deleted = none

def Criteria (r : Rules) (rc : Int) (env : Env) (s : Acc) : Branch → Prop
  | .create => enforce r = true → ∃ e, s.live = some e ∧ CreateOK r env e
  | .deposit => enforce r = true → ∃ e, s.live = some e ∧ GeneralOK r env e false
  | .withdraw => enforce r = true → (cleanup r = true → s.deleted = none) →
      ∀ e, s.live = some e → GeneralOK r env e true
  | .bid => (Early s → enforce r = false) ∧
      (¬Early s → floorEnabled r = true → ∀ e, s.live = some e → FloorOK r env e)
  | .vote => enforce r = true → s.live.map after = s.old.map before ∧ s.pool = false
  | .delete => (enforce r = true → s.live = none) ∧ (cleanup r = true → DeleteOK s rc)
  | .dex => enforce r = true → s.live = none
  | .other => True

def Accepts (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop :=
  (rc = 0 ∨ rc = 169) →
    (cleanup r = true → (summary rs).deleted ≠ none → tx = 37 ∨ tx = 31 ∨ tx = 40) ∧
    Criteria r rc env (summary rs) (classify tx)

variable {r : Rules} {tx : Nat} {rc : Int} {env : Env} {rs : List Row}
    {s : Acc} {e b : Row} {k : Branch}

theorem classify_withdraw : classify tx = .withdraw ↔ tx = 37 ∨ tx = 31 := by
  unfold classify
  split <;> simp_all <;> omega

theorem classify_dex : classify tx = .dex ↔ tx = 0 ∨ tx = 7 ∨ tx = 17 := by
  unfold classify
  split <;> simp_all <;> omega

theorem opt_exists {x : Option Row} {f : Row → Bool} {p : Row → Prop}
    (eq : ∀ a, f a = true ↔ p a) : x.any f = true ↔ ∃ a, x = some a ∧ p a := by
  cases x <;> simp [eq]

theorem opt_all {x : Option Row} {f : Row → Bool} {p : Row → Prop}
    (eq : ∀ a, f a = true ↔ p a) : x.all f = true ↔ ∀ a, x = some a → p a := by
  cases x <;> simp [eq]

theorem vote_iff : vote r s = true ↔ Criteria r rc env s .vote := by
  cases f : enforce r <;> simp [vote,Criteria,f]

theorem early_iff : Early s ↔ s.pool = true ∨ burnt s = true := by
  have aux (a : Row) : units (after a).amount ≤ 0 ↔ ClawAmount.signum (after a).amount ≤ 0 :=
    by rw [← Int.not_lt,← Int.not_lt,(ClawAmount.sign_exact _).2]
  cases h : s.old <;> cases a : s.live <;> simp [Early,burnt,h,a,aux]

theorem bid_iff : bid r env s = true ↔ Criteria r rc env s .bid := by
  have aux : (s.live.all fun a => floorCheck (normal env.math r) (balances r env a env.assets)) =
      true ↔ ∀ a, s.live = some a → FloorOK r env a := opt_all (fun _ => floor_iff)
  cases h : s.pool <;> cases a : burnt s <;>
    cases u : floorEnabled r <;> simp [bid,Criteria,early_iff,h,a,u,aux]

theorem create_iff : create r env s = true ↔ Criteria r rc env s .create := by
  have aux : (s.live.any fun a => created (creation env.math r) (balances r env a env.amounts)) =
      true ↔ ∃ a, s.live = some a ∧ CreateOK r env a := opt_exists (fun _ => created_iff)
  cases h : enforce r <;> simp [create,Criteria,h,aux]

theorem deposit_iff : deposit r env s = true ↔ Criteria r rc env s .deposit := by
  have aux : (s.live.any fun a =>
      general (normal env.math r) (balances r env a env.assets) false) =
      true ↔ ∃ a, s.live = some a ∧ GeneralOK r env a false := opt_exists (fun _ => general_iff)
  cases h : enforce r <;> simp [deposit,Criteria,h,aux]

theorem withdraw_iff : withdraw r env s = true ↔ Criteria r rc env s .withdraw := by
  have aux : (s.live.all fun a =>
      general (normal env.math r) (balances r env a env.assets) true) =
      true ↔ ∀ a, s.live = some a → GeneralOK r env a true := opt_all (fun _ => general_iff)
  cases h : enforce r <;> cases m : cleanup r <;> cases d : s.deleted <;>
    simp [withdraw,Criteria,h,m,d,aux]

theorem dex_iff : dex r s = true ↔ Criteria r rc env s .dex := by
  cases h : enforce r <;> cases a : s.live <;> simp [dex,Criteria,h,a]

theorem confirm_iff :
    confirmDelete rc s.deleted.isSome (s.deleted.map before) = true ↔ DeleteOK s rc := by
  by_cases success : rc = 0 <;> cases h : s.deleted <;>
    simp [confirmDelete,DeleteOK,h,success,units_zero]

theorem missing_lp : confirmDelete 0 true none = false := rfl

theorem delete_iff : delete r rc s = true ↔ Criteria r rc env s .delete := by
  cases h : enforce r <;> cases a : s.live <;> cases m : cleanup r <;>
    simp [delete,Criteria,h,a,m,confirm_iff]

theorem branch_iff : branch r rc env s k = true ↔ Criteria r rc env s k := by
  cases k
  · exact create_iff
  · exact deposit_iff
  · exact withdraw_iff
  · exact bid_iff
  · exact vote_iff
  · exact delete_iff
  · exact dex_iff
  exact iff_of_true rfl trivial

theorem check_iff : check r tx rc env rs = true ↔ Accepts r tx rc env rs := by
  have which : selected rc = true ↔ rc = 0 ∨ rc = 169 := by simp [selected]
  have ok : permits tx = true ↔ tx = 37 ∨ tx = 31 ∨ tx = 40 := by simp [permits,or_assoc]
  rw [check,AMMTrace.scan,finalize,Accepts,← which,← ok]
  cases a : selected rc
  · simp
  cases m : cleanup r <;> cases d : (summary rs).deleted <;>
    cases p : permits tx <;> simp [branch_iff]

theorem bypass (different : rc ≠ 0) (error : rc ≠ 169) :
    check r tx rc env rs = true := by
  simp [check_iff,Accepts,different,error]

theorem permit_deletion (ok : check r tx rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : cleanup r = true) (x : Row) (mem : x ∈ rs) (gone : x.2.1.edit.deleted = true)
    (was : InvariantCleanup.source x.2.1 = some AMMTrace.amm) :
    tx = 37 ∨ tx = 31 ∨ tx = 40 := by
  apply ((check_iff.mp ok) active).1 on
  intro no
  have bad := AMMTrace.last_none.mp (show AMMTrace.last AMMTrace.deleted rs = none from no) x mem
  simp [AMMTrace.deleted,gone,was] at bad

theorem deleted_zero (ok : check r 40 0 env rs = true) (on : cleanup r = true) :
    ∃ x, (summary rs).deleted = some x ∧ x ∈ rs ∧ x.2.1.edit.deleted = true ∧
      InvariantCleanup.source x.2.1 = some AMMTrace.amm ∧ units (before x).amount = 0 := by
  have c : Criteria r 0 env (summary rs) .delete := ((check_iff.mp ok) (.inl rfl)).2
  have z := c.2 on
  simp only [DeleteOK,if_true] at z
  obtain ⟨x,hit,zero⟩ := z
  obtain ⟨mem,d,b⟩ := AMMTrace.deletion_origin hit
  exact ⟨x,hit,mem,d,b,zero⟩

theorem incomplete (on : cleanup r = true) :
    check r 40 169 env rs = true ↔ (enforce r = true → (summary rs).live = none) ∧
      ∀ x ∈ rs, AMMTrace.deleted x = false := by
  have eq : (summary rs).deleted = none ↔ ∀ x ∈ rs, AMMTrace.deleted x = false :=
    AMMTrace.last_none
  simp [check_iff,Accepts,classify,Criteria,on,DeleteOK,eq]

theorem final_withdraw (w : tx = 37 ∨ tx = 31)
    (on : cleanup r = true) (hit : (summary rs).deleted = some e) :
    check r tx rc env rs = true := by
  refine check_iff.mpr fun _ => ⟨fun _ _ => by omega,?_⟩
  rw [classify_withdraw.mpr w]
  intro _ no
  have bad := no on
  simp [hit] at bad

theorem dex_no_live (ok : check r tx rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (kind : tx = 0 ∨ tx = 7 ∨ tx = 17) (on : enforce r = true) :
    ∀ x ∈ rs, AMMTrace.live x = false := by
  have c := ((check_iff.mp ok) active).2
  rw [classify_dex.mpr kind] at c
  exact AMMTrace.last_none.mp (show AMMTrace.last AMMTrace.live rs = none from c on)

theorem vote_preserves (ok : check r 38 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : enforce r = true) :
    (∀ x ∈ rs, x.2.1.edit.deleted = false → AMMTrace.marked x = false) ∧
    ((summary rs).live = none ↔ (summary rs).old = none) ∧
    ∀ a b, (summary rs).live = some a → (summary rs).old = some b → after a = before b := by
  have c : Criteria r rc env (summary rs) .vote := ((check_iff.mp ok) active).2
  obtain ⟨eq,no⟩ := c on
  refine ⟨AMMTrace.pool_clear.mp no,?_,?_⟩
  · cases u : (summary rs).live <;> cases v : (summary rs).old <;> simp [u,v] at eq ⊢
  intro a b u v
  simpa [u,v] using eq

theorem bid_effects (ok : check r 39 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : enforce r = true) :
    (summary rs).pool = false ∧
    (∀ x y, (summary rs).old = some x → (summary rs).live = some y →
      Canonical (before x).amount → Canonical (after y).amount →
      0 < units (after y).amount ∧ units (after y).amount ≤ units (before x).amount) ∧
    (floorEnabled r = true → ∀ x, (summary rs).live = some x → FloorOK r env x) := by
  have c : Criteria r rc env (summary rs) .bid := ((check_iff.mp ok) active).2
  have no : ¬ Early (summary rs) := fun yes => Bool.noConfusion (on.symm.trans (c.1 yes))
  refine ⟨Bool.eq_false_iff.mpr fun h => no (.inl h),?_,c.2 no⟩
  intro x y old live a b
  have impossible := fun bad => no (.inr ⟨x,y,old,live,bad⟩)
  exact ⟨Int.not_le.mp fun nz => impossible (.inr nz),
    Int.not_lt.mp fun lt => impossible (.inl ((ClawAmount.less_iff a b).mpr lt))⟩

theorem bid_early (off : enforce r = false)
    (warning : Early (summary rs)) (proper : cleanup r = true → (summary rs).deleted = none) :
    check r 39 rc env rs = true := by
  refine check_iff.mpr fun _ => ⟨fun clean present => (present (proper clean)).elim,?_⟩
  exact ⟨fun _ => off,fun h => (h warning).elim⟩

theorem independent_floor (ok : check r 39 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (quiet : ¬Early (summary rs)) (on : floorEnabled r = true)
    (hit : (summary rs).live = some e) : FloorOK r env e := by
  have c : Criteria r rc env (summary rs) .bid := ((check_iff.mp ok) active).2
  exact c.2 quiet on e hit

/-- Source interpretation using a finite successful Newton trajectory of
    any length. The bound in Math.fuel never occurs in this predicate. -/
def Creation (r : Rules) (env : Env) (e : Row) : Prop :=
  let c := creation env.math r
  let b := balances r env e env.amounts
  Positive b ∧ ∃ mean, AMMRoot.Returns c (radicand c b) mean ∧ AMMNumber.lp c mean = b.share

def General (r : Rules) (env : Env) (e : Row) (z : Bool) : Prop :=
  let c := normal env.math r
  let b := balances r env e env.assets
  (Positive b ∨ (z = true ∧ Empty b)) ∧ ∃ mean,
    AMMRoot.Returns c (radicand c b) mean ∧ Precision c mean b.share

def Unbounded (r : Rules) (rc : Int) (env : Env) (s : Acc) : Branch → Prop
  | .create => enforce r = true → ∃ e, s.live = some e ∧ Creation r env e
  | .deposit => enforce r = true → ∃ e, s.live = some e ∧ General r env e false
  | .withdraw => enforce r = true → (cleanup r = true → s.deleted = none) →
      ∀ e, s.live = some e → General r env e true
  | k => Criteria r rc env s k

/-- Iteration premise restricted to roots actually requested by the finalizer.
    For example, Create runs root2 only if all three balances are positive. -/
def Enough (r : Rules) (env : Env) (s : Acc) : Branch → Prop
  | .create => ∀ e, s.live = some e → Positive (balances r env e env.amounts) →
      Supported (creation env.math r) (balances r env e env.amounts)
  | .deposit => ∀ e, s.live = some e →
      Supported (normal env.math r) (balances r env e env.assets)
  | .withdraw => (cleanup r = true → s.deleted = none) → ∀ e, s.live = some e →
      Supported (normal env.math r) (balances r env e env.assets)
  | _ => True

theorem creation_sound (yes : CreateOK r env e) : Creation r env e := by
  obtain ⟨pos,mean,loop,eq⟩ := yes
  exact ⟨pos,mean,AMMRoot.root_returned loop,eq⟩

theorem general_sound {z : Bool} (yes : GeneralOK r env e z) : General r env e z := by
  obtain ⟨pos,mean,loop,eq⟩ := yes
  exact ⟨pos,mean,AMMRoot.root_returned loop,eq⟩

theorem criteria_sound (ok : Criteria r rc env s k) : Unbounded r rc env s k := by
  cases k
  · intro on
    obtain ⟨x,h,y⟩ := ok on
    exact ⟨x,h,creation_sound y⟩
  · intro on
    obtain ⟨x,h,y⟩ := ok on
    exact ⟨x,h,general_sound y⟩
  · exact fun on no x h => general_sound (ok on no x h)
  all_goals exact ok

theorem criteria_complete (done : Enough r env s k) (ok : Unbounded r rc env s k) :
    Criteria r rc env s k := by
  cases k
  · intro on
    obtain ⟨x,h,pos,m,trace,eq⟩ := ok on
    exact ⟨x,h,pos,m,(AMMRoot.root_adequate (done x h pos)).mpr trace,eq⟩
  · intro on
    obtain ⟨x,h,pos,m,trace,eq⟩ := ok on
    exact ⟨x,h,pos,m,(AMMRoot.root_adequate (done x h)).mpr trace,eq⟩
  · intro on no x h
    obtain ⟨pos,m,trace,eq⟩ := ok on no x h
    exact ⟨pos,m,(AMMRoot.root_adequate (done no x h)).mpr trace,eq⟩
  all_goals exact ok

def LegalDelete (r : Rules) (tx : Nat) (rs : List Row) : Prop :=
  cleanup r = true → (summary rs).deleted ≠ none → tx = 37 ∨ tx = 31 ∨ tx = 40

theorem trace_iff (done : (rc = 0 ∨ rc = 169) → LegalDelete r tx rs →
    Enough r env (summary rs) (classify tx)) :
    check r tx rc env rs = true ↔
      ((rc = 0 ∨ rc = 169) → LegalDelete r tx rs ∧
        Unbounded r rc env (summary rs) (classify tx)) := by
  rw [check_iff]
  constructor
  · exact fun ok h => ⟨(ok h).1,criteria_sound (ok h).2⟩
  exact fun ok h => ⟨(ok h).1,criteria_complete (done h (ok h).1) (ok h).2⟩

theorem creation_required (ok : check r 35 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : enforce r = true) :
    ∃ e ∈ rs, AMMTrace.live e = true ∧ (summary rs).live = some e ∧ Creation r env e := by
  have c : Unbounded r rc env (summary rs) .create := criteria_sound ((check_iff.mp ok) active).2
  obtain ⟨x,hit,spec⟩ := c on
  have origin := AMMTrace.last_some (p := AMMTrace.live) (rs := rs) hit
  exact ⟨x,origin.1,origin.2,hit,spec⟩

theorem deposit_positive (ok : check r 36 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : enforce r = true) :
    ∃ e ∈ rs, (summary rs).live = some e ∧ Positive (balances r env e env.assets) ∧
      General r env e false := by
  have c : Unbounded r rc env (summary rs) .deposit := criteria_sound ((check_iff.mp ok) active).2
  obtain ⟨x,hit,spec⟩ := c on
  exact ⟨x,(AMMTrace.live_origin hit).1,hit,by simpa using spec.1,spec⟩

theorem withdraw_zero (ok : check r tx rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (kind : tx = 37 ∨ tx = 31) (on : enforce r = true)
    (no : cleanup r = true → (summary rs).deleted = none) (hit : (summary rs).live = some e)
    (zero : units (balances r env e env.assets).first = 0 ∨
      units (balances r env e env.assets).second = 0 ∨ units (after e).amount = 0) :
    Empty (balances r env e env.assets) := by
  have c := ((check_iff.mp ok) active).2
  rw [classify_withdraw.mpr kind] at c
  exact valid_empty (c := normal env.math r) (general_iff.mpr (c on no e hit)) zero

def Funded (env : Env) (e : Row) (pair : AMMPool.Pair) :=
  AMMPool.Found env.hash env.view e.2.2.account pair.1 ∧
    AMMPool.Found env.hash env.view e.2.2.account pair.2

theorem both_assets {pair : AMMPool.Pair} (hooks : AMMPool.ZeroPreserving env.view)
    (pos : Positive (balances r env e pair)) : Funded env e pair :=
  ⟨AMMPool.backed (r := r) hooks pos.1, AMMPool.backed (r := r) hooks pos.2.1⟩

theorem deposit_backed (ok : check r 36 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : enforce r = true) (hooks : AMMPool.ZeroPreserving env.view) :
    ∃ x ∈ rs, (summary rs).live = some x ∧ Funded env x env.assets := by
  obtain ⟨x,mem,hit,pos,_⟩ := deposit_positive ok active on
  exact ⟨x,mem,hit,both_assets hooks pos⟩

theorem creation_backed (ok : check r 35 rc env rs = true) (active : rc = 0 ∨ rc = 169)
    (on : enforce r = true) (hooks : AMMPool.ZeroPreserving env.view) :
    ∃ x ∈ rs, (summary rs).live = some x ∧ Funded env x env.amounts := by
  obtain ⟨x,mem,_,hit,rule⟩ := creation_required ok active on
  exact ⟨x,mem,hit,both_assets (r := r) (e := x) (pair := env.amounts) hooks rule.1⟩

end XRPL.InvariantAMM
