import MPTRows

/-! Public holdings, locked amounts and confidential outstanding balances
    on one journal. Distinct branch premises are stated for the ordinary
    and confidential transaction families. -/
namespace XRPL.MPTCombined
open MPTFacts
open Activation (Rules)
open MPTIndex (Issue)
open MPTSecretScan (net items Item field debit Phase)
open MPTSecretScan.Metric
open MPTSecretArithmetic (sum)
open MPTSecretPolicy (resolve)
open MPTRows (observations lockChange)
open InvariantMPTBalance (Legal Required cap)
open MPTConservation (combined Unique Valid Frame Erased gap)

def Covers (env : Env) (rs : List Row) : Prop :=
  ∀ k ∈ (items rs).map MPTSecretScan.id, ∃ a, resolve env k (items rs) = some a

def FitsCOA (xs : List Item) : Prop :=
  ∀ i ∈ xs, (field i confidentialValue).toNat ≤ cap

def coa (k : Issue) (sub : Bool) (xs : List Item) : Int :=
  (xs.map (fun i => if MPTSecretScan.id i == k && debit i == sub then
       ((field i confidentialValue).toNat : Int) else 0)).sum

variable {rs : List Row} {xs : List Item} {k : Issue} {r : Rules} {tx : Nat}
  {rc : Int} {env : Env} {v : Row} {f : MPTConservation.State}

theorem coa_nonnegative (k : Issue) (sub : Bool) (xs : List Item) :
    0 ≤ coa k sub xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    rw [coa,List.map_cons,List.sum_cons]
    apply Int.add_nonneg _ ih
    split <;> omega

theorem coa_exact (fit : FitsCOA xs) (k : Issue) (sub : Bool) :
    sum k confidentialValue sub xs = coa k sub xs := by
  unfold sum coa
  congr 1
  apply List.map_congr_left
  intro i hit
  rw [MPTSecretArithmetic.weight,MPTSecretScan.unclamped (fit i hit)]

theorem coa_delta (fit : FitsCOA xs) (k : Issue) :
    net k confidentialValue xs = coa k false xs - coa k true xs := by
  rw [MPTSecretArithmetic.difference,coa_exact fit,coa_exact fit]

theorem absent (miss : k ∉ xs.map MPTSecretScan.id) (m : MPTSecretScan.Metric) :
    net k m xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.mem_cons,not_or] at miss
    rw [MPTSecretScan.net_cons,ih miss.2]
    simp [MPTSecretScan.piece,Ne.symm miss.1]

theorem regular (ok : InvariantMPTBalance.Good rc (rs.map balance))
    (unique : Unique (observations rs)) (k : Issue) :
    net k publicValue (items rs) + lockChange k (items rs) =
      net k outstanding (items rs) := by
  rw [MPTRows.outstanding_net ok.1 unique,← MPTRows.public_net ok.1]
  exact MPTPolicy.per_id ok k

theorem covered (ok : JointMPT.ConfidentialOK r tx 0 env rs)
    (seen : Covers env rs) (k : Issue)
    (actual : tx ∈ InvariantMPTBalance.confidential ∨ net k confidentialValue (items rs) ≠ 0) :
    net k publicValue (items rs) + net k confidentialValue (items rs) =
      net k outstanding (items rs) := by
  by_cases used : k ∈ (items rs).map MPTSecretScan.id
  · obtain ⟨a,hit⟩ := seen k used
    have lane := JointMPT.resolved ok hit
    exact actual.elim (MPTSecretPolicy.confidential_balance lane) lane.conservation
  · rw [absent used,absent used,absent used]; rfl

theorem shared_effect (publicPass : InvariantMPTBalance.Good 0 (rs.map balance))
    (secret : JointMPT.ConfidentialOK r tx 0 env rs)
    (unique : Unique (observations rs)) (seen : Covers env rs) (k : Issue)
    (changed : net k confidentialValue (items rs) ≠ 0) :
    lockChange k (items rs) = net k confidentialValue (items rs) := by
  have ordinary := regular publicPass unique k
  have both := covered secret seen k (Or.inr changed)
  omega

theorem private_effect (secret : JointMPT.ConfidentialOK r tx 0 env rs)
    (special : tx ∈ InvariantMPTBalance.confidential) (seen : Covers env rs)
    (unique : Unique (observations rs)) (valid : ∀ i ∈ observations rs, Legal i) (k : Issue) :
    InvariantMPTBalance.net k (observations rs) + net k confidentialValue (items rs) =
    InvariantMPTBalance.read k true (observations rs) -
      InvariantMPTBalance.read k false (observations rs) + lockChange k (items rs) := by
  have lane := covered secret seen k (Or.inl special)
  rw [MPTRows.outstanding_net valid unique] at lane
  rw [MPTRows.public_net valid]; omega

structure State where
  values : MPTConservation.State
  confidential : Issue → Int

def visible (i : Item) := debit i || !deleted i.2

def state (f : State) (rs : List Row) (terminal : Bool) : State :=
  ⟨combined f.values (rs.map balance) terminal,
   fun k => f.confidential k + coa k (!terminal) ((items rs).filter visible)⟩

def residual (s : State) (k : Issue) := gap s.values k - s.confidential k

def Sound (s : State) := Valid s.values ∧
  ∀ k, 0 ≤ s.confidential k ∧ 0 ≤ residual s k

/-- Each journal states which rule supplies conservation. Ordinary
    transactions retain COA. Confidential operations retain aggregate
    locks and require an issuance for every affected group. -/
inductive Path (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop
  | ordinary (onRule : Required r tx rc) (staticCOA : ∀ k, net k confidentialValue (items rs) = 0)
  | confidential (special : tx ∈ InvariantMPTBalance.confidential) (success : rc = 0)
      (covered : Covers env rs) (staticLocks : ∀ k, lockChange k (items rs) = 0)
      (limits : ∀ i ∈ observations rs, Legal i)

structure Journal where
  rules : Rules
  tx : Nat
  rc : Int
  env : Env
  entries : List Row
  frame : State

def before (j : Journal) := state j.frame j.entries false
def after (j : Journal) := state j.frame j.entries true

structure Applied (j : Journal) : Prop where
  shape : j.entries.length < 2^32
  fix : modern j.rules = true
  issuance : JointMPT.issue j.rules j.tx j.rc j.env j.entries = true
  secret : JointMPT.confidential j.rules j.tx j.rc j.env j.entries = true
  publicPass : InvariantMPTBalance.check j.rules j.tx j.rc (j.entries.map balance) = true
  path : Path j.rules j.tx j.rc j.env j.entries
  unique : Unique (observations j.entries)
  holdingFrame : Frame j.frame.values (j.entries.map balance)
  privateFrame : ∀ k, 0 ≤ j.frame.confidential k
  coaFits : FitsCOA (items j.entries)
  erasedOutstanding : ∀ u ∈ j.entries, deleted u = true → newIssue u = true →
    (post u).side.outstanding = 0
  erasedLocks : ∀ u ∈ j.entries, deleted u = true → newToken u = true →
    (post u).side.locked.getD 0 = 0
  erasedCOA : ∀ u ∈ j.entries, deleted u = true → newIssue u = true →
    held (new u).toIssuance = 0

variable {j : Journal}

theorem clean (ok : Applied j) : Erased (j.entries.map balance) :=
  JointMPT.clearance ((JointMPT.issue_iff ok.shape).mp ok.issuance) ok.fix
    ok.erasedOutstanding ok.erasedLocks

theorem removed_zero (ok : Applied j) (i : Item) (m : i ∈ items j.entries)
    (gone : visible i = false) : field i confidentialValue = 0 := by
  rcases i with ⟨p,x⟩
  simp only [visible,Bool.or_eq_false_iff,Bool.not_eq_false] at gone
  cases p with
  | oldHolding => rfl
  | newHolding => rfl
  | oldIssuance => exact (Bool.false_ne_true gone.1.symm).elim
  | newIssuance =>
    obtain ⟨member,tag⟩ := MPTSecretScan.membership.mp m
    exact ok.erasedCOA x member (by simpa using gone.2) tag

theorem visible_coa (ok : Applied j) (k : Issue) (sub : Bool) :
    coa k sub ((items j.entries).filter visible) = coa k sub (items j.entries) := by
  have aux (xs : List Item) (all : ∀ i ∈ xs, i ∈ items j.entries) :
      coa k sub (xs.filter visible) = coa k sub xs := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forall_mem_cons] at all
      specialize ih all.2
      unfold coa at ih ⊢
      cases b : visible i
      · rw [List.filter_cons,if_neg (by simp [b]),ih,List.map_cons,List.sum_cons]
        simp [removed_zero ok _ all.1 b]
      · rw [List.filter_cons,if_pos b,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
  exact aux _ (fun _ m => m)

theorem limits (ok : Applied j) : ∀ i ∈ observations j.entries, Legal i := by
  cases ok.path with
  | ordinary must _ => exact (InvariantMPTBalance.check_iff.mp ok.publicPass must).1
  | confidential _ _ _ _ legal => exact legal

theorem accounting (ok : Applied j) (k : Issue) :
    InvariantMPTBalance.net k (observations j.entries) +
      net k confidentialValue (items j.entries) =
      InvariantMPTBalance.read k true (observations j.entries) -
      InvariantMPTBalance.read k false (observations j.entries) := by
  cases ok.path with
  | ordinary must staticCOA =>
    rw [staticCOA,Int.add_zero]
    exact MPTPolicy.per_id (InvariantMPTBalance.check_iff.mp ok.publicPass must) k
  | confidential special success seen staticLocks legal =>
    have secret := JointMPT.confidential_iff.mp ok.secret
    rw [success] at secret
    have eq := private_effect secret special seen ok.unique legal k
    rw [staticLocks,Int.add_zero] at eq
    exact eq

theorem conserved (ok : Applied j) (k : Issue) :
    residual (after j) k = residual (before j) k := by
  have eq := accounting ok k
  rw [InvariantMPTBalance.net,coa_delta ok.coaFits] at eq
  have pre := MPTConservation.restored (clean ok) ok.unique j.frame.values k false
  have endState := MPTConservation.restored (clean ok) ok.unique j.frame.values k true
  unfold residual before after state gap
  dsimp only
  rw [pre.1,pre.2,endState.1,endState.2,visible_coa ok,visible_coa ok]
  simp only [Bool.not_true,Bool.not_false]
  unfold observations at eq
  omega

theorem preserves (ok : Applied j) (initial : Sound (before j)) : Sound (after j) := by
  have post (k : Issue) : 0 ≤ (after j).confidential k ∧ 0 ≤ residual (after j) k :=
    ⟨Int.add_nonneg (ok.privateFrame k) (coa_nonnegative ..),
     (conserved ok k).symm ▸ (initial.2 k).2⟩
  refine ⟨?_,post⟩
  intro k
  have minimum : 0 ≤ (after j).values.holders k :=
    Int.add_nonneg (ok.holdingFrame.nonnegative k) (MPTArithmetic.total_nonnegative ..)
  have maximum := MPTConservation.supply_bound (clean ok) ok.unique ok.holdingFrame
    initial.1 (limits ok) k
  have floor := post k
  refine ⟨minimum,?_,maximum⟩
  unfold residual gap at floor
  omega

theorem fits (ok : Applied j) (initial : Sound (before j)) :
    ∀ k t, InvariantMPTBalance.total k t (observations j.entries) ≤ (InvariantMPTBalance.cap : Int) := by
  intro k t
  have h : Valid (combined j.frame.values (j.entries.map balance) t) := by
    cases t
    · exact initial.1
    · exact (preserves ok initial).1
  have a := ok.holdingFrame.nonnegative k
  have b := Int.le_trans (h k).2.1 (h k).2.2
  rw [(MPTConservation.restored (clean ok) ok.unique j.frame.values k t).1] at b
  unfold observations
  omega

def Finite (j : Journal) :=
  MPTArithmetic.finite j.rules j.tx j.rc (j.entries.map balance) = some true ∧
  MPTSecretFinite.finite j.rules j.tx j.rc j.env j.entries = some true

theorem checked (ok : Applied j) (initial : Sound (before j)) : Finite j := by
  have bounds := fits ok initial
  have fit := MPTArithmetic.sufficient bounds
  exact ⟨(MPTArithmetic.equivalent fit).trans (congrArg some ok.publicPass),
    MPTSecretFinite.sufficient (MPTRows.all_bounds ok.unique bounds) ok.secret⟩

inductive Run : State → List Journal → State → Prop
  | nil (a : State) : Run a [] a
  | step {j : Journal} {rest : List Journal} {s : State}
      (ok : Applied j) (next : Run (after j) rest s) : Run (before j) (j::rest) s

theorem trace {a b : State} {log : List Journal} (run : Run a log b) (initial : Sound a) :
    Sound b ∧ (∀ k, residual b k = residual a k) ∧
    ∀ j ∈ log, Sound (before j) ∧ Sound (after j) ∧ Finite j := by
  induction run with
  | nil => simp [initial]
  | @step j _ _ ok _ ih =>
    have s := preserves ok initial
    obtain ⟨h,eq,each⟩ := ih s
    refine ⟨h,fun k => (eq k).trans (conserved ok k),?_⟩
    rw [List.forall_mem_cons]
    exact ⟨⟨initial,s,checked ok initial⟩,each⟩

end XRPL.MPTCombined
