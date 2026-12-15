import InvariantClaw

/-! Clawback-specific preflight and preclaim gates. Broad transaction
    checks and the implementation of directSendNoFee are separate. -/
namespace XRPL.ClawRequest
open InvariantClaw
open SHAMap (Key)
open Activation (Rules enabled)
open ClawAmount (Decimal signum units)

def v1 (r : Rules) := enabled r AmendmentTable.featureMPTokensV1.id
def vault (r : Rules) := enabled r AmendmentTable.featureSingleAssetVault.id
def allowMask : BitVec 32 := 0x80000000
def noFreezeMask : BitVec 32 := 0x00200000
def mptMask : BitVec 32 := 0x00000040
def maximum : Nat := 0x7fffffffffffffff

def preflight (r : Rules) (env : Env) : Int :=
  match env.asset with
  | .iou h c q =>
    if env.holder.isSome then -299
    else if env.issuer = h ∨ c = 0 ∨ signum q ≤ 0 then -298
    else 0
  | .mpt _ neg n =>
    if !v1 r then -273
    else match env.holder with
      | none => -299
      | some h =>
        if env.issuer = h then -299
        else if n.toNat > maximum ∨ neg = true ∨ n = 0 then -298
        else 0

structure Root where
  flags : BitVec 32 := 0
  amm : Bool := false
  broker : Bool := false
  isVault : Bool := false

def pseudo (a : Root) := a.amm || a.broker || a.isVault

structure Issuance where
  flags : BitVec 32
  issuer : Account

structure View where
  root : Account → Option Root := fun _ => none
  issuance : Key → Option Issuance := fun _ => none
  tokenExists : Key → Bool := fun _ => false
  tokenAmount : Key → Option (BitVec 64) := fun _ => none
  hook : Account → ID → Int → Int := fun _ _ value => value

def issuanceKey (env : Env) (id : ID) :=
  env.hash (TxMap.bytes (InvariantPseudo.issuanceInput id.toNat))

def tokenKey (env : Env) (id : ID) (holder : Account) :=
  env.hash ([0,116] ++ List.ofFn (issuanceKey env id) ++ (RootCodec.word 20 holder.toNat).toList)

def tokenHolds (r : Rules) (env : Env) (v : View) (id : ID) (h : Account) : Int :=
  let bal := ((v.tokenAmount (tokenKey env id h)).getD 0).toNat
  if mode r then v.hook h id bal else bal

def setFlag (flags mask : BitVec 32) := flags &&& mask == mask

def lineClaim (env : Env) (issuer : Root) (h : Account) (c : Currency) : Int :=
  if !setFlag issuer.flags allowMask || setFlag issuer.flags noFreezeMask then 139
  else match env.readLine (key env h c) with
    | none => 135
    | some b =>
      if signum b > 0 ∧ env.issuer < h then 139
      else if signum b < 0 ∧ env.issuer > h then 139
      else if signum (accountHolds env h c) ≤ 0 then 159
      else 0

def tokenClaim (r : Rules) (env : Env) (v : View) (id : ID) (h : Account) : Int :=
  match v.issuance (issuanceKey env id) with
  | none => 160
  | some issue =>
    if !setFlag issue.flags mptMask then 139
    else if issue.issuer ≠ env.issuer then 139
    else if !v.tokenExists (tokenKey env id h) then 160
    else if tokenHolds r env v id h ≤ 0 then 159
    else 0

def owner (env : Env) : Option Account :=
  match env.asset with
  | .iou h .. => some h
  | .mpt .. => env.holder

/-- The only extra outcome, none, represents a missing sfHolder on the
    MPT branch. This is screened out by successful preflight. -/
def preclaim (r : Rules) (env : Env) (v : View) : Option Int := do
  let h ← owner env
  match v.root env.issuer, v.root h with
  | some issuer,some holder =>
    if vault r && pseudo holder then some 196
    else if holder.amm then some 168
    else match env.asset with
      | .iou _ c _ => some (lineClaim env issuer h c)
      | .mpt id .. => some (tokenClaim r env v id h)
  | _,_ => some (-96)

def result (r : Rules) (env : Env) (v : View) : Option Int :=
  if preflight r env = 0 then preclaim r env v else some (preflight r env)

variable {r : Rules} {env : Env} {v : View} {id : ID} {h : Account}
  {c : Currency} {q : Decimal} {n : BitVec 64} {neg : Bool} {issuer : Root}

theorem condition (p : Prop) [Decidable p] (a b : Int) :
    (if p then a else b) = 0 ↔ (p ∧ a = 0) ∨ (¬p ∧ b = 0) := by
  by_cases yes : p <;> simp [yes]

theorem line_preflight (kind : env.asset = .iou h c q) :
    preflight r env = 0 ↔
    env.holder = none ∧ env.issuer ≠ h ∧ c ≠ 0 ∧ 0 < units q := by
  cases holder : env.holder <;>
    simp [preflight,kind,holder,(ClawAmount.sign_exact _).2,and_assoc]

theorem token_preflight (kind : env.asset = .mpt id neg n) :
    preflight r env = 0 ↔ v1 r = true ∧
      ∃ holder, env.holder = some holder ∧ env.issuer ≠ holder ∧ n.toNat ≤ maximum ∧
        neg = false ∧ n ≠ 0 := by
  cases holder : env.holder <;> simp [preflight,kind,holder,and_assoc,condition]

theorem owner_present (ok : preflight r env = 0) :
    ∃ h, owner env = some h ∧ env.issuer ≠ h := by
  cases kind : env.asset with
  | iou h c q => exact ⟨h,by simp [owner,kind],((line_preflight kind).mp ok).2.1⟩
  | mpt id neg n =>
    obtain ⟨_,h,yes,distinct,_⟩ := (token_preflight kind).mp ok
    exact ⟨h,by simp [owner,kind,yes],distinct⟩

theorem token_claim_iff : tokenClaim r env v id h = 0 ↔
    ∃ i, v.issuance (issuanceKey env id) = some i ∧ setFlag i.flags mptMask = true ∧
      i.issuer = env.issuer ∧ v.tokenExists (tokenKey env id h) = true ∧
      0 < tokenHolds r env v id h := by
  cases issue : v.issuance (issuanceKey env id) <;> simp [tokenClaim,issue,condition]

theorem line_claim_iff : lineClaim env issuer h c = 0 ↔
    setFlag issuer.flags allowMask = true ∧ setFlag issuer.flags noFreezeMask = false ∧
      ∃ b, env.readLine (key env h c) = some b ∧
      (0 < units b → h ≤ env.issuer) ∧ (units b < 0 → env.issuer ≤ h) ∧
      0 < units (accountHolds env h c) := by
  cases bal : env.readLine (key env h c) with
  | none => simp [lineClaim,condition,bal]
  | some b =>
    simp [lineClaim,condition,bal,(ClawAmount.sign_exact b).1,(ClawAmount.sign_exact b).2,
      (ClawAmount.sign_exact (accountHolds env h c)).2,and_assoc]

def Branch (r : Rules) (env : Env) (v : View) (issuer : Root) (h : Account) : Prop :=
  match env.asset with
  | .iou _ c _ => lineClaim env issuer h c = 0
  | .mpt id .. => tokenClaim r env v id h = 0

theorem preclaim_iff (who : owner env = some h) : preclaim r env v = some 0 ↔
    ∃ i a, v.root env.issuer = some i ∧ v.root h = some a ∧
    (vault r = true → pseudo a = false) ∧ a.amm = false ∧ Branch r env v i h := by
  cases primary : v.root env.issuer with
  | none => simp [preclaim,who,primary]
  | some i =>
    cases secondary : v.root h with
    | none => simp [preclaim,who,primary,secondary]
    | some a =>
      cases kind : env.asset <;> cases vr : vault r <;> cases p : pseudo a <;> cases am : a.amm <;>
        simp [preclaim,who,primary,secondary,Branch,kind,vr,p,am]

theorem result_iff : result r env v = some 0 ↔
    preflight r env = 0 ∧ ∃ h i a, owner env = some h ∧ env.issuer ≠ h ∧
    v.root env.issuer = some i ∧ v.root h = some a ∧
    (vault r = true → pseudo a = false) ∧ a.amm = false ∧ Branch r env v i h := by
  by_cases flight : preflight r env = 0
  · obtain ⟨h,who,ne⟩ := owner_present flight
    rw [result,if_pos flight,preclaim_iff who]
    simp [who,ne,flight]
  simp [result,flight]

theorem total (r : Rules) (env : Env) (v : View) : ∃ rc, result r env v = some rc := by
  by_cases flight : preflight r env = 0
  · obtain ⟨h,who,_⟩ := owner_present flight
    cases src : v.root env.issuer <;> cases dst : v.root h <;>
      simp [result,flight,preclaim,who,src,dst]
    split
    · exact ⟨_,rfl⟩
    split
    · exact ⟨_,rfl⟩
    cases env.asset <;> exact ⟨_,rfl⟩
  exact ⟨_,by rw [result,if_neg flight]⟩

theorem pseudo_priority (who : owner env = some h) {a : Root}
    (src : v.root env.issuer = some issuer) (dest : v.root h = some a)
    (pool : a.amm = true) :
    preclaim r env v = some (if vault r then 196 else 168) := by
  cases bit : vault r <;> simp [preclaim,who,src,dest,pseudo,pool,bit]

theorem line_authority (kind : env.asset = .iou h c q) (ok : result r env v = some 0) :
    env.holder = none ∧ env.issuer ≠ h ∧ c ≠ 0 ∧ 0 < units q ∧
    0 < units (accountHolds env h c) ∧
    ∃ i, v.root env.issuer = some i ∧ setFlag i.flags allowMask = true ∧
      setFlag i.flags noFreezeMask = false ∧ ∃ b, env.readLine (key env h c) = some b ∧
        0 ≤ units (orient h env.issuer b) := by
  obtain ⟨flight,a,i,holder,who,ne,src,_,_,_,branch⟩ := result_iff.mp ok
  simp [owner,kind] at who
  subst a
  obtain ⟨absent,distinct,currency,positive⟩ := (line_preflight kind).mp flight
  rw [Branch,kind] at branch
  obtain ⟨allow,freeze,b,found,low,high,spendable⟩ := line_claim_iff.mp branch
  refine ⟨absent,distinct,currency,positive,spendable,i,src,allow,freeze,b,found,?_⟩
  rw [orient_units]
  simp only [BitVec.lt_def,BitVec.le_def,GT.gt,Ne,BitVec.toNat_eq] at distinct low high ⊢
  split <;> omega

theorem token_authority (kind : env.asset = .mpt id neg n) (ok : result r env v = some 0) :
    v1 r = true ∧ n.toNat ≤ maximum ∧ neg = false ∧ n ≠ 0 ∧
      ∃ h i, env.holder = some h ∧ env.issuer ≠ h ∧
        v.issuance (issuanceKey env id) = some i ∧ setFlag i.flags mptMask = true ∧
        i.issuer = env.issuer ∧ v.tokenExists (tokenKey env id h) = true ∧
        0 < tokenHolds r env v id h := by
  obtain ⟨flight,h,issuer,holder,who,ne,_,_,_,_,branch⟩ := result_iff.mp ok
  simp [owner,kind] at who
  obtain ⟨enabled,a,ha,_,limit,sgn,pos⟩ := (token_preflight kind).mp flight
  rw [Branch,kind] at branch
  obtain ⟨i,found,allowed,matchIssuer,existsAt,spendable⟩ := token_claim_iff.mp branch
  exact ⟨enabled,limit,sgn,pos,h,i,who,ne,found,allowed,matchIssuer,existsAt,spendable⟩

theorem token_debit {rs : List Row} (kind : env.asset = .mpt id neg n)
    (policy : result r env v = some 0) (size : rs.length < 2^32)
    (onBit : mode r = true) (yes : check r clawback 0 env rs = true)
    (active : ¬ Untouched rs) (stable : Stable mpt rs)
    (raw : ∀ b ∈ priorRows mpt rs, ∀ a, env.holder = some a →
      tokenHolds r env v id a = b.2.2.oldToken.balance.toNat) :
    ∃ b h, priorRows mpt rs = [b] ∧ env.holder = some h ∧
      b.2.2.newToken.balance < b.2.2.oldToken.balance ∧
      (b.2.2.newToken.balance.toNat : Int) + min (tokenHolds r env v id h) (n.toNat : Int) =
        (b.2.2.oldToken.balance.toNat : Int) := by
  obtain ⟨_,_,_,_,holder,_,who,_,_,_,_,_,positive⟩ := token_authority kind policy
  obtain ⟨_,_,_,a,b,field,one,_,_,_,_,_,_,_,debit,_,strict⟩ :=
    token_effect size onBit yes active kind stable
  have same := Option.some.inj (field.symm.trans who)
  subst a
  have eq := raw b (by simp [one]) holder who
  rw [eq] at positive
  have nz : b.2.2.oldToken.balance ≠ 0 := by
    intro zero; simp [zero] at positive
  refine ⟨b,holder,one,who,strict.mpr nz,?_⟩
  rw [eq]
  omega

end XRPL.ClawRequest
