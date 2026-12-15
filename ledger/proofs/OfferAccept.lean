import OfferAdmission

/-! Issuer, authorization and freeze checks on the asset an offer accepts. -/
namespace XRPL.OfferAccept
open OfferCreate
open Activation (Rules Active enabled enabled_iff)
open AmendmentTable (fixCleanup3_4_0 fixCleanup3_5_0)
open CommonFlight (first first_iff)
open CommonStages (ite_eq_iff)

variable {r : Rules} {retry : Bool} {account issuer currency seq : Nat}
    {asset : Asset} {a : Accept}

def LineRequired (r : Rules) (a : Accept) : Prop :=
  a.requireAuth = true ∨ (Active r fixCleanup3_4_0.id ∧ a.disallowIncoming = true)

def Rights (r : Rules) (account issuer : Nat) (a : Accept) : Prop :=
  (LineRequired r a → a.line = true) ∧
  (a.requireAuth = true → (if account > issuer then a.lowAuth else a.highAuth) = true) ∧
  (Active r fixCleanup3_5_0.id → a.amm = true → a.lp = 0) ∧
  (a.line = true → a.lowDeep = false ∧ a.highDeep = false)

theorem retry_zero {n : Int} : retryCode retry n = 0 ↔ n = 0 := by
  cases retry <;> simp [retryCode,ite_eq_iff]
  by_cases eq : n = 0 <;> simp [eq]

theorem remap (n : Int) : retryCode true n =
    if n = 135 then -94 else if n = 134 then -95 else n := by simp [retryCode]

theorem line_iff : first (iouTests r retry account issuer a) = 0 ↔ Rights r account issuer a := by
  simp only [iouTests,CommonFlight.first_cons]
  by_cases h : issuer < account <;>
    simp [Rights,LineRequired,retry_zero,enabled_iff,not_and,or_imp,h,first,
      and_assoc,and_comm,and_left_comm]
  all_goals
    by_cases old : Active r fixCleanup3_4_0.id <;> by_cases newest : Active r fixCleanup3_5_0.id <;>
      simp [old,newest,and_assoc,and_comm,and_left_comm]

theorem issuer_missing (absent : a.issuerExists = false) :
    accept r retry account asset a = if retry then -96 else 133 := by simp [accept,absent]

theorem own (present : a.issuerExists = true) :
    accept r retry asset.issuer asset a = 0 := by simp [accept,present]

theorem iou_iff : accept r retry account (.issue currency issuer) a = 0 ↔
    a.issuerExists = true ∧ (issuer ≠ account → Rights r account issuer a) := by
  cases retry <;> by_cases self : issuer = account <;>
    simp [accept,Asset.issuer,self,ite_eq_iff,line_iff]

theorem mpt_iff : accept r retry account (.mpt seq issuer) a = 0 ↔
    a.issuerExists = true ∧ (issuer ≠ account → a.mptAuth = 0 ∧ a.mptFrozen = 0) := by
  cases retry <;> by_cases self : issuer = account <;>
    simp [accept,Asset.issuer,self,ite_eq_iff,first_iff]

theorem retry_success :
    accept r true account asset a = 0 ↔ accept r false account asset a = 0 := by
  cases asset <;> simp [iou_iff,mpt_iff]

theorem retry_claim {x : Packet} {f : Facts} :
    claim r x {f with retry := true} = 0 ↔ claim r x {f with retry := false} = 0 := by
  simp [OfferAdmission.claim_iff,OfferAdmission.Ready,retry_success,domainCheck]

theorem no_line (found : a.issuerExists = true) (other : issuer ≠ account)
    (need : LineRequired r a) (absent : a.line = false) :
    accept r retry account (.issue currency issuer) a = if retry then -94 else 135 := by
  cases retry <;> cases hh : enabled r fixCleanup3_4_0.id <;>
    cases hd : a.disallowIncoming <;>
    simp [LineRequired,← enabled_iff,hh,hd,accept,Asset.issuer,found,other,iouTests,first,
      absent,retryCode] at need ⊢ <;> simp [need,retryCode]

theorem unauthorized (found : a.issuerExists = true) (other : issuer ≠ account)
    (need : a.requireAuth = true) (existsLine : a.line = true)
    (denied : (if issuer < account then a.lowAuth else a.highAuth) = false) :
    accept r retry account (.issue currency issuer) a = if retry then -95 else 134 := by
  cases retry <;> simp [accept,Asset.issuer,found,other,iouTests,first,existsLine,need,
    denied,retryCode]

theorem deep (ok : accept r retry account (.issue currency issuer) a = 0)
    (other : issuer ≠ account) (existsLine : a.line = true) :
    a.lowDeep = false ∧ a.highDeep = false :=
  ((iou_iff.mp ok).2 other).2.2.2 existsLine

theorem mpt_auth_first (found : a.issuerExists = true) (other : issuer ≠ account)
    (denied : a.mptAuth ≠ 0) :
    accept r retry account (.mpt seq issuer) a = a.mptAuth := by
  simp [accept,Asset.issuer,found,other,first,denied]

structure PoolAsset where
  asset : Asset
  issuerExists : Bool
  weakAuth : Int
  deriving DecidableEq, Repr

structure Pool where
  lp : Asset
  left : PoolAsset
  right : PoolAsset
  deriving DecidableEq, Repr

def authorize (p : PoolAsset) : Int :=
  if !p.asset.native && !p.asset.token && !p.issuerExists then 133 else p.weakAuth

/-- Called with an AMM issuer. The referenced pool and both weak-authorization
    results describe reads in the same view. -/
def lpCode (issue : Asset) (pool : Option Pool) : Int :=
  match pool with
  | none => 144
  | some p =>
    if issue.same p.lp then first [authorize p.left, authorize p.right] else 0

def Allowed (p : PoolAsset) :=
  (p.asset.native = false → p.asset.token = false → p.issuerExists = true) ∧ p.weakAuth = 0

theorem authorize_iff {p : PoolAsset} : authorize p = 0 ↔ Allowed p := by
  simp [authorize,Allowed,ite_eq_iff,not_and]

theorem lp_iff {pool : Option Pool} : lpCode asset pool = 0 ↔
    ∃ p, pool = some p ∧ (asset.same p.lp = true → Allowed p.left ∧ Allowed p.right) := by
  cases pool with
  | none => simp [lpCode]
  | some p =>
    cases eq : asset.same p.lp <;> simp [lpCode,eq,first_iff,authorize_iff]

theorem pool_authorized {pool : Option Pool} (other : issuer ≠ account)
    (active : Active r fixCleanup3_5_0.id) (amm : a.amm = true)
    (h : accept r retry account (.issue currency issuer)
      {a with lp := lpCode (.issue currency issuer) pool} = 0) :
    ∃ p, pool = some p ∧ (Asset.same (.issue currency issuer) p.lp = true →
      Allowed p.left ∧ Allowed p.right) :=
  lp_iff.mp (((iou_iff.mp h).2 other).2.2.1 active amm)


end XRPL.OfferAccept
