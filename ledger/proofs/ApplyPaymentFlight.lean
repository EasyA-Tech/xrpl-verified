import ApplyPaymentRoute
import CredentialPolicy
import PaymentBranch
import RouteBuild

/-! Ordered type-specific payment preflight on decoded amounts and paths. -/
namespace XRPL.ApplyPaymentFlight
open ApplyPayment
open Activation (Rules enabled Active)
open AmendmentTable
open CredentialPolicy (IDs)
open OfferCreate (Asset Amount)
open CommonFlight (first first_iff)
open FlowInterface (Element)

def extra (r : Rules) (x : Packet) (ids : IDs) :=
  Activation.paymentExtra r ids.isSome x.domain.isSome
def mask (r : Rules) (x : Packet) :=
  (Activation.paymentMask r x.amount.asset.token).toNat
def second (r : Rules) := enabled r featureMPTokensV2.id

def defined (a : Element) := a.account.isSome || a.asset.isSome || a.issuer.isSome
def canonical (x : Packet) := (x.paths.getD []).all (fun path => path.all defined)

def bad (r : Rules) (a : Asset) : Bool :=
  if second r then a.bad else
  match a with
  | .issue .. => a.bad
  | .mpt .. => false

def suitable (x : Packet) (m : Amount) : Bool :=
  partialAllowed x && m.legal && m.positive && m.asset.same x.amount.asset &&
    PaymentBranch.less x.amount m == some false

def eligibility (r : Rules) (x : Packet) : Int :=
  if !sponsor x then 0 else
  if !enabled r featureSponsor.id then -273 else
  if !defaultAllowed x || partialAllowed x || limitQuality x then -276 else
  if x.sendMax.isSome || x.paths.isSome then -277 else
  if !x.amount.asset.native then -298 else 0

def compatible (r : Rules) (x : Packet) :=
  second r || (if x.amount.asset.token then x.amount.asset.same (maxSource x).asset
    else !(maxSource x).asset.token)

def xrp (x : Packet) := (maxSource x).asset.native && x.amount.asset.native
def plain (r : Rules) (x : Packet) := xrp x || (!second r && x.amount.asset.token)

def checks (r : Rules) (x : Packet) (ids : IDs) : List Int :=
  let a := x.amount
  let m := maxSource x
  [if a.asset.token && !enabled r featureMPTokensV1.id then -273 else 0,
   eligibility r x,
   if !second r && a.asset.token && x.paths.isSome then -299 else 0,
   if enabled r fixCleanup3_2_0.id && x.domain == some 0 then -299 else 0,
   if !compatible r x then -299 else 0,
   if !a.legal || !m.legal then -298 else 0,
   if x.destination = 0 then -278 else 0,
   if x.sendMax.isSome && !m.positive then -298 else 0,
   if !a.positive then -298 else 0,
   if bad r m.asset || bad r a.asset then -297 else 0,
   if x.account == x.destination && RippleCalculate.same m.asset a.asset && x.paths.isNone
     then -275 else 0,
   if xrp x && x.sendMax.isSome then -287 else 0,
   if plain r x && x.paths.isSome then -284 else 0,
   if xrp x && partialAllowed x then -285 else 0,
   if plain r x && limitQuality x then -288 else 0,
   if plain r x && !defaultAllowed x then -286 else 0,
   if !x.deliverMin.all (suitable x) then -298 else 0,
   if enabled r fixCleanup3_5_0.id && x.paths.isSome && !canonical x then -291 else 0,
   CredentialPolicy.fields (enabled r fixCleanup3_4_0.id) ids]

def flight (r : Rules) (x : Packet) (ids : IDs) := first (checks r x ids)

variable {x : Packet} {r : Rules} {ids : IDs} {a : Element} {p : List Element}

theorem extras :
    Activation.dispatch r 0 (extra r x ids) = .proceed ↔
    (ids.isSome = true → Active r featureCredentials.id) ∧
    (x.domain.isSome = true → Active r featurePermissionedDEX.id) := by
  rw [Activation.payment_dispatch,extra,Activation.payment_extra_iff]

theorem masked (r : Rules) (x : Packet) :
    mask r x = if x.amount.asset.token && !second r then 0x3ffdffff else 0x3ff0ffff := by
  cases h : x.amount.asset.token <;> cases e : enabled r featureMPTokensV2.id <;>
    simp only [mask,Activation.paymentMask,h,e,second] <;> rfl

theorem empty : defined a = false ↔ a = ⟨none,none,none⟩ := by
  cases a
  simp [defined,and_assoc]

theorem paths : canonical x = true ↔ ∀ path ∈ x.paths.getD [],
    ∀ item ∈ path, item ≠ ⟨none,none,none⟩ := by
  simp only [canonical,List.all_eq_true,Ne,← empty,Bool.not_eq_false]

theorem legal {afterMpt : Bool} (h : RouteBuild.legal afterMpt a = true) :
    defined a = true := by
  cases a with
  | mk account asset issuer =>
    cases account <;> cases asset <;> cases issuer <;> simp_all [RouteBuild.legal,defined]

theorem stronger {afterMpt : Bool} (ok : RouteBuild.valid afterMpt p = true) :
    p.all defined = true := by
  induction p generalizing afterMpt with
  | nil => rfl
  | cons item tail ih =>
    rw [RouteBuild.valid,Bool.and_eq_true] at ok
    simp [legal ok.1,ih ok.2]

theorem eligible (yes : sponsor x = true) :
    eligibility r x = 0 ↔ Active r featureSponsor.id ∧
    defaultAllowed x = true ∧ partialAllowed x = false ∧ limitQuality x = false ∧
    x.sendMax = none ∧ x.paths = none ∧ x.amount.asset.native = true := by
  simp [eligibility,yes,CommonStages.ite_eq_iff,Activation.enabled_iff,and_assoc]

theorem ordered : flight r x ids = 0 ↔ ∀ y ∈ checks r x ids, y = 0 := first_iff _

theorem failure {before after : List Int} {bad : Int}
    (split : checks r x ids = before ++ bad :: after)
    (earlier : ∀ i ∈ before, i = 0) (err : bad ≠ 0) : flight r x ids = bad := by
  rw [flight,split]
  exact CommonFlight.first_failure before after bad err earlier

theorem first_gate (ok : flight r x ids = 0) :
    (x.amount.asset.token = true → Active r featureMPTokensV1.id) ∧ eligibility r x = 0 := by
  have a := ordered.mp ok _ List.mem_cons_self
  have b := ordered.mp ok _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨?_,b⟩
  intro tok
  change (if x.amount.asset.token && !enabled r featureMPTokensV1.id then (-273:Int) else 0) = 0 at a
  simp [tok,CommonStages.ite_eq_iff,Activation.enabled_iff] at a
  exact a

theorem creation (ok : flight r x ids = 0) (yes : sponsor x = true) :
    Active r featureSponsor.id ∧ route r x = .native ∧ partialAllowed x = false ∧
    defaultAllowed x = true ∧ limitQuality x = false := by
  obtain ⟨active,yes',part,limit,no,empty',dest⟩ := (eligible yes).mp (first_gate ok).2
  exact ⟨active,ApplyPaymentRoute.native.mpr ⟨dest,empty',no⟩,part,yes',limit⟩

def maxSpend (x : Packet) : Int :=
  let amount := x.sendMax.getD x.amount
  if amount.asset.native then
    if amount.negative then -Int.ofNat amount.mantissa else Int.ofNat amount.mantissa
  else 0

theorem direct_spend (h : route r x = .native) : maxSpend x = drops x := by
  obtain ⟨native,_,m⟩ := ApplyPaymentRoute.native.mp h
  simp [maxSpend,m,native,drops]

end XRPL.ApplyPaymentFlight
