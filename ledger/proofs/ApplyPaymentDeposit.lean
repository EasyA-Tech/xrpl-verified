import ApplyPaymentNative
import ApplyPaymentCleanup
import ApplyPaymentPassed

/-! Deposit preauthorization runs expiration cleanup before the flag,
    self-payment and account-grant tests. The XRP caller may skip it. -/
namespace XRPL.ApplyPaymentDeposit
open ApplyPayment
open ApplyPaymentCleanup (Item stale zero cleanup)
open CredentialPolicy (Id IDs Time)
open Activation (Rules)
open CredActions (Row)
open DomainCredentials (Credential ordered)
open ApplyPaymentNative (Permission CanPay)

structure Book where
  now : Time
  read : Id → Option Row
  erase : Id → CredActions.Facts
  restricted : Bool
  account : Bool
  authorized : List Credential → Bool

def item (b : Book) (id : Id) : Item := ⟨id,b.read id,b.erase id⟩
def list (b : Book) (ids : IDs) := (ids.getD []).map (item b)

def pair (u : Row) : Credential :=
  (⟨u.issuer % (2^160),Nat.mod_lt _ (by decide)⟩,
    u.kind.map fun b => ⟨b % 256,Nat.mod_lt _ (by decide)⟩)

def rows (b : Book) (ids : List Id) := ids.filterMap b.read
def keys (b : Book) (ids : List Id) := (rows b ids).map pair

def present (r : Rules) (b : Book) (id : Id) :=
  !zero r (item b id) && (b.read id).isSome

def approved (r : Rules) (b : Book) (ids : List Id) : Int :=
  if !(ids.all (present r b)) then -192 else
  if (keys b ids).Nodup then
    if b.authorized (ordered (keys b ids)) then 0 else 139
  else -192

def check (r : Rules) (x : Packet) (b : Book) (ids : IDs) : Int :=
  if b.restricted && x.account != x.destination && !b.account then
    match ids with
    | none => 139
    | some inputs => approved r b inputs
  else 0

def verify (r : Rules) (x : Packet) (b : Book) (ids : IDs) : Int :=
  let z := cleanup r b.now (list b ids)
  if z ≠ 0 then z else check r x b ids

def observe (r : Rules) (x : Packet) (b : Book) (ids : IDs) (f : Facts) :=
  {f with preauth := verify r x b ids}

def Grant (r : Rules) (b : Book) (items : List Id) :=
  (∀ i ∈ items, zero r (item b i) = false ∧ (b.read i).isSome = true) ∧
  (keys b items).Nodup ∧ b.authorized (ordered (keys b items)) = true

def Allowed (r : Rules) (x : Packet) (b : Book) (ids : IDs) :=
  b.restricted = false ∨ x.account = x.destination ∨ b.account = true ∨
    ∃ items, ids = some items ∧ Grant r b items

def Live (r : Rules) (b : Book) (ids : IDs) :=
  ∀ i ∈ ids.getD [], zero r (item b i) = false ∧
    ∀ row, b.read i = some row → CredentialPolicy.expired b.now (CredActions.asPolicy row) = false

variable {r : Rules} {x : Packet} {b : Book} {ids : IDs} {items : List Id}
    {f : Facts} {p : Prefix} {s d : Account}

theorem projection {u : Row} (i : u.issuer < 2^160) (t : ∀ v ∈ u.kind, v < 256) :
    (pair u).1.val = u.issuer ∧ (pair u).2.map Fin.val = u.kind := by
  refine ⟨Nat.mod_eq_of_lt i,?_⟩
  simp only [pair,List.map_map]
  exact List.map_congr_left (fun n h => Nat.mod_eq_of_lt (t n h)) |>.trans (List.map_id _)

theorem granted : approved r b items = 0 ↔ Grant r b items := by
  simp [approved,Grant,present,Option.isSome_iff_ne_none,CommonStages.ite_eq_iff]

theorem missing (bad : ∃ i ∈ items, b.read i = none) : approved r b items = -192 := by
  have no : items.all (present r b) = false := by
    obtain ⟨i,h,abs⟩ := bad
    rw [List.all_eq_false]
    exact ⟨i,h,by simp [present,abs]⟩
  simp [approved,no]

theorem repeated (dup : ¬(keys b items).Nodup) : approved r b items = -192 := by
  simp [approved,dup]

theorem allowed : check r x b ids = 0 ↔ Allowed r x b ids := by
  by_cases same : x.account = x.destination
  · simp [check,Allowed,same]
  cases res : b.restricted <;> cases grant : b.account <;> cases ids <;>
    simp [check,Allowed,res,same,grant,granted]

theorem fresh : cleanup r b.now (list b ids) = 0 ↔ Live r b ids := by
  rw [ApplyPaymentCleanup.clean,ApplyPaymentCleanup.done]
  simp only [list,List.forall_mem_map,List.any_map,List.any_eq_false,Live]
  constructor
  · rintro ⟨h,g⟩ i hit
    refine ⟨(ApplyPaymentCleanup.stop.mp (h i hit)).1,?_⟩
    intro row eq
    have k := g i hit
    simpa [Function.comp_def,item,stale,eq] using k
  intro h
  have dry (i : Id) (m : i ∈ ids.getD []) : stale b.now (item b i) = false := by
    cases e : b.read i with
    | none => simp [stale,item,e]
    | some row => simp [stale,item,e,(h i m).2 row e]
  exact ⟨fun i m => ApplyPaymentCleanup.stop.mpr ⟨(h i m).1,by simp [dry i m]⟩,fun i m => by simp [dry i m]⟩

theorem authorized : verify r x b ids = 0 ↔ Live r b ids ∧ Allowed r x b ids := by
  simp [verify,CommonStages.ite_eq_iff,fresh,allowed]

theorem expires (ok : ApplyPaymentCleanup.Normal r b.now (list b ids))
    (found : ∃ i ∈ list b ids, stale b.now i = true) : verify r x b ids = 148 := by
  simp [verify,(ApplyPaymentCleanup.deposit ok).mpr found]

theorem direct_access :
    Permission x (observe r x b ids f) d ↔
      (drops x ≤ f.base ∧ d.balance ≤ f.base) ∨ Live r b ids ∧ Allowed r x b ids := by
  simp [Permission,observe,authorized]

theorem checked (src : p.src = some s) (dst : p.dst = some d) :
    (direct x (observe r x b ids f) p).code = 0 ↔
      ApplyPaymentNative.Funded x f ∧ d.pseudo = false ∧
      ((drops x ≤ f.base ∧ d.balance ≤ f.base) ∨ Live r b ids ∧ Allowed r x b ids) := by
  simp only [direct,src,dst,ApplyPaymentNative.success,CanPay,direct_access]
  rfl

theorem skip (src : p.src = some s) (dst : p.dst = some d)
    (small : drops x ≤ f.base) (low : d.balance ≤ f.base) :
    (direct x (observe r x b ids f) p).checked = false := by
  rw [Bool.eq_false_iff]
  simp [direct,src,dst,ApplyPaymentNative.checks,ApplyPayment.guard,observe,
    Int.not_lt.mpr small,Int.not_lt.mpr low]

end XRPL.ApplyPaymentDeposit
