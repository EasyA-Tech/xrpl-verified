import VaultJournal

/-! Lookup domains and corrections for an XRP fee. Keep absence distinct
    from a recorded movement of zero until the relevant normalization. -/
namespace XRPL.VaultDelta
open VaultMath VaultData VaultJournal
open FreezeLines (ID)
open MPTIndex (Issue)
open SHAMap (Key)
open TreeUpdate (sameKey)

def assetKey (c : Context) (a : Asset) (id : ID) : Key :=
  match a with
  | .xrp => c.hash (SHAHalf.accountInput id.toNat)
  | .iou iss cur => c.hash (InvariantClaw.input id iss cur)
  | .token j => MPTIndex.index c.hash j id

def shareKey (c : Context) (v : Vault) (id : ID) : Key :=
  if id == v.pseudo then c.hash (MPTIndex.issueInput v.share)
  else MPTIndex.index c.hash v.share id

def negate (x : Delta) : Delta := {x with value := -x.value}
def deltaAssets (c : Context) (s : Scan) (a : Asset) (id : ID) :=
  let obs := s.changes (assetKey c a id)
  match a with
  | .iou iss _ => if id > iss then obs.map negate else obs
  | _ => obs

def deltaShares (c : Context) (s : Scan) (v : Vault) (id : ID) :=
  s.changes (shareKey c v id)

def plus (c : Context) (x : Delta) : Delta :=
  {x with value := c.env.math.add .ambient x.value c.fee}

def normalize (x : Delta) : Option Delta := if x.value == 0 then none else some x

def recover (c : Context) (a : Asset) (id : ID) (x : Delta) : Option Delta :=
  if !native a then some x
  else if !fix34 c then
    if id != c.sender || c.nominal != id then some x else normalize (plus c x)
  else normalize (if c.paidBy == some id then plus c x else x)

def party (c : Context) (s : Scan) (a : Asset) (id : ID) :=
  (deltaAssets c s a id).bind (recover c a id)

def adjusted (c : Context) (id : ID) (x : Delta) :=
  if c.paidBy = some id then plus c x else x

variable {c : Context} {a : Asset} {id : ID} {x y : Delta} {s : Scan}

theorem self (c : Context) (v : Vault) :
    shareKey c v v.pseudo = c.hash (MPTIndex.issueInput v.share) := by simp [shareKey]

theorem other (c : Context) (v : Vault) (ne : id ≠ v.pseudo) :
    shareKey c v id = MPTIndex.index c.hash v.share id := by simp [shareKey,ne]

theorem reverse_key (c : Context) (i j cur : ID) :
    assetKey c (.iou i cur) j = assetKey c (.iou j cur) i := by
  simp [assetKey,InvariantClaw.input,InvariantPseudo.lineInput,Nat.min_comm,Nat.max_comm]

theorem orientation (c : Context) (s : Scan) (i j cur : ID) (lt : i < j) :
    deltaAssets c s (.iou i cur) j = (deltaAssets c s (.iou j cur) i).map negate := by
  have ge : ¬i > j := by simp [GT.gt,BitVec.lt_def] at *; omega
  simp only [deltaAssets,if_pos lt,if_neg ge]
  rw [reverse_key]

theorem normalize_iff :
    normalize x = some y ↔ x.value ≠ 0 ∧ x = y := by
  by_cases e : x.value = 0 <;> simp [normalize,e]

theorem modern (fix : fix34 c = true) :
    recover c .xrp id x = normalize (adjusted c id x) := by
  simp [recover,adjusted,fix,native]

theorem absent (fix : fix34 c = true) :
    recover c .xrp id x = none ↔ (adjusted c id x).value = 0 := by
  rw [modern fix]
  simp [normalize]

theorem received (fix : fix34 c = true) :
    party c s .xrp id = some y ↔
      ∃ d, deltaAssets c s .xrp id = some d ∧ (adjusted c id d).value ≠ 0 ∧
        adjusted c id d = y := by
  cases h : deltaAssets c s .xrp id <;> simp [party,h,modern fix,normalize_iff]

theorem unchanged_fee (fix : fix34 c = true) (hit : deltaAssets c s .xrp id = some x)
    (payer : c.paidBy = some id) (only : x.value = -c.fee)
    (exact : c.env.math.add .ambient x.value c.fee = x.value + c.fee) :
    party c s .xrp id = none := by
  rw [party,hit]
  apply (absent fix).mpr
  simp [adjusted,payer,plus,exact,only] at exact ⊢
  rw [exact]; omega

theorem untouched_payer (fix : fix34 c = true) (no : c.paidBy ≠ some id) :
    recover c .xrp id x = if x.value = 0 then none else some x := by
  simp [modern fix,adjusted,no,normalize]

theorem funded (r : Activation.Rules) (tx : Nat) (f : Int) (z : ResetSafety.Input)
    (h : SHAMap.Hash) (e : Env) (pool : ResetSafety.isPool z = true)
    (fix : fix34 (load r tx f z h e) = true) :
    recover (load r tx f z h e) .xrp id x = normalize x := by
  rw [modern fix]
  simp [adjusted,load,paying,pool]

theorem legacy (old : fix34 c = false) :
    recover c .xrp id x = if id = c.sender ∧ c.nominal = id then
      normalize (plus c x) else some x := by
  by_cases eq : id = c.sender <;> by_cases p : c.nominal = id <;>
    simp [recover,native,old,eq,p] <;> simp_all

theorem nonnative (other : native a = false) :
    party c s a id = deltaAssets c s a id := by
  cases h : deltaAssets c s a id <;> simp [party,h,recover,other]

theorem fee_no_credit (c : Context) (s : Scan) (a : Asset) (id : ID)
    (h : deltaAssets c s a id = none) : party c s a id = none := by simp [party,h]

theorem corrected (fix : fix34 c = true) (pay : c.paidBy = some id)
    (hit : deltaAssets c s .xrp id = some x)
    (math : c.env.math.add .ambient x.value c.fee = x.value + c.fee) :
    party c s .xrp id = some y ↔
      x.value + c.fee ≠ 0 ∧ y.value = x.value + c.fee ∧ y.scale = x.scale := by
  rw [received fix]
  simp [hit,adjusted,pay,plus,math,Delta.mk.injEq]
  cases y
  simp [eq_comm]

end XRPL.VaultDelta
