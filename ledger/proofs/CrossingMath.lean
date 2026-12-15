import CrossingRound

/-! Refine the crossing callbacks to observed Number operations, constructor
    results and subtraction. The scaled path here is for nonnegative inputs
    paired with IOU-shaped rates, so homogeneous all-integral fast paths do
    not apply. -/
namespace XRPL.CrossingMath
open Crossing
open CrossingRound
open OfferCreate (Amount Asset Packet)
open OfferRate (Raw)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)

inductive Op
  | gross
  | net
  | sell
  | buy
  deriving DecidableEq, Repr

def divide (op : Op) : Bool := op == .net || op == .sell
def up (op : Op) : Bool := op != .sell
def strict (op : Op) : Bool := op == .sell

def directed (r : Rules) (op : Op) (a target : Asset) : Bool :=
  (a.token || target.token) &&
    (enabled r featureMPTokensV2.id || (divide op && enabled r fixCleanup3_5_0.id))

def noIssue := Asset.issue 1 1

def normalize : Nat → Raw → Raw
  | 0,x => x
  | n+1,x => if x.m < 10^15 then normalize n ⟨x.m*10,x.e-1⟩ else x

def raw (a : Amount) : Raw :=
  if a.asset.native || a.asset.token then normalize 15 ⟨a.mantissa,a.exponent⟩
  else ⟨a.mantissa,a.exponent⟩

def transfer (rate : Nat) := normalize 15 ⟨rate,-9⟩

def least (asset : Asset) : Amount :=
  if asset.native || asset.token then ⟨asset,1,false,0⟩
  else ⟨asset,10^15,false,-96⟩

def snap (op : Op) (asset : Asset) (z : Calc Amount) : Calc Amount :=
  match z with
  | .ok a => .ok (if up op && a.mantissa == 0 then least asset else a)
  | .overflow => .overflow
  | .exception => .exception

structure Ops where
  env : OfferRate.Arithmetic
  minus : Amount → Amount → Option Amount
  number : Op → Amount → Raw → Asset → Calc Amount
  make : Bool → Asset → Raw → Calc Amount

def legacy (op : Op) (a : Amount) (rate : Raw) (target : Asset) : Option Raw :=
  let result := if divide op then quotient (raw a) rate (up op)
    else product (raw a) rate (up op)
  result.map fun v => if up op then canonical target v else v

def operate (r : Rules) (o : Ops) (op : Op) (a : Amount) (rate : Raw) (target : Asset) :
    Calc Amount :=
  if divide op && rate.m == 0 then .exception else
  if a.mantissa = 0 ∨ rate.m = 0 then .ok (clear (castAsset a target)) else
  let z := if directed r op a.asset target then o.number op a rate target
    else match legacy op a rate target with
      | none => .overflow
      | some out => o.make (strict op) target out
  snap op target z

def toOption {α : Type} : Calc α → Option α
  | .ok v => some v
  | _ => none

def asAmount (raw : Raw) : Amount := ⟨noIssue,raw.m,false,raw.e⟩
def native (m : Nat) : Amount := ⟨.issue 0 0,m,false,0⟩

def compose (r : Rules) (o : Ops) (fee own : Nat) : Calc Nat :=
  let q := OfferRate.rate o.env (native one) (native fee)
  match operate r o .gross (asAmount (OfferRate.decode q)) (OfferRate.decode own) noIssue with
  | .ok result => .ok (OfferRate.encode (raw result))
  | .overflow => .overflow
  | .exception => .exception

def math (r : Rules) (o : Ops) : Math where
  quality := OfferRate.rate o.env
  gross a rate := operate r o .gross a (transfer rate) a.asset
  ratio n rate := do
    let amount ← toOption (o.make false noIssue ⟨n,0⟩)
    toOption (operate r o .gross amount (transfer rate) noIssue)
  compose := compose r o
  net a rate := toOption (operate r o .net a (transfer rate) a.asset)
  minus := o.minus
  sell a q asset := toOption (operate r o .sell a (OfferRate.decode q) asset)
  buy a q asset := toOption (operate r o .buy a (OfferRate.decode q) asset)

variable {r : Rules} {o : Ops} {a : Amount} {q : Raw} {asset : Asset} {op : Op}

theorem selected : directed r op a.asset asset = true ↔
    (a.asset.token = true ∨ asset.token = true) ∧
      (enabled r featureMPTokensV2.id = true ∨
       ((op = .net ∨ op = .sell) ∧ enabled r fixCleanup3_5_0.id = true)) := by
  simp [directed,divide]

theorem grows (k : Nat) (q : Raw) (enough : 10^15 ≤ q.m * 10^k) :
    10^15 ≤ (normalize k q).m ∧ ∃ j ≤ k, normalize k q = shift q j := by
  induction k generalizing q with
  | zero => exact ⟨by simpa [normalize] using enough,0,by decide,by simp [normalize,shift]⟩
  | succ k ih =>
    rw [normalize]
    split
    · rw [Nat.pow_succ 10 k,Nat.mul_comm (10^k),← Nat.mul_assoc] at enough
      obtain ⟨lo,j,le,eq⟩ := ih ⟨q.m*10,q.e-1⟩ enough
      refine ⟨lo,j+1,by omega,?_⟩
      rw [eq]
      simp [shift,Nat.pow_succ,Nat.mul_comm (10^j),Nat.mul_assoc]
      omega
    next h => exact ⟨by omega,0,Nat.zero_le _,by simp [shift]⟩

theorem service (q : Raw) (nonzero : q.m > 0) :
    10^15 ≤ (normalize 15 q).m ∧ ∃ j ≤ 15, normalize 15 q = shift q j :=
  grows 15 q (by omega)

theorem underflow (op : Op) (target : Asset) (small : a.mantissa = 0) :
    snap op target (.ok a) = .ok (if op = .sell then a else least target) := by
  cases op <;> simp [snap,up,small]

theorem sell_zero (r : Rules) (o : Ops) (a : Amount) (target : Asset) :
    (math r o).sell a 0 target = none := by
  change toOption (operate r o .sell a (OfferRate.decode 0) target) = none
  rw [operate,if_pos (by decide)]
  rfl

theorem buy_zero (r : Rules) (o : Ops) (a : Amount) (target : Asset) :
    (math r o).buy a 0 target = some (clear (castAsset a target)) := by
  change toOption (operate r o .buy a (OfferRate.decode 0) target) = _
  rw [operate,if_neg (by decide),if_pos (.inr (by decide))]
  rfl

theorem ordinary (attr : directed r op a.asset asset = false)
    (nz : a.mantissa ≠ 0) (price : q.m ≠ 0) :
    operate r o op a q asset = snap op asset
      (match legacy op a q asset with
      | none => .overflow
      | some out => o.make (strict op) asset out) := by
  simp [operate,nz,price,attr]

theorem sell_legacy (attr : directed r .sell a.asset asset = false)
    (nz : a.mantissa ≠ 0) (price : q.m ≠ 0) :
    operate r o .sell a q asset =
      match quotient (raw a) q false with
      | none => .overflow
      | some out => o.make true asset out := by
  rw [ordinary attr nz price]
  have cast : legacy .sell a q asset = (quotient (raw a) q false).map id := rfl
  rw [cast,show strict .sell = true from rfl]
  cases quotient (raw a) q false with
  | none => rfl
  | some z =>
    change snap Op.sell asset (o.make true asset z) = o.make true asset z
    cases o.make true asset z <;> rfl

theorem buy_legacy (attr : directed r .buy a.asset asset = false)
    (nz : a.mantissa ≠ 0) (price : q.m ≠ 0) :
    operate r o .buy a q asset =
      match product (raw a) q true with
      | none => .overflow
      | some out => snap .buy asset (o.make false asset (canonical asset out)) := by
  rw [ordinary attr nz price]
  have cast : legacy .buy a q asset = (product (raw a) q true).map (canonical asset) := rfl
  rw [cast,show strict .buy = false from rfl]
  cases product (raw a) q true <;> rfl

end XRPL.CrossingMath
