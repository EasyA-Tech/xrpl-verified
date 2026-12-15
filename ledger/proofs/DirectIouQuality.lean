import DirectIou
import OfferRate
import StepPolicyFees

/-! Quality lookup and debt selection are separate from the capacity
    override at a final crossing. getRate divides the source by destination. -/
namespace XRPL.DirectIouQuality
open DirectIou
open IouAmount (Amount Config Error signum add)

def source (c : Context) (f : Facts) := quality c f false
def destination (c : Context) (f : Facts) := quality c f true

def price (o : OfferRate.Arithmetic) (c : Context) (f : Facts) (old : Option Cache)
    (prev : Bool) :=
  let (q,d) := upper c f old prev
  let asset := OfferCreate.Asset.issue c.currency c.src
  let term := fun n => OfferCreate.Amount.mk asset n false 0
  (some (OfferRate.rate o (term q.2) (term q.1)),d)

variable {c : Context} {f : Facts} {l : Line} {q d : Bool} {a x : Amount}
    {cfg : Config} {n : Nat} {old : Cache} {e : Error}

theorem field_low (lt : c.src < c.dst) (l : Line) :
    field c l true = l.highIn ∧ field c l false = l.lowOut := by
  simp [field,lt,Nat.not_lt.mpr (Nat.le_of_lt lt)]

theorem field_high (lt : c.dst < c.src) (l : Line) :
    field c l true = l.lowIn ∧ field c l false = l.highOut := by
  simp [field,lt,Nat.not_lt.mpr (Nat.le_of_lt lt)]

theorem custom (ne : n ≠ one) : quality c f q = n ↔
    c.crossing = false ∧ c.src ≠ c.dst ∧ n ≠ 0 ∧ ∃ row, f.line = some row ∧
      field c row q = some n := by
  have diff := Ne.symm ne
  cases cf : c.crossing <;> by_cases h : c.src = c.dst <;> cases line : f.line <;>
    simp [quality,cf,h,line,diff]
  next row =>
    cases value : field c row q with
    | none => simp [diff]
    | some y =>
      by_cases z : y = 0
      · simp [z,diff];omega
      simp [z];exact fun i => i ▸ z

theorem present : 0 < quality c f q := by
  unfold quality
  dsimp only
  unfold one
  (repeat' split) <;> omega

theorem for_crossing (h : c.crossing = true) : quality c f q = one := by simp [quality,h]

theorem absent (h : f.line = none) : quality c f q = one := by simp [quality,h]

theorem first (h : c.previous = false) (dir : Bool) :
    qualities c f true dir = (one,one) ∧ (qualities c f false dir).1 = one := by
  simp [qualities,pair,h]

theorem crossing (h : c.crossing = true) (d dir : Bool) :
    (qualities c f d dir).2 = one := by
  cases d <;> simp [qualities,pair,for_crossing h]

theorem last (h : c.last = true) (d dir : Bool) : (qualities c f d dir).2 ≤ one := by
  cases d <;> simp [qualities,pair,h,Nat.min_le_right]

theorem charges (prev : c.previous = true) :
    (qualities c f false q).1 = (if (if q then f.prevFwd else f.prevRev) then f.rate else one) :=
  by simp [qualities,pair,prev]

theorem redeem (prev : c.previous = true) :
    qualities c f true q = (max f.prevQuality (source c f),one) := by
  simp [qualities,pair,prev,source]

theorem positive (ok : 0 < f.rate) : 0 < (qualities c f d q).1 ∧ 0 < (qualities c f d q).2 := by
  have p : 0 < one := by decide
  have i := present (c:=c) (f:=f) (q:=true)
  have o := present (c:=c) (f:=f) (q:=false)
  unfold qualities pair
  dsimp only
  (repeat' split) <;> simp only <;> omega

theorem cached (f : Facts) (old : Cache) (prev : Bool) :
    debt f (some old) true = old.redeems ∧
      upper c f (some old) prev = (pair c f old.redeems prev,old.redeems) := ⟨rfl,rfl⟩

theorem live (f : Facts) (old : Option Cache) :
    debt f old false = decide (0 < f.owed.mantissa) := by
  simp only [debt,signum,Bool.false_eq_true,if_false]
  (repeat' split) <;> simp_all <;> omega

theorem cap (h : c.crossing = true) (last : c.last = true) :
    maxFlow cfg c f x = .ok (x,false) := by simp [maxFlow,h,last]

theorem ordinary (h : c.crossing = false ∨ c.last = false) :
    maxFlow cfg c f x = .ok (a,d) ↔
    (0 < signum f.owed ∧ a = f.owed ∧ d = true) ∨
    (signum f.owed ≤ 0 ∧ add cfg f.limit f.owed = .ok a ∧ d = false) := by
  have ignore : (c.crossing && c.last) = false := by rcases h with h|h <;> simp [h]
  by_cases own : 0 < signum f.owed
  · simp [maxFlow,ignore,own,Int.not_le.mpr own];exact fun _ => eq_comm
  cases sum : add cfg f.limit f.owed <;> simp [maxFlow,ignore,own,Int.not_lt.mp own,sum]

theorem blocked : maxFlow cfg c f x = .error e ↔
    (c.crossing = false ∨ c.last = false) ∧ signum f.owed ≤ 0 ∧
      add cfg f.limit f.owed = .error e := by
  cases a : c.crossing <;> cases b : c.last <;> cases sum : add cfg f.limit f.owed <;>
    by_cases h : 0 < signum f.owed <;> simp [maxFlow,a,b,sum,h,← Int.not_lt]

theorem debt_eq (h : c.crossing = false ∨ c.last = false)
    (ok : maxFlow cfg c f x = .ok (a,d)) : d = debt f (some old) false := by
  rcases (ordinary h).mp ok with ⟨p,_,rfl⟩|⟨p,_,rfl⟩ <;> simp [debt,p,Int.not_lt]

theorem same_rate (stable : f.prevRev = f.prevFwd) : qualities c f d true = qualities c f d false :=
  by simp [qualities,stable]

theorem upper_price (prev : Bool) (o : OfferRate.Arithmetic) (old : Option Cache) :
    let (p,dir) := upper c f old prev
    let asset := OfferCreate.Asset.issue c.currency c.src
    price o c f old prev = (some (OfferRate.getRate ⟨asset,p.2,false,0⟩
      (o.quotient ⟨asset,p.1,false,0⟩ ⟨asset,p.2,false,0⟩)),dir) := rfl

end XRPL.DirectIouQuality
