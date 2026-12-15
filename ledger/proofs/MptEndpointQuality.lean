import MptEndpointGuard
import MptEndpointBound
import OfferRate
import StepPolicyQuality

/-! Upper-bound quality with the public getRate argument order. -/
namespace XRPL.MptEndpointQuality
open MptEndpoint
open OfferRate (Raw Normal encode Arithmetic)
open OfferCreate (Amount)

def lineQualityIn : Nat := one

def pair (c : Context) (f : Facts) (redeems prev : Bool) :=
  (quality c f redeems prev,lineQualityIn)

def amount (c : Context) (n : Nat) : Amount := ⟨asset c,n,false,0⟩

def upper (arith : Arithmetic) (c : Context) (f : Facts) (old : Option Cache) (prev : Bool) :=
  let d := debt c old true
  let q := pair c f d prev
  (some (OfferRate.rate arith (amount c q.2) (amount c q.1)),d)

def exact (q : Nat) : Raw := ⟨q * 10^6,-15⟩

def Exact (a : Arithmetic) (c : Context) (q : Nat) :=
  a.quotient (amount c q) (amount c one) = some (exact q)

variable {a : Arithmetic} {c : Context} {f : Facts} {d prev : Bool}
  {old : Option Cache} {q : Nat}

theorem redeems (c : Context) (f : Facts) (prev : Bool) :
    pair c f true prev = (if c.previous then max f.prevQuality one else one,one) := rfl

theorem issues (c : Context) (f : Facts) (prev : Bool) :
    pair c f false prev = (if prev then f.rate else one,one) := rfl

theorem cross_issue (issuer : c.src = c.issuer)
    (consistent : c.previous = true → (if d then f.prevFwd else f.prevRev) = false) :
    rate c f d = one := by
  cases h : c.previous <;> simp [rate,maximum,issuer,h,quality,consistent]

theorem wide (input : f.prevQuality < 2^32) (low : one ≤ f.rate) (high : f.rate < 2^32) :
    one ≤ quality c f d prev ∧ quality c f d prev < 2^32 := by
  unfold quality
  unfold one at *
  (repeat' split) <;> omega

theorem normal (low : one ≤ q) (high : q < 2^32) : Normal (exact q) := by
  unfold Normal exact
  unfold one at low
  dsimp only
  omega

theorem ratio (q : Nat) : (exact q).m * one = q * 10^15 := by
  simp only [exact,Nat.mul_assoc]; rfl

theorem parity : encode (exact one) = StepPolicyQuality.parity := rfl

theorem scale (exactDiv : Exact a c q) (low : one ≤ q) (high : q < 2^32) :
    OfferRate.rate a (amount c one) (amount c q) = encode (exact q) := by
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 10^15) (normal low high).1)
  rw [OfferRate.rate,exactDiv,OfferRate.getRate,if_neg (show (amount c one).mantissa ≠ 0 from (by decide : one ≠ 0))]
  exact if_neg nz

theorem encoded (input : f.prevQuality < 2^32) (low : one ≤ f.rate) (high : f.rate < 2^32)
    (exactDiv : Exact a c (quality c f (debt c old true) prev)) :
    let dir := debt c old true
    let word := encode (exact (quality c f dir prev))
    upper a c f old prev = (some word,dir) ∧
      OfferQuality.Bounded word ∧ word ≠ 0 ∧
      OfferRate.decode word = exact (quality c f dir prev) := by
  obtain ⟨lo,hi⟩ := wide (c:=c) (d:=debt c old true) (prev:=prev) input low high
  have ok := normal lo hi
  exact ⟨Prod.ext (congrArg some (scale exactDiv lo hi)) rfl,OfferRate.encoded ok,
    OfferRate.nonzero ok,OfferRate.inverse ok⟩

theorem same_direction (stable : f.prevFwd = f.prevRev) : rate c f true = rate c f false := by
  simp [rate,stable]

end XRPL.MptEndpointQuality
