import OfferPricing

/-! Exact decimal carry in a tick-rounded, positive, normalized quality.
    This covers the narrow input range to amountFromQuality. It assumes
    Number preserves exact decimal shifts on this range. -/
namespace XRPL.OfferCanonical
open OfferRate (Arithmetic Raw Normal rate observe decode Well)
open OfferCreate (Packet)
open OfferTick (tick active Facts)
open OfferQuality (round)

def shift (a : Raw) : Raw :=
  if a.m = 10^16 then ⟨10^15,a.e+1⟩ else a

def build (a : Raw) : Option Raw :=
  if (shift a).e > 80 then none else some (shift a)

def Value (a b : Raw) :=
  a = b ∨ (a.m = b.m * 10 ∧ b.e = a.e + 1)

variable {a b : Raw} {q d : Nat}

theorem shift_exact (a : Raw) : Value a (shift a) := by
  unfold Value shift
  split
  · rename_i h
    exact .inr ⟨h,rfl⟩
  · exact .inl rfl

theorem carry (h : Normal a) :
    let z := decode (round (OfferRate.encode a) d)
    build z = none ↔ a.e = 80 ∧ z.m = 10^16 := by
  have field := OfferRate.decimal_bounds h d
  let z := decode (round (OfferRate.encode a) d)
  have top := h.2.2.2
  have e : z.e = a.e := field.1
  change build z = none ↔ _
  unfold build shift
  by_cases hit : z.m = 10^16
  · simp only [if_pos hit,e,ite_eq_left_iff,reduceCtorEq,imp_false,gt_iff_lt,Int.not_lt]
    simp only [z] at *
    omega
  · simp only [if_neg hit,e,if_neg (show ¬a.e > 80 by omega),reduceCtorEq]
    simp only [z] at *
    simp only [hit,and_false]

theorem normalized (h : Normal a)
    (out : build (decode (round (OfferRate.encode a) d)) = some b) :
    Normal b ∧ Value (decode (round (OfferRate.encode a) d)) b := by
  obtain ⟨e,_,_,_,rng⟩ := OfferRate.decimal_bounds h d
  unfold build at out
  split at out
  · contradiction
  next hi =>
    cases Option.some.inj out
    refine ⟨?_,shift_exact _⟩
    rcases rng with small|full
    · rw [shift,if_neg (Nat.ne_of_lt small.2.1)]
      exact small
    · rw [shift,if_pos full] at hi ⊢
      have low := h.2.2.1
      unfold Normal
      dsimp at *
      omega

theorem rounded (out : OfferCreate.Amount) {z : Option Raw}
    (g : OfferRate.Good z) (nz : OfferRate.getRate out z ≠ 0) :
    ∃ u, z = some u ∧ Normal u ∧ OfferRate.getRate out z = OfferRate.encode u := by
  have yes := mt (OfferRate.rate_zero out g).mpr nz
  obtain ⟨pos,someNonzero⟩ := not_or.mp yes
  cases z with
  | none => exact False.elim (someNonzero (by simp))
  | some u =>
    have ne : u.m ≠ 0 := fun e => someNonzero (by simp [e])
    exact ⟨u,rfl,g u rfl ne,by simp [OfferRate.getRate,pos,ne]⟩

/-- The normalized argument goes to the selected arithmetic operation. -/
def adapt (env : Arithmetic) : Arithmetic :=
  { env with
    multiply := fun a z t => (build z).bind fun r => env.multiply a r t
    divide := fun a z t => (build z).bind fun r => env.divide a r t }

def digits (env : Arithmetic) (x : Packet) :=
  tick x (env.issuerTick x.pays.asset.issuer) (env.issuerTick x.gets.asset.issuer)

def input (env : Arithmetic) (x : Packet) :=
  decode (round (rate env x.gets x.pays) (digits env x))

def run (env : Arithmetic) (x : Packet) (v : Bool) : Option Facts :=
  if active v (rate env x.gets x.pays) (digits env x) then
    (build (input env x)).bind fun _ => observe (adapt env) x v
  else observe (adapt env) x v

variable {env : Arithmetic} {x : Packet} {v : Bool} {f : Facts}

theorem success : run env x v = some f ↔
    (active v (rate env x.gets x.pays) (digits env x) = true →
      ∃ z, build (input env x) = some z) ∧
    observe (adapt env) x v = some f := by
  cases act : active v (rate env x.gets x.pays) (digits env x) <;>
    cases h : build (input env x) <;> simp [run,act,h]

theorem built (ok : Well env) (done : run env x true = some f)
    (acts : active true (rate env x.gets x.pays) (digits env x) = true) :
    ∃ z, build (input env x) = some z ∧ Normal z ∧ Value (input env x) z := by
  obtain ⟨z,h⟩ := (success.mp done).1 acts
  obtain ⟨a,_,good,val⟩ := rounded _ (ok x.pays x.gets) ((OfferTick.active_iff.mp acts).2 rfl)
  change rate env x.gets x.pays = _ at val
  refine ⟨z,h,?_⟩
  unfold input at h ⊢
  rw [val] at h ⊢
  exact normalized good h

theorem guard (ok : Well env)
    (acts : active true (rate env x.gets x.pays) (digits env x) = true) :
    build (input env x) = none ↔
      (input env x).e = 80 ∧ (input env x).m = 10^16 := by
  obtain ⟨a,_,good,val⟩ := rounded _ (ok x.pays x.gets) ((OfferTick.active_iff.mp acts).2 rfl)
  change rate env x.gets x.pays = _ at val
  rw [input,val,(OfferRate.decimal_bounds good _).1]
  exact carry good

theorem placement {r : Activation.Rules} {o : OfferDecision.Facts} {close : Nat} {cancel : Int}
    (live : OfferDecision.version r = true) (fit : OfferPricing.Sized o) (ok : Well env)
    (done : run env x (OfferDecision.version r) = some o.tick) :
    (OfferDecision.apply r x o close cancel).place = true ↔
      OfferPricing.Ready r x o close cancel ∧ OfferPricing.Represented env r x o ∧
      OfferPricing.FeeFits o := OfferPricing.exact live fit (env := adapt env) ok (success.mp done).2

theorem constructor_failure (ok : Well env)
    (acts : active true (rate env x.gets x.pays) (digits env x) = true)
    (high : (input env x).e = 80) (full : (input env x).m = 10^16) :
    run env x true = none := by
  rw [run,if_pos acts,(guard ok acts).mpr ⟨high,full⟩]
  rfl

theorem carry_examples :
    build (decode (round (OfferRate.encode ⟨10^16-1,79⟩) 3)) = some ⟨10^15,80⟩ ∧
    build (decode (round (OfferRate.encode ⟨10^16-1,80⟩) 3)) = none ∧
    build (decode (round (OfferRate.encode ⟨10^16-10,80⟩) 15)) = some ⟨10^16-10,80⟩ := by decide

end XRPL.OfferCanonical
