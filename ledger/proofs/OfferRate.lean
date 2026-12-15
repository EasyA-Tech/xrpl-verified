import OfferTick

/-! getRate after its STAmount division. None represents a caught exception. The Raw value describes the input to the constructor
    used by amountFromQuality, before that constructor's normalization. -/
namespace XRPL.OfferRate
open OfferCreate (Amount Packet Asset)
open OfferQuality (Bounded biased mantissa pack)

structure Raw where
  m : Nat
  e : Int
  deriving Repr, DecidableEq

abbrev Normal (a : Raw) :=
  10^15 ≤ a.m ∧ a.m < 10^16 ∧ -96 ≤ a.e ∧ a.e ≤ 80

def encode (a : Raw) : Nat := pack (a.e + 100).toNat a.m

def decode (q : Nat) : Raw := ⟨mantissa q,(biased q : Int)-100⟩

def getRate (out : Amount) (quotient : Option Raw) : Nat :=
  if out.mantissa = 0 then 0 else
  match quotient with
  | none => 0
  | some a => if a.m = 0 then 0 else encode a

variable {a b : Raw} {q d : Nat}

theorem digit_bound (ok : Normal a) : a.m < 2^56 :=
  Nat.lt_trans ok.2.1 (by decide)

theorem encoded (ok : Normal a) : Bounded (encode a) := by
  have lo := digit_bound ok
  have hi : (a.e + 100).toNat < 256 := by unfold Normal at ok; omega
  exact ⟨OfferQuality.pack_fit hi lo,by
    rw [encode,(OfferQuality.unpack lo _).2]
    exact Nat.le_of_lt ok.2.1⟩

theorem to_word (ok : Normal a) :
    (((BitVec.ofNat 64 (a.e + 100).toNat) <<< 56) ||| BitVec.ofNat 64 a.m).toNat =
      encode a := by
  have hi : (a.e+100).toNat < 256 := by unfold Normal at ok; omega
  have lo := digit_bound ok
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show (a.e+100).toNat < 2^64 by omega),Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show (a.e+100).toNat * 2^56 < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.m < 2^64 by omega)]
  exact OfferQuality.combine lo _

theorem inverse (ok : Normal a) : decode (encode a) = a := by
  obtain ⟨h,m⟩ := OfferQuality.unpack (digit_bound ok) (a.e + 100).toNat
  have e : ((a.e+100).toNat : Int)-100 = a.e := by unfold Normal at ok; omega
  rw [decode,encode,h,m,e]

theorem injective (ha : Normal a) (hb : Normal b) (eq : encode a = encode b) : a = b := by
  have same := congrArg decode eq
  rwa [inverse ha,inverse hb] at same

theorem nonzero (h : Normal a) : encode a ≠ 0 := by
  have := h.1
  unfold encode pack
  omega

def Good (q : Option Raw) := ∀ r, q = some r → r.m ≠ 0 → Normal r

theorem rate_bounded (out : Amount) {z : Option Raw} (g : Good z) :
    Bounded (getRate out z) := by
  have zero : Bounded 0 := by decide
  unfold getRate
  split
  · exact zero
  cases z with
  | none => exact zero
  | some r =>
    change Bounded (if r.m = 0 then 0 else encode r)
    by_cases h : r.m = 0
    · rw [if_pos h]; exact zero
    · rw [if_neg h]; exact encoded (g r rfl h)

theorem rate_zero (out : Amount) {z : Option Raw} (g : Good z) :
    getRate out z = 0 ↔ out.mantissa = 0 ∨ ∀ r, z = some r → r.m = 0 := by
  cases z with
  | none => simp [getRate]
  | some r =>
    by_cases h : r.m = 0
    · simp [getRate,h]
    · simp [getRate,h,nonzero (g r rfl h)]

theorem rounded_fields (ok : Normal a) (d : Nat) :
    decode (OfferQuality.round (encode a) d) = ⟨OfferQuality.rounded a.m d,a.e⟩ := by
  have ids := inverse ok
  have m := congrArg Raw.m ids
  have e := congrArg Raw.e ids
  change mantissa (encode a) = a.m at m
  change (biased (encode a) : Int) - 100 = a.e at e
  obtain ⟨hi,lo⟩ := OfferQuality.fields (encoded ok) d
  rw [decode,hi,lo,m,e]

theorem decimal_bounds (h : Normal a) (d : Nat) :
    let b := decode (OfferQuality.round (encode a) d)
    b.e = a.e ∧ a.m ≤ b.m ∧ b.m < a.m + 10^(16-d) ∧
      10^(16-d) ∣ b.m ∧ (Normal b ∨ b.m = 10^16) := by
  rw [rounded_fields h]
  obtain ⟨low,high⟩ := OfferQuality.bounds a.m d
  have cap := OfferQuality.capped (Nat.le_of_lt h.2.1) d
  refine ⟨rfl,low,high,OfferQuality.aligned _ _,?_⟩
  rcases Nat.lt_or_eq_of_le cap with small|top
  · exact .inl ⟨Nat.le_trans h.1 low,small,h.2.2⟩
  · exact .inr top

/-- A supplied arithmetic environment returns uncaught failures as none.
    The quotient request is divide(pays, gets, noIssue()). -/
structure Arithmetic where
  quotient : Amount → Amount → Option Raw
  multiply : Amount → Raw → Asset → Option Amount
  divide : Amount → Raw → Asset → Option Amount
  issuerTick : Nat → Option Nat

def Well (env : Arithmetic) := ∀ p g, Good (env.quotient p g)

def rate (env : Arithmetic) (gets pays : Amount) :=
  getRate gets (env.quotient pays gets)

def requested (env : Arithmetic) (x : Packet) : OfferTick.Action → Option Amount
  | .multiply w => env.multiply x.gets (decode w) x.pays.asset
  | .divide w => env.divide x.pays (decode w) x.gets.asset
  | _ => some x.pays

def observe (env : Arithmetic) (x : Packet) (v : Bool) : Option OfferTick.Facts := do
  let p := env.issuerTick x.pays.asset.issuer
  let g := env.issuerTick x.gets.asset.issuer
  let quality := rate env x.gets x.pays
  let a := OfferTick.action x v quality (OfferTick.tick x p g)
  let adjusted ← requested env x a
  let (pays,gets) := OfferTick.update x adjusted a
  return ⟨p,g,quality,adjusted,rate env gets pays⟩

variable {env : Arithmetic} {x : Packet} {v : Bool} {f : OfferTick.Facts}

theorem observe_iff : observe env x v = some f ↔
    f.paysTick = env.issuerTick x.pays.asset.issuer ∧
    f.getsTick = env.issuerTick x.gets.asset.issuer ∧
    f.quality = rate env x.gets x.pays ∧
    requested env x (OfferTick.decision x v f) = some f.adjusted ∧
    f.rerated = rate env (OfferTick.apply x v f).gets (OfferTick.apply x v f).pays := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,
    Option.some.injEq,OfferTick.apply,OfferTick.finish,OfferTick.decision]
  constructor
  · rintro ⟨adjusted,found,rfl⟩
    exact ⟨rfl,rfl,rfl,found,rfl⟩
  · rintro ⟨p,g,initial,adj,rerated⟩
    rw [p,g,initial] at adj rerated
    refine ⟨f.adjusted,adj,?_⟩
    cases f
    simp_all only [OfferTick.Facts.mk.injEq, and_self, eq_self, true_and]

theorem failure (fail : observe env x v = none) :
    let q := rate env x.gets x.pays
    let p := env.issuerTick x.pays.asset.issuer
    let g := env.issuerTick x.gets.asset.issuer
    let w := decode (OfferQuality.round q (OfferTick.tick x p g))
    OfferTick.active v q (OfferTick.tick x p g) = true ∧
    ((OfferCreate.flag x 0x80000 = true ∧ x.pays.asset.token = false ∧
      env.multiply x.gets w x.pays.asset = none) ∨
     (OfferCreate.flag x 0x80000 = false ∧ x.gets.asset.token = false ∧
      env.divide x.pays w x.gets.asset = none)) := by
  simp only [observe,Option.bind_eq_bind] at fail
  dsimp only
  let q := rate env x.gets x.pays
  let p := env.issuerTick x.pays.asset.issuer
  let g := env.issuerTick x.gets.asset.issuer
  let d := OfferTick.tick x p g
  have req : requested env x (OfferTick.action x v q d) = none := by
    cases e : requested env x (OfferTick.action x v q d) with
    | none => rfl
    | some amt =>
      unfold d p g q at e
      rw [e] at fail
      contradiction
  cases h : OfferTick.action x v q d with
  | skip | unchanged => rw [h] at req; contradiction
  | multiply w =>
    obtain ⟨active,sell,noToken,rfl⟩ := OfferTick.multiply_iff.mp h
    rw [h] at req
    exact ⟨active,.inl ⟨sell,noToken,req⟩⟩
  | divide w =>
    obtain ⟨active,buy,noToken,rfl⟩ := OfferTick.divide_iff.mp h
    rw [h] at req
    exact ⟨active,.inr ⟨buy,noToken,req⟩⟩

theorem initial (ok : Well env) (obs : observe env x v = some f) : Bounded f.quality := by
  rw [(observe_iff.mp obs).2.2.1]
  exact rate_bounded _ (ok _ _)

theorem computed (obs : observe env x v = some f)
    (go : (OfferTick.apply x v f).stopped = false) :
    (OfferTick.apply x v f).quality =
      rate env (OfferTick.apply x v f).gets (OfferTick.apply x v f).pays := by
  obtain ⟨_,_,first,_,rerated⟩ := observe_iff.mp obs
  unfold OfferTick.apply at go rerated ⊢
  cases h : OfferTick.decision x v f with
  | skip => exact first
  | unchanged =>
    rw [h] at go
    simp [OfferTick.finish,OfferTick.update,first]
  | multiply w | divide w =>
    rw [h] at go rerated
    simp only [OfferTick.finish,OfferTick.update] at go rerated ⊢
    simp [go,rerated]

theorem placement_rate (ok : Well env) (obs : observe env x v = some f)
    (go : (OfferTick.apply x v f).stopped = false) :
    Bounded (OfferTick.apply x v f).quality := by
  rw [computed obs go]
  exact rate_bounded _ (ok _ _)

theorem no_zero_divisor (ok : Well env) (obs : observe env x true = some f)
    {w : Nat} (op : OfferTick.decision x true f = .divide w) :
    0 < (decode w).m ∧
    env.divide x.pays (decode w) x.gets.asset = some f.adjusted := by
  obtain ⟨h,_,_,eq⟩ := OfferTick.divide_iff.mp op
  obtain ⟨_,_,first,req,_⟩ := observe_iff.mp obs
  rw [op] at req
  refine ⟨?_,req⟩
  have nz := (OfferTick.active_iff.mp h).2 rfl
  have initialMantissa : 0 < mantissa f.quality := by
    rw [first] at nz ⊢
    unfold rate getRate at nz ⊢
    split at nz
    · contradiction
    next nonzero =>
      rw [if_neg nonzero]
      cases quo : env.quotient x.pays x.gets with
      | none => rw [quo] at nz; contradiction
      | some r =>
        have norm : Normal r := by
          refine ok _ _ r quo ?_
          intro z
          simp [nonzero,quo,z] at nz
        simp only [if_neg (show r.m ≠ 0 from Nat.ne_of_gt
          (Nat.lt_of_lt_of_le (by decide : 0 < 10^15) norm.1))]
        rw [encode,(OfferQuality.unpack (digit_bound norm) _).2]
        exact Nat.lt_of_lt_of_le (by decide) norm.1
  rw [eq,decode,(OfferQuality.fields (initial ok obs) _).2]
  exact Nat.lt_of_lt_of_le initialMantissa (OfferQuality.bounds _ _).1

theorem skip_success (env : Arithmetic) (x : Packet) (no : rate env x.gets x.pays = 0) :
    ∃ f, observe env x true = some f ∧
      OfferTick.apply x true f = ⟨x.pays,x.gets,0,false⟩ := by
  let f : OfferTick.Facts := ⟨env.issuerTick x.pays.asset.issuer,env.issuerTick x.gets.asset.issuer,
    0,x.pays,0⟩
  have skip : OfferTick.decision x true f = .skip :=
    OfferTick.skip_iff.mpr (.inr ⟨rfl,rfl⟩)
  have same := OfferTick.skipped skip
  refine ⟨f,observe_iff.mpr ⟨rfl,rfl,no.symm,?_,?_⟩,same⟩
  · rw [skip]; rfl
  · rw [same]; exact no.symm

end XRPL.OfferRate
