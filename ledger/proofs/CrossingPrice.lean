import Crossing
import OfferRate

/-! Fee and balance adjustments before the path engine. -/
namespace XRPL.CrossingPrice
open Crossing
open OfferCreate (Packet Amount Asset flag)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)
variable {r : Rules} {x : Packet} {m : Math} {f : Facts} {p : Plan}
  {start a : Amount} {rate q : Nat} {quote : Price}

def Transfer (x : Packet) (f : Facts) (rate : Nat) :=
  (if gateway x then f.transfer else some one) = some rate

def Funded (x : Packet) (a : Amount) :=
  (a.asset.token = true ∧ a.asset.issuer = x.account) ∨ a.positive = true

def Unfunded (x : Packet) (f : Facts) :=
  ∃ a, f.start = some a ∧ ¬ Funded x a

def Launch (r : Rules) (x : Packet) (m : Math) (f : Facts) (p : Plan) :=
  ∃ start price',
    f.start = some start ∧ Funded x start ∧ Transfer x f p.rate ∧
    price r x m start p.rate = some price' ∧
    p = ⟨ask r x start price',p.rate,allowed x start⟩

def Failed (r : Rules) (x : Packet) (m : Math) (f : Facts) :=
  f.start = none ∨ ∃ a, f.start = some a ∧ Funded x a ∧
    ((gateway x = true ∧ f.transfer = none) ∨
      ∃ rate, Transfer x f rate ∧ price r x m a rate = none)

theorem funded : (!allowed x a && !a.positive) = false ↔ Funded x a := by
  cases v : a.asset.token <;> by_cases eq : a.asset.issuer = x.account <;> simp [allowed,Funded,v,eq]

theorem unfunded : (!allowed x a && !a.positive) = true ↔ ¬Funded x a := by
  rw [← funded];simp

theorem waived (same : gateway x = false) : Transfer x f rate ↔ rate = one := by
  simp [Transfer,same,eq_comm]

theorem matching (charged : gateway x = true) : Transfer x f rate ↔ f.transfer = some rate := by
  simp [Transfer,charged]

theorem calculation :
    plan r x m f =
    match f.start with
    | none => .error 144
    | some a =>
      if !allowed x a && !a.positive then .error 103 else
      match (if gateway x then f.transfer else some one) with
      | none => .error 144
      | some rate =>
        match price r x m a rate with
        | none => .error 144
        | some quote => .ok ⟨ask r x a quote,rate,allowed x a⟩ := by
  cases h : f.start with
  | none => simp [plan,h];rfl
  | some a =>
    cases hit : !allowed x a && !a.positive <;> simp only [plan,h,hit,ite_true,ite_false]
    · cases g : (if gateway x then f.transfer else some one) with
      | none => rfl
      | some k => cases c : price r x m a k <;> simp only [c] <;> rfl
    · rfl

theorem launch_iff : plan r x m f = .ok p ↔ Launch r x m f p := by
  rw [calculation]
  cases h : f.start with
  | none => simp [Launch,h]
  | some a =>
    dsimp only
    cases hit : (!allowed x a && !a.positive) with
    | true => simp [Launch,h,(unfunded.mp hit),hit]
    | false =>
      simp only [Bool.false_eq_true,if_false]
      cases g : (if gateway x then f.transfer else some one) with
      | none => simp [Launch,Transfer,h,g]
      | some k =>
        dsimp only
        cases c : price r x m a k with
        | none =>
          simp [Launch,Transfer,h,g]
          intro _ same _
          rw [same] at c
          simp_all
        | some b =>
          constructor
          · rintro eq
            cases eq
            exact ⟨a,b,h,funded.mp hit,g,c,rfl⟩
          · rintro ⟨start,price',beg,_,transfer,raw,out⟩
            obtain rfl := Option.some.inj (beg.symm.trans h)
            obtain rfl := Option.some.inj (transfer.symm.trans g)
            obtain rfl := Option.some.inj (raw.symm.trans c)
            exact congrArg Except.ok out.symm

theorem error_iff (c : Int) : plan r x m f = .error c ↔
    (c = 103 ∧ Unfunded x f) ∨ (c = 144 ∧ Failed r x m f) := by
  have noRate :
      (gateway x = true ∧ f.transfer = none) ↔
        (if gateway x then f.transfer else some one) = none := by
    cases gateway x <;> simp
  rw [calculation]
  cases h : f.start with
  | none => simp [Unfunded,Failed,h,eq_comm (a := c)]
  | some a =>
    dsimp only
    cases hit : (!allowed x a && !a.positive) with
    | true => simp [Unfunded,Failed,h,unfunded.mp hit,eq_comm (a := c)]
    | false =>
      simp only [Bool.false_eq_true,if_false,Unfunded,Failed,noRate,h,funded.mp hit,
        Transfer]
      cases g : (if gateway x then f.transfer else some one) with
      | none => simp [funded.mp hit,eq_comm (a := c)]
      | some k =>
        dsimp only
        cases y : price r x m a k <;> simp [funded.mp hit,y,eq_comm (a := c)]

theorem identity (a : Amount) :
    price r x m a one = some ⟨x.gets,m.quality x.pays x.gets⟩ := by
  simp [price]

theorem gross (charge : rate ≠ one) (exact : m.gross x.gets rate = .ok a) :
    price r x m start rate =
      some ⟨castAsset a x.gets.asset,m.quality x.pays (castAsset a x.gets.asset)⟩ := by
  simp [price,charge,exact]

theorem fee_error (charge : rate ≠ one) (fail : m.gross x.gets rate = .exception) :
    price r x m start rate = none := by simp [price,charge,fail]

theorem overflow_token (charge : rate ≠ one) (excess : m.gross x.gets rate = .overflow)
    (token : x.gets.asset.token = true) :
    price r x m start rate = some quote ↔
      enabled r featureMPTokensV2.id = true ∧
      ∃ a, m.ratio x.gets.mantissa rate = some a ∧ quote = ⟨start,m.quality x.pays a⟩ := by
  cases g : enabled r featureMPTokensV2.id <;> simp [price,charge,excess,token,g]
  cases m.ratio x.gets.mantissa rate <;> simp [eq_comm]

theorem overflow_iou (charge : rate ≠ one) (excess : m.gross x.gets rate = .overflow)
    (issue : x.gets.asset.token = false) :
    price r x m start rate = some quote ↔
      enabled r fixCleanup3_5_0.id = true ∧
      let own := m.quality x.pays x.gets
      (own = 0 ∧ quote = ⟨start,own⟩) ∨
      (own ≠ 0 ∧ ((∃ fee, m.compose rate own = .ok fee ∧ quote = ⟨start,fee⟩) ∨
        m.compose rate own = .overflow ∧ quote = ⟨start,own⟩)) := by
  cases g : enabled r fixCleanup3_5_0.id <;>
    by_cases zero : m.quality x.pays x.gets = 0 <;>
    simp [price,charge,excess,issue,g,zero,eq_comm]
  cases c : m.compose rate (m.quality x.pays x.gets) <;> simp [eq_comm]

theorem recovered (charge : rate ≠ one) (excess : m.gross x.gets rate = .overflow)
    (ok : price r x m start rate = some quote) :
    quote.gross = start ∧
      ((x.gets.asset.token = true ∧ enabled r featureMPTokensV2.id = true) ∨
       (x.gets.asset.token = false ∧ enabled r fixCleanup3_5_0.id = true)) := by
  cases token : x.gets.asset.token with
  | true =>
    obtain ⟨yes,_,_,rfl⟩ := (overflow_token charge excess token).mp ok
    exact ⟨rfl,.inl ⟨rfl,yes⟩⟩
  | false =>
    obtain ⟨yes,rest⟩ := (overflow_iou charge excess token).mp ok
    refine ⟨?_,.inr ⟨rfl,yes⟩⟩
    rcases rest with ⟨_,rfl⟩|⟨_,⟨_,_,rfl⟩|⟨_,rfl⟩⟩ <;> rfl

end XRPL.CrossingPrice
