import OfferCreate

/-! BookStep policies on decoded assets and raw quality words. Lower raw
    quality ranks better. Hook results are explicit observations. -/
namespace XRPL.StepPolicy
open OfferCreate (Asset)

def one : Nat := 1000000000

structure Policy where
  crossing : Bool := false
  defaultPath : Bool := false
  limit : Nat := 0
  src : Nat := 0
  dst : Nat := 0
  amm : Bool := false
  multi : Bool := false
  prevSrc : Option Nat := none
  prevBook : Bool := false
  deriving DecidableEq, Repr

structure Book where
  input : Asset
  output : Asset
  deliver : Asset
  previous : Bool := false
  deriving DecidableEq, Repr

structure Checks where
  tradeIn : Int := 0
  tradeOut : Int := 0
  transferIn : Int := 0
  transferOut : Int := 0
  deriving DecidableEq, Repr

def selfCross (p : Policy) (owner quality : Nat) : Bool :=
  p.crossing && p.defaultPath && decide (quality ≤ p.limit) &&
    p.src == owner && p.dst == owner

def checkQuality (p : Policy) (quality : Nat) : Bool :=
  !p.crossing || !p.defaultPath || decide (quality ≤ p.limit)

def threshold (p : Policy) (lob : Nat) : Option Nat :=
  if p.crossing && p.amm && !p.multi && decide (p.limit < lob) then none else some lob

def rate (asset deliver : Asset) (dst tr : Nat) : Nat :=
  match asset with
  | .issue _ issuer => if issuer == 0 || issuer == dst then one else tr
  | .mpt _ issuer => if asset.same deliver && issuer == dst then one else tr

def transfers (p : Policy) (b : Book) (redeems ownerPays : Bool) (trIn trOut : Nat) : Nat × Nat :=
  (if redeems then rate b.input b.deliver p.dst trIn else one,
   if ownerPays then rate b.output b.deliver p.dst trOut else one)

def inRate (p : Policy) (owner tr : Nat) :=
  if p.crossing && p.prevSrc == some owner then one else tr

def outRate (p : Policy) (owner tr : Nat) :=
  if p.crossing && p.prevBook && owner == p.dst then one else tr

def rates (p : Policy) (owner trIn trOut : Nat) (isAMM : Bool) : Nat × Nat :=
  (inRate p owner trIn,if isAMM then one else outRate p owner trOut)

def checkMPTDEX (p : Policy) (b : Book) (owner : Nat) (c : Checks) : Bool :=
  c.tradeIn == 0 && c.tradeOut == 0 &&
    (!b.input.token || !b.previous || b.input.issuer == owner || p.prevBook ||
      c.transferIn == 0) &&
    (!b.output.token || (b.deliver.same b.output && p.dst == b.output.issuer) ||
      b.output.issuer == owner || c.transferOut == 0)

variable {p : Policy} {b : Book} {owner q : Nat} {c : Checks}

theorem self_iff : selfCross p owner q = true ↔
    p.crossing = true ∧ p.defaultPath = true ∧ q ≤ p.limit ∧ p.src = owner ∧ p.dst = owner := by
  simp [selfCross,and_assoc]

theorem quality_iff : checkQuality p q = true ↔
    p.crossing = false ∨ p.defaultPath = false ∨ q ≤ p.limit := by
  simp [checkQuality,or_assoc]

theorem threshold_none : threshold p q = none ↔
    p.crossing = true ∧ p.amm = true ∧ p.multi = false ∧ p.limit < q := by
  simp [threshold,and_assoc]

theorem threshold_some : threshold p q = some q ↔
    p.crossing = false ∨ p.amm = false ∨ p.multi = true ∨ q ≤ p.limit := by
  cases a : p.crossing <;> cases h : p.amm <;> cases m : p.multi <;>
    simp [threshold,a,h,m,Nat.not_lt]

theorem trade_iff : checkMPTDEX p b owner c = true ↔
    c.tradeIn = 0 ∧ c.tradeOut = 0 ∧
    (b.input.token = false ∨ b.previous = false ∨ b.input.issuer = owner ∨
      p.prevBook = true ∨ c.transferIn = 0) ∧
    (b.output.token = false ∨ (b.deliver.same b.output = true ∧ p.dst = b.output.issuer) ∨
      b.output.issuer = owner ∨ c.transferOut = 0) := by
  simp [checkMPTDEX,and_assoc,or_assoc]

end XRPL.StepPolicy
