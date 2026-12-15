import StepPolicy
import OfferTrade

/-! Construction check with seen-set effects in rejection order. Set
    membership is projected to valid normalized assets. -/
namespace XRPL.StepPolicyCheck
open StepPolicy (Policy Book)
open OfferCreate (Asset)

structure Seen where
  books : List Asset := []
  direct0 : List Asset := []
  direct1 : List Asset := []
  deriving DecidableEq, Repr

structure Line where
  low : Bool
  high : Bool
  deriving DecidableEq, Repr

structure Facts where
  first : Bool := false
  mptV2 : Bool := false
  inExists : Bool := true
  outExists : Bool := true
  line : Option Line := none
  tradeIn : Int := 0
  tradeOut : Int := 0
  deriving DecidableEq, Repr

def consistent : Asset → Bool
  | .issue c i => (c == 0) == (i == 0)
  | .mpt .. => true

def shape (b : Book) := !b.input.same b.output && consistent b.input && consistent b.output

def track (p : Policy) (b : Book) (f : Facts) :=
  f.first && b.input.token && b.input.issuer == p.src && f.mptV2

def add (a : Asset) (xs : List Asset) := if a ∈ xs then xs else a::xs

def mark (p : Policy) (b : Book) (f : Facts) (s : Seen) : Seen :=
  {s with
    books := add b.output s.books,
    direct0 := if track p b f then add b.input s.direct0 else s.direct0}

def looped (b : Book) (s : Seen) (after : Seen) : Bool :=
  decide (b.output ∈ s.books ∨ b.output ∈ after.direct0 ∨ b.output ∈ s.direct1)

def existing (b : Book) (f : Facts) :=
  (b.input.issuer == 0 || f.inExists) && (b.output.issuer == 0 || f.outExists)

def lineCheck (p : Policy) (b : Book) (f : Facts) : Int :=
  if b.previous then
    match p.prevSrc,b.input with
    | some a,.issue _ cur =>
      match f.line with
      | none => -94
      | some l => if (if a < cur then l.high else l.low) then -90 else 0
    | _,_ => 0
  else 0

def check (p : Policy) (b : Book) (f : Facts) (s : Seen) : Int × Seen :=
  if !shape b then (-291,s) else
  let after := mark p b f s
  let code := if looped b s after then -290 else
    if !existing b f then 133 else
    if lineCheck p b f ≠ 0 then lineCheck p b f else
    if f.tradeIn ≠ 0 then f.tradeIn else f.tradeOut
  (code,after)

variable {s : Seen} {p : Policy} {b : Book} {f : Facts} {a : Asset}

theorem add_iff {x : Asset} {xs : List Asset} :
    a ∈ add x xs ↔ a = x ∨ a ∈ xs := by
  unfold add
  split
  · next h =>
    constructor
    · exact Or.inr
    rintro (rfl | mem) <;> assumption
  exact List.mem_cons

theorem effect (p : Policy) (b : Book) (f : Facts) (s : Seen) :
    (check p b f s).2 = if shape b then mark p b f s else s := by
  cases h : shape b <;> simp [check,h]

theorem tracked : track p b f = true ↔ f.first = true ∧ b.input.token = true ∧
    b.input.issuer = p.src ∧ f.mptV2 = true := by simp [track,and_assoc]

theorem direct :
    a ∈ (mark p b f s).direct0 ↔ (track p b f = true ∧ a = b.input) ∨ a ∈ s.direct0 := by
  cases h : track p b f <;> simp [mark,h,add_iff]

theorem different (good : shape b = true) : b.output ≠ b.input := by
  intro eq
  simp [shape,Asset.same,eq] at good

theorem loop_iff (good : shape b = true) :
    looped b s (mark p b f s) = true ↔
      b.output ∈ s.books ∨ b.output ∈ s.direct0 ∨ b.output ∈ s.direct1 := by
  simp [looped,direct,different good]

theorem issuers : existing b f = true ↔
    (b.input.issuer ≠ 0 → f.inExists = true) ∧
    (b.output.issuer ≠ 0 → f.outExists = true) := by
  by_cases i : b.input.issuer = 0 <;> by_cases o : b.output.issuer = 0 <;>
    simp [existing,i,o]

theorem line_iff : lineCheck p b f = 0 ↔
    b.previous = true → ∀ a c i, p.prevSrc = some a → b.input = .issue c i →
      ∃ l, f.line = some l ∧ (if a < i then l.high else l.low) = false := by
  cases bold : b.previous <;> cases src : p.prevSrc <;> cases input : b.input <;>
    cases line : f.line <;> simp [lineCheck,bold,src,input,line]

abbrev Fresh (s : Seen) (x : Asset) := x ∉ s.books ∧ x ∉ s.direct0 ∧ x ∉ s.direct1

theorem ok_iff : (check p b f s).1 = 0 ↔
    shape b = true ∧ Fresh s b.output ∧ existing b f = true ∧
      lineCheck p b f = 0 ∧ f.tradeIn = 0 ∧ f.tradeOut = 0 := by
  cases h : shape b
  · simp [check,h]
  have loop := loop_iff (s := s) (p := p) (f := f) h
  by_cases seen : looped b s (mark p b f s) = true
  · have no : ¬ Fresh s b.output := by
      intro yes
      exact (loop.mp seen).elim yes.1 (fun alt => alt.elim yes.2.1 yes.2.2)
    simp [check,h,seen,no]
  have yes : Fresh s b.output := by simpa [Fresh,loop] using seen
  cases present : existing b f <;>
    by_cases line : lineCheck p b f = 0 <;> by_cases trade : f.tradeIn = 0 <;>
    simp [check,h,yes,seen,present,line,trade] <;> exact fun _ => yes

theorem repeated (ok : (check p b f s).1 = 0) :
    (check p b f (check p b f s).2).1 = -290 := by
  have form := (ok_iff.mp ok).1
  have new : b.output ∈ (mark p b f s).books := add_iff.mpr (.inl rfl)
  have yes := (loop_iff (s := mark p b f s) (p := p) (f := f) form).mpr (.inl new)
  rw [effect,if_pos form]
  simp [check,form,yes]

def observe (r : Activation.Rules) (v : OfferTrade.View) (b : Book) (f : Facts) : Facts :=
  {f with
    mptV2 := Activation.enabled r AmendmentTable.featureMPTokensV2.id,
    tradeIn := OfferTrade.trade r v 5 b.input,tradeOut := OfferTrade.trade r v 5 b.output}

theorem tradable {r : Activation.Rules} {v : OfferTrade.View}
    (ok : (check p b (observe r v b f) s).1 = 0) :
    OfferTrade.Allowed r v 5 b.input ∧ OfferTrade.Allowed r v 5 b.output := by
  obtain ⟨_,_,_,_,i,o⟩ := ok_iff.mp ok
  exact ⟨OfferTrade.trade_iff.mp i,OfferTrade.trade_iff.mp o⟩

end XRPL.StepPolicyCheck
