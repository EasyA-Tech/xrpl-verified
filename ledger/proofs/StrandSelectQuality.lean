import StrandSelectFold
import StepPolicyCompose

/-! Thread arithmetic failures as distinct results. The simpler selection
callbacks are recovered only on normally returning runs. -/
namespace XRPL.StrandSelectQuality
open Crossing (Calc)
open StepPolicyQuality (Debt Context Compose Terms parity)
open StepPolicyTip (Tip)
open Activation (Rules)
open OfferRate (Raw Normal encode decode)
open CrossingMath (Ops operate asAmount noIssue)
open StepPolicyCompose (packed)

abbrev Step (α : Type) := Debt → Calc (Option α) × Debt
abbrev Combine (α : Type) := α → α → Calc α

variable {α : Type}

def scan (f : Combine α) (acc : Option α) (dir : Debt) : List (Step α) → Calc (Option α)
  | [] => .ok acc
  | s :: ss =>
    match s dir with
    | (.exception,_) => .exception
    | (.overflow,_) => .overflow
    | (.ok none,_) => .ok none
    | (.ok (some q),d) =>
      match acc.elim (.ok q) (fun a => f a q) with
      | .ok r => scan f (some r) d ss
      | .overflow => .overflow
      | .exception => .exception

def step (s : Step α) : StrandSelectFold.Step α := fun d =>
  match s d with
  | (.ok v,e) => (v,e)
  | (_,e) => (none,e)

def total (f : Combine α) (a b : α) : α :=
  match f a b with
  | .ok z => z
  | _ => a

def compose (r : Rules) (o : Ops) : Combine Nat := fun a b =>
  packed (operate r o .gross (asAmount (decode a)) (decode b) noIssue)

def book (r : Rules) (c : Compose) (x : Context) (t : Option Tip) : Step Nat :=
  fun d => StepPolicyQuality.upper r c {x with previous := d} t

def function (r : Rules) (c : Compose) (x : Context) (ops : Terms) (t : Option Tip) :
    Step StepPolicyQuality.Function :=
  fun d => StepPolicyQuality.getFunction r c {x with previous := d} ops t

variable {f : Combine α} {acc result : Option α} {dir : Debt} {xs : List (Step α)}
  {r : Rules} {o : Ops} {a b : Raw}

theorem normal (ok : scan f acc dir xs = .ok result) :
    StrandSelectFold.scan (total f) acc dir (xs.map step) = result := by
  induction xs generalizing acc dir with
  | nil => simpa [scan] using ok
  | cons s ss ih =>
    rw [scan] at ok
    rw [List.map_cons,StrandSelectFold.scan]
    split at ok
    · contradiction
    · contradiction
    next d eq => simpa [step,eq] using ok
    next q d eq =>
      cases acc with
      | none =>
        have h : scan f (some q) d ss = .ok result := ok
        simpa [step,eq] using ih h
      | some a =>
        cases mul : f a q with
        | overflow => simp [Option.elim,mul] at ok
        | exception => simp [Option.elim,mul] at ok
        | ok v =>
          have h : scan f (some v) d ss = .ok result := by simpa [Option.elim,mul] using ok
          simpa [step,eq,Option.elim,total,mul] using ih h

theorem upper_success {ss : List (Step Nat)} {q : Option Nat}
    (ok : scan (compose r o) (some parity) .issues ss = .ok q) :
    StrandSelectFold.upper (total (compose r o)) (ss.map step) = q := normal ok

theorem function_success {ss : List (Step StepPolicyQuality.Function)}
    {ops : Terms} {q : Option StepPolicyQuality.Function}
    (ok : scan ops.combine none .issues ss = .ok q) :
    StrandSelectFold.curve (total ops.combine) (ss.map step) = q := normal ok

theorem book_some {c : Compose} {x : Context} {t : Option Tip} {q : Nat} :
    (book r c x t dir).1 = .ok (some q) ↔
    ∃ tip, t = some tip ∧ StepPolicyQuality.fee c {x with previous := dir} tip = .ok q :=
  StepPolicyQuality.upper_iff

theorem book_direction (c : Compose) (x : Context) (t : Option Tip) :
    (book r c x t dir).2 = if x.ownerPays then .issues else .redeems := rfl

theorem parity_rate : parity = encode ⟨10^15,-15⟩ ∧ Normal ⟨10^15,-15⟩ := by
  unfold Normal
  decide

theorem product (ha : Normal a) (hb : Normal b) :
    ∃ z, CrossingRound.product a b true = some z ∧ z.e = a.e+b.e+14 ∧
      a.m*b.m ≤ z.m*10^14 ∧ z.m*10^14 < a.m*b.m+10^14 ∧
      compose r o (encode a) (encode b) =
        packed (CrossingMath.snap .gross noIssue
          (o.make false noIssue (CrossingRound.canonical noIssue z))) := by
  obtain ⟨z,computed,ex,lo,hi⟩ := CrossingRound.product_safe ha hb
  refine ⟨z,computed,ex,lo,hi,?_⟩
  rw [compose,OfferRate.inverse ha,OfferRate.inverse hb]
  have nz : (asAmount a).mantissa ≠ 0 := by change a.m ≠ 0; have := ha.1; omega
  have nonzero : b.m ≠ 0 := by have := hb.1; omega
  have attr : CrossingMath.directed r .gross (asAmount a).asset noIssue = false := rfl
  rw [CrossingMath.ordinary attr nz nonzero]
  have obs : CrossingMath.legacy .gross (asAmount a) b noIssue =
      some (CrossingRound.canonical noIssue z) := by
    change (CrossingRound.product a b true).map (CrossingRound.canonical noIssue) = _
    rw [computed]
    rfl
  simp only [obs]
  rfl

end XRPL.StrandSelectQuality
