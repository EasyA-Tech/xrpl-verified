import StepPolicyFees
import BookTipRange

/-! The raw CLOB competitor is the first BookTip quality, even when its
    entry lookup is empty. AMM generation is an explicit callback. -/
namespace XRPL.StepPolicyTip
open StepPolicy (Policy Book threshold)
open BookTip (View step openBook Cursor)

structure Tip where
  quality : Nat
  isAMM : Bool
  deriving DecidableEq, Repr

abbrev Generate := Option Nat → Option Nat

def allowed (p : Policy) (domain fix33 : Bool) : Bool := p.amm && !(domain && fix33)

def request (p : Policy) (domain fix33 : Bool) (lob : Option Nat) : Option (Option Nat) :=
  if allowed p domain fix33 then some (lob.bind (threshold p)) else none

def generated (p : Policy) (domain fix33 : Bool) (lob : Option Nat) (gen : Generate) :=
  (request p domain fix33 lob).bind gen

def choose (lob amm : Option Nat) : Option Tip :=
  match amm with
  | some a => if lob.all (fun q => decide (a < q)) then some ⟨a,true⟩
    else lob.map (fun q => ⟨q,false⟩)
  | none => lob.map (fun q => ⟨q,false⟩)

def tip (p : Policy) (domain fix33 : Bool) (lob : Option Nat) (gen : Generate) :=
  choose lob (generated p domain fix33 lob gen)

def raw (s : Cursor) (v : View) : Option Nat :=
  let out := step s v
  if out.found then some out.tip.quality else none

def run (p : Policy) (b : Book) (v : View) (d : Option Nat) (r : Activation.Rules)
    (gen : Generate) :=
  tip p d.isSome (Activation.enabled r AmendmentTable.fixCleanup3_3_0.id)
    (raw (openBook b.input b.output d) v) gen

variable {p : Policy} {b : Book} {domain fix33 : Bool} {lob amm : Option Nat}
  {q k i d : Nat} {t : Tip} {s : Cursor} {v : View} {gen : Generate}

theorem request_none :
    request p domain fix33 lob = none ↔ p.amm = false ∨ (domain = true ∧ fix33 = true) := by
  cases a : p.amm <;> cases domain <;> cases fix33 <;> simp [request,allowed,a]

theorem requested :
    request p domain fix33 lob = some none ↔ allowed p domain fix33 = true ∧
      (lob = none ∨ ∃ q, lob = some q ∧ p.crossing = true ∧ p.amm = true ∧
        p.multi = false ∧ p.limit < q) := by
  cases h : allowed p domain fix33 <;> cases lob <;>
    simp [request,h,StepPolicy.threshold_none]

theorem amm_iff : choose lob amm = some ⟨q,true⟩ ↔
    amm = some q ∧ ∀ m, lob = some m → q < m := by
  cases lob <;> cases amm <;> simp [choose]
  split <;> simp_all <;> omega

theorem clob_iff : choose lob amm = some ⟨q,false⟩ ↔
    lob = some q ∧ ∀ m, amm = some m → q ≤ m := by
  cases lob <;> cases amm <;> simp [choose]
  split <;> simp_all <;> omega

theorem empty : choose lob amm = none ↔ lob = none ∧ amm = none := by
  cases lob <;> cases amm <;> simp [choose]
  split <;> simp

theorem tie (q : Nat) : choose (some q) (some q) = some ⟨q,false⟩ := by simp [choose]

theorem lower (h : choose lob amm = some t) :
    (∀ m, lob = some m → t.quality ≤ m) ∧ (∀ m, amm = some m → t.quality ≤ m) := by
  obtain ⟨x,flag⟩ := t
  cases flag
  · obtain ⟨rfl,low⟩ := clob_iff.mp h
    exact ⟨by simp,low⟩
  · obtain ⟨rfl,low⟩ := amm_iff.mp h
    exact ⟨fun a e => Nat.le_of_lt (low a e),by simp⟩

theorem exclude (no : p.amm = false ∨ domain = true ∧ fix33 = true) (gen : Generate) :
    tip p domain fix33 lob gen = lob.map (fun n => ⟨n,false⟩) := by
  rw [tip,generated,request_none.mpr no]
  rfl

theorem raw_hit (loc : BookTipBest.Located s v k d i) : raw s v = some (k % 2^64) := by
  have yes := BookTipBest.found_iff.mpr
    ⟨k,loc.1.1,⟨d,i,loc.1.2.1⟩⟩
  simp [raw,yes,loc.2,BookTip.pick]

theorem raw_iff (ok : BookTip.Sorted v) : raw s v = some q ↔
    ∃ k d i, BookTipBest.Located s v k d i ∧ q = k % 2^64 := by
  constructor
  · intro h
    cases found : (step s v).found
    · simp [raw,found] at h
    obtain ⟨k,d,i,here⟩ := BookTipBest.best ok found
    rw [raw_hit here] at h
    exact ⟨k,d,i,here,(Option.some.inj h).symm⟩
  · rintro ⟨k,d,i,here,rfl⟩
    exact raw_hit here

theorem permissioned {r : Activation.Rules}
    (fixed : Activation.Active r AmendmentTable.fixCleanup3_3_0.id) (d : Nat) :
    run p b v (some d) r gen =
      (raw (openBook b.input b.output (some d)) v).map (fun n => ⟨n,false⟩) :=
  exclude (.inr ⟨rfl,Activation.enabled_iff.mpr fixed⟩) _

end XRPL.StepPolicyTip
