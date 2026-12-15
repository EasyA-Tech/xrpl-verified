import Strand
import StepTotal

/-! Final flow result in the exact nonnegative amount profile.
    A missing send limit is kept distinct from a present zero. -/
namespace XRPL.FlowFinish
open BookStep (Amounts)

inductive Mode
  | payment | buy | sell
  deriving Repr, DecidableEq

structure Terms where
  target : Nat
  maximum : Option Nat
  partialPayment : Bool
  mode : Mode
  fixed : Bool
  limit : Option Nat := none
  deriving Repr, DecidableEq

structure Result where
  code : Int
  amount : Amounts
  sandbox : Option Nat
  permanent : List Nat
  deriving Repr, DecidableEq

def success (a : Amounts) (v : Nat) (rem : List Nat) : Result := ⟨0,a,some v,rem⟩
def failure (rc : Int) (rem : List Nat) : Result := ⟨rc,⟨0,0⟩,none,rem⟩
def short (a : Amounts) (rem : List Nat) : Result := ⟨101,a,none,rem⟩

def needOutput (t : Terms) :=
  !t.partialPayment && (t.mode == .payment || (t.fixed && t.mode != .sell))

def needInput (t : Terms) :=
  t.mode != .payment && !t.partialPayment && (!t.fixed || t.mode == .sell)

def unused (t : Terms) (a : Amounts) := t.maximum.any (· != a.pay)

def finish (t : Terms) (a : Amounts) (v : Nat) (rem : List Nat) : Result :=
  if a.get ≥ 2^63 ∨ a.pay ≥ 2^63 then failure 128 rem else
  if a.get > t.target then failure (-193) rem else
  if a.get ≠ t.target ∧ needOutput t then short a rem else
  if a.get ≠ t.target ∧ t.partialPayment ∧ a.get = 0 then failure 128 rem else
  if needInput t && unused t a then short a rem else success a v rem

structure Output where
  code : Int
  amount : Amounts
  view : Nat
  removable : List Nat
  deriving Repr, DecidableEq

def publish (base : Nat) (x : Result) : Output :=
  if x.code = 0 then ⟨x.code,x.amount,x.sandbox.getD base,[]⟩
  else ⟨x.code,x.amount,base,x.permanent⟩

def Complete (t : Terms) (a : Amounts) :=
  StepTotal.valid a ∧ a.get ≤ t.target ∧
    (needOutput t = true → a.get = t.target) ∧
    (t.partialPayment = true → a.get = 0 → t.target = 0) ∧
    (needInput t = true → ∀ i, t.maximum = some i → i = a.pay)

variable {t : Terms} {a : Amounts} {v base : Nat} {rem : List Nat}

theorem demand (t : Terms) : needInput t = true ↔
    t.partialPayment = false ∧ needOutput t = false := by
  rcases t with ⟨n,m,p,g,k,l⟩
  cases p <;> cases g <;> cases k <;> simp [needInput,needOutput]

theorem unused_iff : unused t a = false ↔ ∀ i, t.maximum = some i → i = a.pay := by
  cases x : t.maximum <;> simp [unused,x]

theorem ok : (finish t a v rem).code = 0 ↔ Complete t a := by
  unfold Complete StepTotal.valid StepTotal.fits
  rw [← unused_iff,finish]
  simp only [Bool.and_eq_true]
  (repeat' split) <;> simp_all [success,failure,short] <;> try omega
  by_cases eq : a.get = t.target <;> simp_all

theorem retained : (finish t a v rem).sandbox = some v ↔ Complete t a := by
  rw [← ok,finish]
  (repeat' split) <;> simp [success,failure,short]

theorem amount (pass : Complete t a) : finish t a v rem = success a v rem := by
  obtain ⟨⟨p,g⟩,le,out,part,inp⟩ := pass
  rw [finish,if_neg (not_or.mpr ⟨Nat.not_le_of_gt g,Nat.not_le_of_gt p⟩),
    if_neg (Nat.not_lt_of_ge le),if_neg (fun h => h.1 (out h.2)),if_neg
      (fun h => h.1 (h.2.2.trans (part h.2.1 h.2.2).symm)),if_neg]
  simp only [Bool.and_eq_true]
  exact fun h => Bool.false_ne_true ((unused_iff.mpr (inp h.1)).symm.trans h.2)

theorem published (pass : Complete t a) :
    publish base (finish t a v rem) = ⟨0,a,v,[]⟩ := by rw [amount pass]; rfl

theorem rejected (no : ¬ Complete t a) :
    let z := publish base (finish t a v rem)
    z.view = base ∧ z.removable = rem ∧ z.code ≠ 0 ∧
    (z.code = 101 ∧ z.amount = a ∨
      (z.code = 128 ∨ z.code = -193) ∧ z.amount = ⟨0,0⟩) := by
  have off : (finish t a v rem).code ≠ 0 := fun h => no (ok.mp h)
  simp only [publish,if_neg off]
  unfold finish at off ⊢
  (repeat' split) <;> simp_all [failure,short,success]

end XRPL.FlowFinish
