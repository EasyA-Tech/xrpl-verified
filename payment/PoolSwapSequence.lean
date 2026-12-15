import PoolSwapCertified

namespace XRPL.PoolSwapSequence
open PoolSwap PoolSwapFee PoolSwapExact
open PoolDecimalUp (Modern)
open IouAmount (Scale)

structure Reserves where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def flip (r : Reserves) : Reserves := ⟨r.b,r.a⟩
def total (r : Reserves) := r.a*r.b
def live (r : Reserves) := 0 < r.a ∧ 0 < r.b

/-- Every quote must be an actual result of the executable exact-input model.
    The state change credits all input and delivers exactly the quoted output. -/
inductive Forward (ki ko : Kind) : Reserves → Reserves → Nat → Prop where
  | trade {s : Scale} {a b x y t : Nat}
      (mode : Modern s) (paid : 0 < x) (fee : t ≤ 1000) (asset : ko ≠ .iou)
      (poolSize : a*b < 10^digits s) (paymentSize : x*weight t < 10^digits s)
      (quote : inUnits s ki ko a b x t = some y) :
      Forward ki ko ⟨a,b⟩ ⟨a+x,b-y⟩ t

inductive Step (ki ko : Kind) : Reserves → Reserves → Nat → Prop where
  | left {r v t} (f : Forward ki ko r v t) : Step ki ko r v t
  | right {r v t} (f : Forward ko ki (flip r) (flip v) t) : Step ki ko r v t

inductive Steps (ki ko : Kind) : Reserves → Reserves → List Nat → Prop where
  | empty (r) : Steps ki ko r r []
  | add {r u v t ts} (head : Step ki ko r u t) (tail : Steps ki ko u v ts) :
      Steps ki ko r v (t::ts)

variable {ki ko : Kind} {r v : Reserves} {t : Nat} {ts : List Nat}

theorem forward (p : live r) (f : Forward ki ko r v t) :
    live v ∧ total r ≤ total v ∧ (0 < t → total r < total v) := by
  cases f with
  | trade mode paid fee asset ps xs quote =>
    have h := PoolSwapCertified.invariant mode p.1 p.2 paid fee ps xs asset quote
    refine ⟨?_,h.2.2⟩
    exact ⟨Nat.add_pos_right _ paid,Nat.sub_pos_of_lt h.1⟩

theorem step (p : live r) (h : Step ki ko r v t) :
    live v ∧ total r ≤ total v ∧ (0 < t → total r < total v) := by
  cases h with
  | left f => exact forward p f
  | right f =>
    have ⟨q,b,c⟩ := forward ⟨p.2,p.1⟩ f
    have eq (z : Reserves) : total (flip z) = total z := Nat.mul_comm _ _
    rw [eq,eq] at b c
    exact ⟨⟨q.2,q.1⟩,b,c⟩

theorem sequence (p : live r) (h : Steps ki ko r v ts) :
    live v ∧ total r ≤ total v ∧ (0 < ts.sum → total r < total v) := by
  induction h with
  | empty => exact ⟨p,Nat.le_refl _,fun z => False.elim (Nat.lt_irrefl 0 z)⟩
  | add head _ ih =>
    have ⟨q,u,w⟩ := step p head
    have ⟨l,d,c⟩ := ih q
    refine ⟨l,Nat.le_trans u d,?_⟩
    rw [List.sum_cons]
    omega

theorem closed (p : live r) (h : Steps ki ko r v ts) (same : v.b = r.b) :
    r.a ≤ v.a ∧ (0 < ts.sum → r.a < v.a) := by
  have ⟨_,lo,up⟩ := sequence p h
  unfold total at lo up
  rw [same] at lo up
  exact ⟨Nat.le_of_mul_le_mul_right lo p.2,fun z => Nat.lt_of_mul_lt_mul_right (up z)⟩

theorem withdrawals (p : live r) (h : Steps ki ko r v ts) (a : v.a ≤ r.a) (b : v.b ≤ r.b) :
    r = v ∧ ts.sum = 0 := by
  have ⟨q,lo,up⟩ := sequence p h
  unfold total at lo up
  have le := Nat.mul_le_mul a b
  have h₁ := Nat.le_of_mul_le_mul_right (Nat.le_trans lo (Nat.mul_le_mul_left v.a b)) p.2
  have h₂ := Nat.le_of_mul_le_mul_left (Nat.le_trans lo (Nat.mul_le_mul_right v.b a)) p.1
  have ea := Nat.le_antisymm h₁ a
  have eb := Nat.le_antisymm h₂ b
  exact ⟨by cases r; cases v; congr,by omega⟩

end XRPL.PoolSwapSequence
