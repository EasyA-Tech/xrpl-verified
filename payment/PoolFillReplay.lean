import PoolPaymentCheck
import PoolSwapSequence

namespace XRPL.PoolFillReplay
open PoolFlow PoolOffer PoolOfferProduct
open PoolSwapFee (digits)
open PoolSwapExact (weight)
open PoolSwapSequence (Reserves live total)
open FlowEngine (Fill)
open PoolDecimalUp (Modern)

structure Market where
  pool : Pool
  facts : Facts
  book : Fill → Option Nat
  account : Nat

def context (m : Market) (n : Nat) : Context := ⟨m.account,false,false,n⟩

def permitted (m : Market) (r : Reserves) (f : Fill) : Bool :=
  let s := m.facts.config.scale
  let x := f.quote.amount.pay
  decide (f.quote.success = true ∧ f.request.multi = false ∧
    (s = .large320 ∨ s = .large330) ∧ m.pool.ki ≠ .iou ∧ m.pool.ko ≠ .iou ∧
    0 < x ∧ 0 < f.quote.amount.get ∧ m.pool.fee ≤ 1000 ∧
    (r.a+x)*r.b < 10^digits s ∧ x*weight m.pool.fee < 10^digits s)

def spent (f : Fill) := amounts f.quote.amount.pay f.quote.amount.get

def matchesOffer (m : Market) (o : Offer) (f : Fill) : Bool :=
  decide (limitIn m.facts.config.scale false o o.amounts (spent f).pay false
    (fun _ _ _ _ _ => none) = some (spent f) ∧ consume o (spent f) = some (true,true))

def step (m : Market) (n : Nat) (r : Reserves) (f : Fill) : Option Reserves :=
  if permitted m r f then
    match PoolFlow.get m.pool (context m n) m.facts (amounts r.a r.b) (m.book f) with
    | some (some o) =>
      if matchesOffer m o f then some ⟨r.a+f.quote.amount.pay,r.b-f.quote.amount.get⟩ else none
    | _ => none
  else none

def replay (m : Market) (r : Reserves) : List Fill → Option Reserves
  | [] => some r
  | f :: fs => (replay m r fs).bind fun v => step m fs.length v f

def Accepted (m : Market) (n : Nat) (r v : Reserves) (f : Fill) : Prop :=
  ∃ o, PoolFlow.get m.pool (context m n) m.facts (amounts r.a r.b) (m.book f) = some (some o) ∧
    PoolOffer.invariant m.facts.config o (spent f) = some true ∧
    PoolOffer.changed m.facts.config o (spent f) = some (amounts v.a v.b)

theorem injective {a b x y : Nat} (eq : amounts a b = amounts x y) : a = x ∧ b = y := by
  simp [amounts,PoolSwap.integral] at eq
  omega

theorem sound {m : Market} {n : Nat} {r v : Reserves} {f : Fill}
    (pos : live r) (hit : step m n r f = some v) :
    n < 30 ∧ live v ∧ v.a = r.a + f.quote.amount.pay ∧ v.b + f.quote.amount.get = r.b ∧
    total r ≤ total v ∧ (0 < m.pool.fee → total r < total v) ∧ Accepted m n r v f := by
  rw [step] at hit
  split at hit
  next enabled =>
    simp only [permitted,decide_eq_true_eq] at enabled
    obtain ⟨_,_,mode,ki,ko,i,_,fee,size,lim⟩ := enabled
    split at hit
    next o found =>
      split at hit
      next quoted =>
        cases hit
        simp only [matchesOffer,decide_eq_true_eq] at quoted
        obtain ⟨k,j,_,rate,multi,bal⟩ := (PoolShape.source found).1
        obtain ⟨pass,y,e,lo,update,_,bound,gt⟩ :=
          PoolOfferCertified.reprice (c := m.facts.config) mode multi
            (by rw [k]; exact ki) (by rw [j]; exact ko) pos.1 pos.2 i
            (by rw [rate]; exact fee) size (by rw [rate]; exact lim) bal quoted.1 quoted.2
        have eq := (injective e).2
        subst y
        rw [rate] at gt
        exact ⟨(PoolSelect.eligible.mp found).1,
          ⟨Nat.add_pos_right _ i,Nat.sub_pos_of_lt lo⟩,rfl,Nat.sub_add_cancel (Nat.le_of_lt lo),
          bound,gt,o,found,pass,update⟩
      · contradiction
    · contradiction
  · contradiction

end XRPL.PoolFillReplay
