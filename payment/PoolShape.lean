import PoolSelect

namespace XRPL.PoolShape
open PoolFlow PoolSelect
open PoolOffer (Offer Pair)
variable {p : Pool} {c : Context} {f : Facts} {b a : Pair} {q : Nat}
  {clob : Option Nat} {o : Offer}

def Shape (p : Pool) (c : Context) (b : Pair) (o : Offer) :=
  o.ki = p.ki ∧ o.ko = p.ko ∧ o.owner = p.owner ∧ o.fee = p.fee ∧
    o.multi = c.multi ∧ o.balances = b

theorem made (u : Pair) (q : Nat) : Shape p c b (create p c b u q) := by
  simp [Shape,create]

theorem bound (m : largest p c f b = some o) :
    Shape p c b o ∧ IouAmount.lt o.amounts.get b.get = true ∧ o.quality = f.quality b := by
  obtain ⟨y,_,_,lt,x,_,rfl⟩ := maximum.mp m
  exact ⟨made _ _,lt,rfl⟩

theorem source (pass : get p c f b clob = some (some o)) :
    Shape p c b o ∧ (o.quality = f.quality b ∨ o.quality = f.quality o.amounts) := by
  have chosen := (eligible.mp pass).2.2.2.1
  cases many : c.multi
  · cases clob
    · rw [no_book many] at chosen
      exact ⟨(bound chosen).1,.inl (bound chosen).2.2⟩
    rcases (fallback many).mp chosen with ⟨a,_,rfl⟩|⟨_,_,m,_⟩
    · exact ⟨made _ _,.inr rfl⟩
    exact ⟨(bound m).1,.inl (bound m).2.2⟩
  obtain ⟨a,_,_,rfl⟩ := (multiple many).mp chosen
  exact ⟨made _ _,.inr rfl⟩

theorem priced (pass : get p c f b (some q) = some (some o)) (h : c.multi = true) :
    o.quality = f.quality o.amounts ∧ o.quality ≤ q := by
  obtain ⟨a,_,low,rfl⟩ := (multiple h).mp (eligible.mp pass).2.2.2.1
  exact ⟨rfl,low q rfl⟩

theorem no_target (pass : get p c f b none = some (some o)) (h : c.multi = false) :
    IouAmount.lt o.amounts.get b.get = true ∧ o.quality = f.quality b :=
  (bound ((no_book h).symm.trans (eligible.mp pass).2.2.2.1)).2

theorem unavailable (none : f.change b q p.fee = none) (h : c.multi = false) :
    get p c f b (some q) ≠ some (some o) := by
  intro k
  have a := (fallback h).mp (eligible.mp k).2.2.2.1
  simp [none] at a

theorem strict_fallback (pass : get p c f b (some q) = some (some o))
    (no : f.change b q p.fee = some none) (h : c.multi = false) :
    f.fixed = true ∧ f.quality o.amounts < q ∧
      IouAmount.lt o.amounts.get b.get = true ∧ o.quality = f.quality b := by
  rcases (fallback h).mp (eligible.mp pass).2.2.2.1 with ⟨a,k,_⟩|⟨_,fix,m,lt⟩
  · rw [no] at k
    simp at k
  exact ⟨fix,lt,(bound m).2⟩

theorem on_consumption (pass : get p c f b clob = some (some o))
    (use : PoolOffer.consume o a = some (true,true)) :
    c.iters < 30 ∧ positive b = true ∧ positive o.amounts = true ∧
      PoolOffer.fits o a = true := by
  obtain ⟨i,v,_,_,z⟩ := eligible.mp pass
  refine ⟨i,v,z,?_⟩
  cases e : PoolOffer.fits o a <;> simp [PoolOffer.consume,e] at *

end XRPL.PoolShape
