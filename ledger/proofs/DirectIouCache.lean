import DirectIouBinary

/-! Exact branch characterization for successful, clamped and exceptional
    cache updates. All comparisons below use IOUAmount operators. -/
namespace XRPL.DirectIouCache
open DirectIou
open IouAmount (Amount Config Error lt sub)

def Wider (old next : Cache) : Prop :=
  next.pay.exponent ≠ old.pay.exponent ∨ old.pay.mantissa = 0 ∨
    wide next.pay.mantissa old.pay.mantissa = true

def Replaced (cfg : Config) (old next : Cache) : Prop :=
  lt old.pay next.pay = true ∧ ∃ x, sub cfg next.pay old.pay = .ok x ∧
    lt tiny x = true ∧ Wider old next

def Clamped (cfg : Config) (old next : Cache) : Prop :=
  lt old.pay next.pay = false ∨ ∃ x, sub cfg next.pay old.pay = .ok x ∧
    (lt tiny x = false ∨ ¬Wider old next)

variable {old next z : Cache} {cfg : Config} {err : Error} {x : Amount}

theorem decision : replace old next x = true ↔ lt tiny x = true ∧ Wider old next := by
  simp [replace,Wider,or_assoc]

theorem rejected : replace old next x = false ↔ lt tiny x = false ∨ ¬Wider old next := by
  rw [← Bool.not_eq_true,decision]
  cases h : lt tiny x <;> simp

theorem update : adjust cfg old next = .ok z ↔
    (Replaced cfg old next ∧ z = next) ∨ (Clamped cfg old next ∧ z = clamp old next) := by
  cases raised : lt old.pay next.pay with
  | false => simp [adjust,raised,Replaced,Clamped];exact eq_comm
  | true =>
    cases diff : sub cfg next.pay old.pay with
    | error => simp [adjust,raised,diff,Replaced,Clamped]
    | ok y =>
      cases large : replace old next y <;>
        simp [adjust,raised,diff,Replaced,Clamped,← decision,← rejected,large] <;> exact eq_comm

theorem failure : adjust cfg old next = .error err ↔
    lt old.pay next.pay = true ∧ sub cfg next.pay old.pay = .error err := by
  cases h : lt old.pay next.pay <;> cases d : sub cfg next.pay old.pay <;>
    simp [adjust,h,d]

theorem retained (h : lt old.pay next.pay = false) :
    adjust cfg old next = .ok (clamp old next) := by simp [adjust,h]

theorem small (h : sub cfg next.pay old.pay = .ok x) (low : lt tiny x = false) :
    adjust cfg old next = .ok (clamp old next) := update.mpr (.inr ⟨.inr ⟨x,h,.inl low⟩,rfl⟩)

theorem wholesale (yes : Replaced cfg old next) : adjust cfg old next = .ok next :=
  update.mpr (.inl ⟨yes,rfl⟩)

theorem threshold (ho : StepNear.Bounded old.pay) (hn : StepNear.Bounded next.pay)
    (nz : old.pay.mantissa ≠ 0) (same : next.pay.exponent = old.pay.exponent) :
    Wider old next ↔ DirectIouBinary.comparison next.pay.mantissa old.pay.mantissa = true := by
  simp [Wider,same,nz,DirectIouBinary.cache hn ho nz]

theorem written (ok : adjust cfg old next = .ok z) :
    z.pay = next.pay ∧ z.redeems = next.redeems ∧
    (z.moved = next.moved ∨ z.moved = old.moved) ∧ (z.get = next.get ∨ z.get = old.get) := by
  rcases update.mp ok with ⟨_,rfl⟩|⟨_,rfl⟩
  · simp
  simp only [clamp]
  (repeat' split) <;> simp

theorem steady (cfg : Config) (z : Cache) : adjust cfg z z = .ok z := by
  have self (x : Amount) : lt x x = false := by
    by_cases h : x.mantissa = 0 <;> simp [lt,h]
  simp [adjust,self,clamp]

end XRPL.DirectIouCache
