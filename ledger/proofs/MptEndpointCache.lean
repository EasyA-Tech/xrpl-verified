import MptEndpointAmount

/-! The forward-cache change threshold and send/create outcomes. -/
namespace XRPL.MptEndpointCache
open MptEndpoint

def Replaced (old next : Cache) (wide : Bool) :=
  old.pay + 1 < next.pay ∧ (old.pay = 0 ∨ wide = true)

def Linked (z : Cache) := z.moved = z.get

def Open (c : Context) (f : Facts) :=
  (c.crossing = true → c.last = true → f.create = 0) ∧ f.send = 0

variable {c : Context} {f : Facts} {old next a : Cache} {wide : Bool} {d : Bool}

theorem update (old next : Cache) (wide : Bool) :
    adjust old next wide = next ∧ Replaced old next wide ∨
      adjust old next wide =
        {next with moved := min next.moved old.moved,get := min next.get old.get} ∧
      ¬ Replaced old next wide := by
  unfold adjust Replaced
  split
  · next h => exact .inl ⟨rfl,by omega,h.2.2⟩
  · next h => exact .inr ⟨rfl,fun v => h ⟨by omega,by omega,v.2⟩⟩

theorem retained (no : ¬ Replaced old next wide) :
    adjust old next wide =
      {next with moved := min next.moved old.moved,get := min next.get old.get} := by
  rcases update old next wide with ⟨_,h⟩|⟨eq,_⟩
  · exact (no h).elim
  · exact eq

theorem raised :
    old.get < (adjust old next wide).get ↔
    Replaced old next wide ∧ old.get < next.get := by
  rcases update old next wide with ⟨eq,h⟩|⟨eq,h⟩ <;> simp [eq,h,Nat.min_le_right]

theorem monotone (bound : next.pay ≤ old.pay) :
    (adjust old next wide).moved ≤ old.moved ∧ (adjust old next wide).get ≤ old.get := by
  rw [retained (by unfold Replaced;omega)]
  exact ⟨Nat.min_le_right _ _,Nat.min_le_right _ _⟩

theorem unchanged (a : Cache) (wide : Bool) : adjust a a wide = a := by
  rw [retained (by unfold Replaced;omega)];simp

theorem cache (old next : Cache) (wide : Bool) :
    let z := adjust old next wide
    z.pay = next.pay ∧ z.redeems = next.redeems ∧ z.moved ≤ next.moved ∧
      z.get ≤ next.get ∧ (Linked old → Linked next → Linked z) := by
  rcases update old next wide with ⟨eq,_⟩|⟨eq,_⟩ <;>
    simp [eq,Linked,Nat.min_le_left] <;> intro x y <;> simp [x,y]

theorem create (c : Context) (f : Facts) (a : Cache) :
    (sendWithCreate c f a).created = true ↔ c.crossing = true ∧ c.last = true := by
  simp [sendWithCreate];split <;> simp_all

theorem sent : (sendWithCreate c f a).sent = some a.moved ↔
    (c.crossing = true → c.last = true → f.create = 0) := by
  simp [sendWithCreate];split <;> simp_all

theorem success : (sendWithCreate c f a).code = 0 ↔ Open c f := by
  simp [sendWithCreate,Open];split <;> simp_all

theorem blocked (bad : ¬Open c f) :
    (sendWithCreate c f a).cache = clear a.redeems := by
  simp [sendWithCreate];split
  · rfl
  next no =>
    have h : f.send ≠ 0 := fun yes => bad ⟨by simpa using no,yes⟩
    simp [h]

theorem accepted (yes : Open c f) (a : Cache) :
    sendWithCreate c f a = ⟨a,c.crossing && c.last,some a.moved,0⟩ := by
  simp only [sendWithCreate,Bool.and_eq_true]
  rw [if_neg (fun h => h.2 (yes.1 h.1.1 h.1.2)),yes.2,if_pos rfl]

theorem outcome (c : Context) (f : Facts) (a : Cache) :
    let z := (sendWithCreate c f a).cache
    z.pay ≤ a.pay ∧ z.moved ≤ a.moved ∧ z.get ≤ a.get ∧ z.redeems = a.redeems ∧
      (Linked a → Linked z) ∧ (z.get ≠ 0 → Open c f) := by
  by_cases ok : Open c f
  · simp [accepted ok,ok]
  · simp [blocked ok,clear,Linked]

end XRPL.MptEndpointCache
