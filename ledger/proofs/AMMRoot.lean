import AMMNumber

/-! The root2 control loop over rounded decimal operations.
    A bounded evaluation reports none on a negative radicand or
    insufficient iterations. Returning traces do not require a bound. -/
namespace XRPL.AMMRoot
open ClawAmount (Decimal)
open AMMNumber

def evenUp (e : Int) : Int := if e % 2 ≠ 0 then e+1 else e

def powerOf (c : Context) (x : Decimal) :=
  evenUp (x.exponent + digits c.scale + 1)

def scaled (c : Context) (x : Decimal) :=
  shift x (-(powerOf c x))

def guess (c : Context) (f : Decimal) :=
  let d := number c.scale 105 2
  let a0 := number c.scale 18 1
  let a1 := number c.scale 144 2
  let a2 := number c.scale 60 1 true
  op c .div (op c .add (op c .mul (op c .add (op c .mul a2 f) a1) f) a0) d

def next (c : Context) (f x : Decimal) :=
  op c .div (op c .add x (op c .div f x)) (number c.scale 2 0)

def stops (prev x y : Decimal) : Bool := y == x || y == prev

def loop (c : Context) (f : Decimal) : Nat → Decimal → Decimal → Option Decimal
  | 0,_,_ => none
  | n+1,prev,x =>
    let y := next c f x
    if stops prev x y then some y else loop c f n x y

def run (c : Context) (x : Decimal) (n : Nat) : Option Decimal :=
  if x == one c.scale then some x
  else if less x zero then none
  else if x == zero then some x
  else
    let f := scaled c x
    (loop c f n zero (guess c f)).map fun y => shift y (powerOf c x / 2)

def root2 (c : Context) (x : Decimal) := run c x c.math.fuel

/-- Executed iterations, including the final test. A two-cycle returns
    the newly computed estimate, even if its predecessor differs. -/
inductive Trace (c : Context) (f : Decimal) : Decimal → Decimal → Nat → Decimal → Prop
  | halt (prev x : Decimal) (stop : next c f x = x ∨ next c f x = prev) :
      Trace c f prev x 1 (next c f x)
  | more {prev x out : Decimal} {n : Nat}
      (cont : next c f x ≠ x ∧ next c f x ≠ prev)
      (tail : Trace c f x (next c f x) n out) : Trace c f prev x (n+1) out

def Returns (c : Context) (x z : Decimal) : Prop :=
  x = one c.scale ∧ z = x ∨
    x ≠ one c.scale ∧ less x zero = false ∧
    ((x = zero ∧ z = x) ∨ (x ≠ zero ∧ ∃ n y,
      Trace c (scaled c x) zero (guess c (scaled c x)) n y ∧
      z = shift y (powerOf c x / 2)))

variable {c : Context} {f prev x y z out : Decimal} {n k : Nat}

theorem even_up (e : Int) :
    e ≤ evenUp e ∧ evenUp e ≤ e+1 ∧ 2*(evenUp e/2) = evenUp e := by
  unfold evenUp; split <;> omega

theorem scale_bounds (c : Context) (x : Decimal)
    (lo : -32768 ≤ x.exponent) (hi : x.exponent ≤ 32768) :
    -32768 ≤ x.exponent - powerOf c x ∧ x.exponent - powerOf c x < 32768 ∧
    -16384 ≤ powerOf c x / 2 ∧ powerOf c x / 2 ≤ 16394 := by
  unfold powerOf
  have up := even_up (x.exponent + digits c.scale + 1)
  have log : digits c.scale = 15 ∨ digits c.scale = 18 := by unfold digits; split <;> simp
  omega

theorem stops_iff : stops prev x y = true ↔ y = x ∨ y = prev := by simp [stops]

theorem positive_steps (trace : Trace c f prev x k out) : 0 < k := by
  cases trace <;> omega

theorem sound (yes : loop c f n prev x = some out) :
    ∃ k, k ≤ n ∧ Trace c f prev x k out := by
  induction n generalizing prev x with
  | zero => simp [loop] at yes
  | succ n ih =>
    by_cases stop : stops prev x (next c f x) = true
    · simp [loop,stop] at yes
      subst out
      exact ⟨1,by omega,.halt _ _ (stops_iff.mp stop)⟩
    simp [loop,stop] at yes
    obtain ⟨j,small,t⟩ := ih yes
    exact ⟨j+1,by omega,.more (not_or.mp (mt stops_iff.mpr stop)) t⟩

theorem complete (trace : Trace c f prev x k out) (enough : k ≤ n) :
    loop c f n prev x = some out := by
  induction trace generalizing n with
  | halt prev x stop =>
    cases n with
    | zero => omega
    | succ => simp [loop,stops_iff.mpr stop]
  | more cont tail ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [loop]
      simp only [stops_iff,not_or.mpr cont,if_false]
      exact ih (by omega)

theorem loop_iff : loop c f n prev x = some out ↔
    ∃ k, k ≤ n ∧ Trace c f prev x k out :=
  ⟨sound,fun ⟨_,le,t⟩ => complete t le⟩

theorem trace_unique (a : Trace c f prev x n y) (b : Trace c f prev x k z) :
    y = z :=
  Option.some.inj ((complete a (Nat.le_max_left n k)).symm.trans
    (complete b (Nat.le_max_right n k)))

theorem loop_more (done : loop c f n prev x = some y) (more : n ≤ k) :
    loop c f k prev x = some y := by
  obtain ⟨_,bound,trace⟩ := sound done
  exact complete trace (Nat.le_trans bound more)

theorem more_fuel (ok : run c x n = some y) (le : n ≤ k) : run c x k = some y := by
  unfold run at ok ⊢
  split at ok <;> rename_i a
  · rw [if_pos a]; exact ok
  rw [if_neg a]
  split at ok <;> rename_i b
  · contradiction
  rw [if_neg b]
  split at ok <;> rename_i d
  · rw [if_pos d]; exact ok
  rw [if_neg d]
  obtain ⟨out,worked,rfl⟩ := Option.map_eq_some.mp ok
  exact Option.map_eq_some.mpr ⟨out,loop_more worked le,rfl⟩

theorem run_iff :
    run c x n = some z ↔ x = one c.scale ∧ z = x ∨
      x ≠ one c.scale ∧ less x zero = false ∧
      ((x = zero ∧ z = x) ∨ (x ≠ zero ∧ ∃ k y,
        k ≤ n ∧ Trace c (scaled c x) zero (guess c (scaled c x)) k y ∧
        z = shift y (powerOf c x / 2))) := by
  by_cases exactOne : x = one c.scale
  · simp [run,exactOne]
    exact eq_comm
  cases bad : less x zero
  · by_cases exactZero : x = zero
    · subst x
      simp [run,exactOne,bad]
      exact eq_comm
    simp only [run,beq_iff_eq,exactOne,exactZero,bad,if_false,Bool.false_eq_true,
      Ne,false_and,false_or,not_false_eq_true,
      true_and]
    constructor
    · intro done
      obtain ⟨out,worked,rfl⟩ := Option.map_eq_some.mp done
      obtain ⟨k,le,t⟩ := sound worked
      exact ⟨k,out,le,t,rfl⟩
    rintro ⟨k,out,le,t,rfl⟩
    exact Option.map_eq_some.mpr ⟨out,complete t le,rfl⟩
  simp [run,bad,exactOne]

theorem returns_iff : Returns c x z ↔ ∃ n, run c x n = some z := by
  constructor
  · rintro (one|⟨ne,ok,zeroCase|⟨nz,k,out,t,eq⟩⟩)
    · exact ⟨0,run_iff.mpr (.inl one)⟩
    · exact ⟨0,run_iff.mpr (.inr ⟨ne,ok,.inl zeroCase⟩)⟩
    exact ⟨k,run_iff.mpr (.inr ⟨ne,ok,.inr ⟨nz,k,out,Nat.le_refl _,t,eq⟩⟩)⟩
  rintro ⟨n,ok⟩
  rcases run_iff.mp ok with one|⟨ne,ok,zeroCase|⟨nz,k,out,_,t,eq⟩⟩
  · exact .inl one
  · exact .inr ⟨ne,ok,.inl zeroCase⟩
  exact .inr ⟨ne,ok,.inr ⟨nz,k,out,t,eq⟩⟩

theorem returns_unique (a : Returns c x y) (b : Returns c x z) : y = z := by
  obtain ⟨n,left⟩ := returns_iff.mp a
  obtain ⟨k,right⟩ := returns_iff.mp b
  exact Option.some.inj ((more_fuel left (Nat.le_max_left n k)).symm.trans
    (more_fuel right (Nat.le_max_right n k)))

theorem root_returned (eq : root2 c x = some y) : Returns c x y :=
  returns_iff.mpr ⟨c.math.fuel,eq⟩

theorem root_adequate (done : (root2 c x).isSome = true) :
    root2 c x = some y ↔ Returns c x y := by
  refine ⟨root_returned,?_⟩
  intro trace
  obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp done
  rw [← returns_unique (root_returned hit) trace,hit]

theorem root_zero (c : Context) : root2 c zero = some zero := by
  by_cases h : zero = one c.scale
  · exact run_iff.mpr (.inl ⟨h,rfl⟩)
  exact run_iff.mpr (.inr ⟨h,irrefl zero,.inl ⟨rfl,rfl⟩⟩)

theorem root_one (c : Context) : root2 c (one c.scale) = some (one c.scale) :=
  run_iff.mpr (.inl ⟨rfl,rfl⟩)

end XRPL.AMMRoot
