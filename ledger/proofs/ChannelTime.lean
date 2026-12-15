import CredentialPolicy

/-! Unsigned 32-bit channel times and settlement deadlines. -/
namespace XRPL.ChannelTime
open CredentialPolicy (Time)

def top : Time := ⟨2^32-1,by decide⟩

def plus (fixed : Bool) (t d : Time) : Time :=
  if fixed then ⟨min (t.val + d.val) top.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) top.isLt⟩
  else ⟨(t.val + d.val) % 2^32, Nat.mod_lt _ (by decide)⟩

def expired (fixed : Bool) (t : Time) : Option Time → Bool
  | none => false
  | some x => if fixed then decide (x.val < t.val) else decide (x.val ≤ t.val)

def done (fixed : Bool) (t : Time) (cancel expiry : Option Time) :=
  expired fixed t cancel || expired fixed t expiry

def deadline (fixed : Bool) (t d : Time) (current : Option Time) :=
  let next := plus fixed t d
  match current with
  | none => next
  | some cur => if cur.val < next.val then cur else next

def permitted (fixed : Bool) (t d : Time) (current : Option Time) : Option Time → Bool
  | none => true
  | some proposed => decide ((deadline fixed t d current).val ≤ proposed.val)

variable {t d c n : Time} {cur cancel : Option Time} {fixed : Bool}

theorem bounded (t d : Time) : t.val ≤ (plus true t d).val ∧
    (plus true t d).val ≤ t.val + d.val := by
  simp [plus, top]
  omega

theorem no_overflow (fits : t.val + d.val < 2^32) :
    (plus fixed t d).val = t.val + d.val := by
  have ok : t.val + d.val ≤ top.val := by unfold top; simp; omega
  cases fixed <;> simp [plus,Nat.mod_eq_of_lt fits,Nat.min_eq_left ok]

theorem overflow (large : 2^32 ≤ t.val + d.val) :
    plus true t d = top ∧ (plus false t d).val = t.val + d.val - 2^32 ∧
      (plus false t d).val < t.val := by
  have hi : top.val ≤ t.val + d.val := by simp [top]; omega
  have modEq : (t.val+d.val) % 2^32 = t.val + d.val - 2^32 := by
    rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega)]
  simp [plus,Nat.min_eq_right hi,modEq]
  omega

theorem equality (fixed : Bool) (t : Time) : expired fixed t (some t) = !fixed := by
  cases fixed <;> simp [expired]

theorem live_iff :
    expired fixed t cur = false ↔
      ∀ x, cur = some x → if fixed then t.val ≤ x.val else t.val < x.val := by
  cases cur <;> cases fixed <;> simp [expired]

theorem expired_iff :
    done fixed t cancel cur = true ↔
      ∃ x, (cancel = some x ∨ cur = some x) ∧
        (if fixed then x.val < t.val else x.val ≤ t.val) := by
  have eq : ∀ a, expired fixed t a = true ↔ ∃ x, a = some x ∧
        (if fixed then x.val < t.val else x.val ≤ t.val) := by
    intro a
    cases a <;> simp [expired] <;> cases fixed <;> simp
  simp [done,eq,or_and_right,exists_or]

theorem no_extension (fixed : Bool) (t d c : Time) :
    (deadline fixed t d (some c)).val = min c.val (plus fixed t d).val := by
  simp [deadline]
  split <;> omega

theorem earliest (fixed : Bool) (t d : Time) (cur : Option Time) :
    (deadline fixed t d cur).val ≤ (plus fixed t d).val ∧
    ∀ c, cur = some c → (deadline fixed t d cur).val ≤ c.val := by
  cases cur <;> simp [no_extension]
  · simp [deadline]
  · omega

theorem may_set : permitted fixed t d cur (some n) = true ↔
    (plus fixed t d).val ≤ n.val ∨ ∃ x, cur = some x ∧ x.val ≤ n.val := by
  cases cur <;> simp [permitted,no_extension,deadline] <;> split <;> omega

theorem delay_guarantee (alive : expired true t cur = false) :
    t.val ≤ (deadline true t d cur).val := by
  have safe := (bounded t d).1
  cases cur with
  | none => exact safe
  | some x =>
    have ok := (live_iff.mp alive) x rfl
    rw [no_extension]
    exact Nat.le_min.mpr ⟨ok,safe⟩

theorem fund_guarantee (alive : expired true t cur = false)
    (good : permitted true t d cur (some n) = true) : t.val ≤ n.val :=
  Nat.le_trans (delay_guarantee alive) (of_decide_eq_true good)

theorem at_top (opt : Option Time) (d : Time) (alive : expired true top opt = false) :
    deadline true top d opt = top := by
  have ok := delay_guarantee (d := d) alive
  apply Fin.ext
  have hi : ∀ x : Time, x.val ≤ top.val := by
    intro x
    simp [top]
    omega
  exact Nat.le_antisymm (hi _) ok


/-- The machine specification detects carry by comparing the low word to the first addend. -/
def carried (fixed : Bool) (t d : Time) : Time :=
  let lo : Time := ⟨(t.val + d.val) % 2^32,Nat.mod_lt _ (by decide)⟩
  if fixed && lo.val < t.val then top else lo

theorem carry_equivalence (fixed : Bool) (t d : Time) : carried fixed t d = plus fixed t d := by
  cases fixed with
  | false => rfl
  | true =>
    by_cases small : t.val + d.val < 2^32
    · apply Fin.ext
      have le : t.val ≤ t.val + d.val := Nat.le_add_right _ _
      rw [no_overflow small]
      simp [carried,Nat.mod_eq_of_lt small,Nat.not_lt.mpr le]
    · have big := overflow (Nat.le_of_not_lt small)
      have lt : (t.val+d.val) % 2^32 < t.val := big.2.2
      simp [carried,lt,big.1]

theorem funding_test (fixed : Bool) (t d n : Time) (opt : Option Time) :
    permitted fixed t d opt (some n) = true ↔
      ¬ n.val < (if (opt.any fun x => decide (x.val < (carried fixed t d).val)) then
        (opt.getD top).val else (carried fixed t d).val) := by
  rw [carry_equivalence]
  cases opt <;> simp [permitted,deadline] <;> split <;> simp_all

end XRPL.ChannelTime
