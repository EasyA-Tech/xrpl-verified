import Std

/-!
Exact integer arithmetic for XRPLF/rippled 3.5.0,
fc46e966d221aea0b78d9d3088c5c0be4151b79f.
The scope is the integer XRP/MPT ratio routine, selected order-book and
endpoint computations. This file does not model the floating IOU type.
-/
namespace XRPL.Exchange

abbrev parity : Int := 1000000000
abbrev maxAmount : Int := 9223372036854775807
abbrev minAmount : Int := -9223372036854775808
abbrev maxRate : Int := 4294967295

/-- The signed intermediate prior to conversion. Division truncates toward zero.
    The caller checks the denominator before computing this expression. -/
def rounded (amt num den : Int) (up : Bool) : Int :=
  let m := amt * num
  let q := m.tdiv den
  if m.tmod den ≠ 0 then
    if amt < 0 then (if up then q else q - 1)
    else (if up then q + 1 else q)
  else q

abbrev down (amt num den : Int) := rounded amt num den false
abbrev up (amt num den : Int) := rounded amt num den true

inductive RatioResult where
  | zeroDenominator
  | overflow
  | convert (value : Int)
  deriving Repr, DecidableEq

/-- Both headers check the upper bound before calling convert_to. No
    semantics for out-of-range narrowing is built into the model. -/
def mulRatio (a n d : Int) (roundUp : Bool) : RatioResult :=
  if d = 0 then .zeroDenominator
  else
    let r := rounded a n d roundUp
    if r > maxAmount then .overflow else .convert r

theorem remainder_bounds (a : Int) {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    -d < (a * n).tmod d ∧ (a * n).tmod d < d ∧
    (a < 0 → (a * n).tmod d ≤ 0) ∧ (0 ≤ a → 0 ≤ (a * n).tmod d) := by
  have low := Int.tmod_lt_of_pos (-(a * n)) hd
  rw [Int.neg_tmod] at low
  refine ⟨by omega, Int.tmod_lt_of_pos _ hd, ?_, ?_⟩
  · intro ha
    have hp := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a ≤ 0) hn
    have ht := Int.tmod_nonneg d (by omega : 0 ≤ -(a * n))
    rw [Int.neg_tmod] at ht
    omega
  · intro ha
    exact Int.tmod_nonneg d (Int.mul_nonneg ha hn)

theorem floor_bounds (a : Int) {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    down a n d * d ≤ a * n ∧ a * n < (down a n d + 1) * d := by
  obtain ⟨hl, hu, hneg, hpos⟩ := remainder_bounds a hn hd
  have he := Int.tdiv_add_tmod (a * n) d
  rw [Int.mul_comm d] at he
  simp only [down, rounded, Bool.false_eq_true, if_false]
  split
  · split
    · simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
      omega
    · simp only [Int.add_mul, Int.one_mul]
      omega
  · simp only [Int.add_mul, Int.one_mul]
    omega

theorem ceil_bounds (a : Int) {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    (up a n d - 1) * d < a * n ∧ a * n ≤ up a n d * d := by
  obtain ⟨hl, hu, hneg, hpos⟩ := remainder_bounds a hn hd
  have he := Int.tdiv_add_tmod (a * n) d
  rw [Int.mul_comm d] at he
  simp only [up, rounded, if_true]
  split
  · split
    · simp only [Int.sub_mul, Int.one_mul]
      omega
    · simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
      omega
  · simp only [Int.sub_mul, Int.one_mul]
    omega

theorem floor_greatest (a y : Int) {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    y ≤ down a n d ↔ y * d ≤ a * n := by
  obtain ⟨hl, hh⟩ := floor_bounds a hn hd
  constructor
  · intro h
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h (by omega)) hl
  · intro h
    have h' := Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt h hh) (by omega)
    omega

theorem ceil_least (a y : Int) {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    up a n d ≤ y ↔ a * n ≤ y * d := by
  obtain ⟨hl, hh⟩ := ceil_bounds a hn hd
  constructor
  · intro h
    exact Int.le_trans hh (Int.mul_le_mul_of_nonneg_right h (by omega))
  · intro h
    have h' := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le hl h) (by omega)
    omega

theorem rounding_gap (a n d : Int) :
    up a n d = down a n d ∨ up a n d = down a n d + 1 := by
  simp only [up, down, rounded, Bool.false_eq_true, if_false, if_true]
  split <;> (repeat' split) <;> omega

theorem parity_identity (a : Int) (flag : Bool) : rounded a parity parity flag = a := by
  have hd : 0 < parity := by decide
  have hn : 0 ≤ parity := by decide
  have he := (floor_greatest a a hn hd).mpr (Int.le_refl _)
  have hu := (ceil_least a a hn hd).mpr (Int.le_refl _)
  have hg := rounding_gap a parity parity
  cases flag
  · change down a parity parity = a
    omega
  · change up a parity parity = a
    omega


abbrev wide : Int := 39614081257132168796771975168 -- 2^95

theorem wide_product {a n : Int} (ha : minAmount ≤ a ∧ a ≤ maxAmount)
    (hn : 0 ≤ n ∧ n ≤ maxRate) :
    -wide < a * n ∧ a * n < wide := by
  have lo := Int.mul_le_mul_of_nonneg_right ha.1 hn.1
  have hi := Int.mul_le_mul_of_nonneg_right ha.2 hn.1
  unfold minAmount maxAmount maxRate wide at *
  omega

theorem wide_rounding {a n d : Int} (flag : Bool)
    (ha : minAmount ≤ a ∧ a ≤ maxAmount) (hn : 0 ≤ n ∧ n ≤ maxRate) (hd : 0 < d) :
    -wide ≤ rounded a n d flag ∧ rounded a n d flag ≤ wide := by
  obtain ⟨hlo, hhi⟩ := wide_product ha hn
  have h₁ : -wide ≤ down a n d := by
    apply (floor_greatest a _ hn.1 hd).mpr
    unfold wide at *
    omega
  have h₂ : up a n d ≤ wide := by
    apply (ceil_least a _ hn.1 hd).mpr
    unfold wide at *
    omega
  have hg := rounding_gap a n d
  cases flag
  · change -wide ≤ down a n d ∧ down a n d ≤ wide
    omega
  · change -wide ≤ up a n d ∧ up a n d ≤ wide
    omega

theorem ratio_nonnegative {a n d : Int} (flag : Bool) (ha : 0 ≤ a) (hn : 0 ≤ n) (hd : 0 < d) :
    0 ≤ rounded a n d flag := by
  have h : 0 ≤ down a n d := (floor_greatest a 0 hn hd).mpr (by
    rw [Int.zero_mul]
    exact Int.mul_nonneg ha hn)
  have hg := rounding_gap a n d
  cases flag
  · exact h
  · change 0 ≤ up a n d
    omega

theorem convert_in_range {a n d v : Int} {flag : Bool} (ha : 0 ≤ a) (hn : 0 ≤ n) (hd : 0 < d)
    (h : mulRatio a n d flag = .convert v) :
    0 ≤ v ∧ v ≤ maxAmount ∧ v = rounded a n d flag := by
  have hr := ratio_nonnegative flag ha hn hd
  unfold mulRatio at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · cases h
      exact ⟨hr, by omega, rfl⟩

/-- Integer transfer-rate conversion in BookStep and MPTEndpointStep. -/
def charge (out rate : Int) := up out rate parity
def deliverable (funds rate : Int) := down funds parity rate

theorem within_budget (out funds : Int) {rate : Int} (hr : 0 < rate) :
    charge out rate ≤ funds ↔ out ≤ deliverable funds rate := by
  unfold charge deliverable
  rw [ceil_least _ _ (by omega : 0 ≤ rate) (by decide : 0 < parity),
    floor_greatest _ _ (by decide : 0 ≤ parity) hr]

theorem maximum_delivery (funds : Int) {rate : Int} (hr : 0 < rate) :
    charge (deliverable funds rate) rate ≤ funds ∧
    funds < charge (deliverable funds rate + 1) rate := by
  constructor
  · exact (within_budget _ _ hr).mpr (Int.le_refl _)
  · have h := within_budget (deliverable funds rate + 1) funds hr
    omega

theorem charge_monotone {x y rate : Int} (hr : 0 < rate) (hxy : x ≤ y) :
    charge x rate ≤ charge y rate := by
  apply (within_budget _ _ hr).mpr
  exact Int.le_trans hxy ((within_budget _ _ hr).mp (Int.le_refl _))

theorem charge_overflow_iff (out : Int) {rate : Int} (hr : 0 < rate) :
    mulRatio out rate parity true = .overflow ↔ deliverable maxAmount rate < out := by
  have h := within_budget out maxAmount hr
  unfold charge up at h
  simp only [mulRatio, show parity ≠ 0 by decide, if_false]
  split <;> simp <;> omega

theorem rate_at_least_parity {funds rate : Int} (hf : 0 ≤ funds) (hr : parity ≤ rate) :
    0 ≤ deliverable funds rate ∧ deliverable funds rate ≤ funds := by
  have pos : 0 < rate := by unfold parity at hr; omega
  refine ⟨ratio_nonnegative false hf (by decide : 0 ≤ parity) pos, ?_⟩
  have hl := (floor_bounds funds (by decide : 0 ≤ parity) pos).1
  exact Int.le_of_mul_le_mul_right
    (Int.le_trans hl (Int.mul_le_mul_of_nonneg_left hr hf)) pos

/-- A clipped MPT offer with any positive rate. The owner charge is recomputed
    from the output, including integer rounding, as in BookStep.cpp:926–969. -/
theorem clipped_offer {out funds rate : Int} (hf : 0 ≤ funds) (bound : funds ≤ maxAmount)
    (hr : parity ≤ rate) (clip : mulRatio out rate parity true = .overflow ∨ funds < charge out rate) :
    let actual := deliverable funds rate
    actual < out ∧ 0 ≤ actual ∧ actual ≤ maxAmount ∧
    0 ≤ charge actual rate ∧ charge actual rate ≤ funds ∧ funds < charge (actual + 1) rate ∧
    mulRatio funds parity rate false = .convert actual ∧
    mulRatio actual rate parity true = .convert (charge actual rate) := by
  have pos : 0 < rate := by unfold parity at hr; omega
  have high : funds < charge out rate := by
    rcases clip with h | h
    · have a := (charge_overflow_iff out pos).mp h
      have b := within_budget out maxAmount pos
      omega
    · exact h
  have h := within_budget out funds pos
  obtain ⟨hn, hu⟩ := rate_at_least_parity hf hr
  obtain ⟨afford, top⟩ := maximum_delivery funds pos
  have nonneg : 0 ≤ charge (deliverable funds rate) rate :=
    ratio_nonnegative true hn (by omega) (by decide)
  refine ⟨by omega, hn, by omega, nonneg, afford, top, ?_, ?_⟩
  · have fit : ¬ rounded funds parity rate false > maxAmount := by
      change ¬ deliverable funds rate > maxAmount
      omega
    simp [mulRatio, show rate ≠ 0 by omega, fit, deliverable, down]
  · have fit : ¬ rounded (deliverable funds rate) rate parity true > maxAmount := by
      change ¬ charge (deliverable funds rate) rate > maxAmount
      omega
    simp [mulRatio, show parity ≠ 0 by decide, fit, charge, up]


/-- With no discount, the cost rounded up buys precisely the requested number
    of indivisible units. This is stronger than the budget inequality alone. -/
theorem reverse_forward (out : Int) {rate : Int} (hr : parity ≤ rate) :
    deliverable (charge out rate) rate = out := by
  have pos : 0 < rate := by unfold parity at hr; omega
  have left := (within_budget out (charge out rate) pos).mp (Int.le_refl _)
  have price : (charge out rate - 1) * parity < out * rate :=
    (ceil_bounds out (by omega : 0 ≤ rate) (by decide : 0 < parity)).1
  have next : out + 1 ≤ deliverable (charge out rate) rate ↔
      (out + 1) * rate ≤ charge out rate * parity :=
    floor_greatest _ _ (by decide) pos
  rw [Int.sub_mul, Int.one_mul] at price
  rw [Int.add_mul, Int.one_mul] at next
  omega

def reverseAmount (request available rate : Int) :=
  min (min request available) (deliverable maxAmount rate)

theorem reverse_optimal (request available x : Int) {rate : Int} (hr : 0 < rate) :
    x ≤ reverseAmount request available rate ↔
      x ≤ request ∧ x ≤ available ∧ charge x rate ≤ maxAmount := by
  rw [within_budget _ _ hr]
  unfold reverseAmount
  omega

theorem forward_fits {funds rate : Int} (hf : 0 ≤ funds) (bound : funds ≤ maxAmount)
    (hr : parity ≤ rate) :
    mulRatio funds parity rate false = .convert (deliverable funds rate) := by
  obtain ⟨_, hu⟩ := rate_at_least_parity hf hr
  have pos : 0 < rate := by unfold parity at hr; omega
  have fit : ¬ rounded funds parity rate false > maxAmount := by
    change ¬ deliverable funds rate > maxAmount
    omega
  simp [mulRatio, show rate ≠ 0 by omega, fit, deliverable, down]

/-- Positive-liquidity branch of MPTEndpointStep::revImp and forward
    arithmetic at the same rate, with the same available amount. -/
theorem mpt_endpoint {request available rate : Int}
    (req : 0 ≤ request) (avail : 0 < available) (hr : parity ≤ rate) :
    let x := reverseAmount request available rate
    let cost := charge x rate
    0 ≤ x ∧ x ≤ request ∧ x ≤ available ∧ 0 ≤ cost ∧ cost ≤ maxAmount ∧
    mulRatio maxAmount parity rate false = .convert (deliverable maxAmount rate) ∧
    mulRatio x rate parity true = .convert cost ∧
    mulRatio cost parity rate false = .convert x := by
  let x := reverseAmount request available rate
  have pos : 0 < rate := by unfold parity at hr; omega
  have hx : 0 ≤ x := by
    have he := (rate_at_least_parity (by decide : 0 ≤ maxAmount) hr).1
    unfold x reverseAmount
    omega
  obtain ⟨hq, hb, hc⟩ := (reverse_optimal request available x pos).mp (Int.le_refl _)
  have hn : 0 ≤ charge x rate := ratio_nonnegative true hx (by omega) (by decide)
  refine ⟨hx, hq, hb, hn, hc, forward_fits (by decide) (Int.le_refl _) hr, ?_, ?_⟩
  · change mulRatio x rate parity true = .convert (charge x rate)
    have fit : ¬ rounded x rate parity true > maxAmount := by
      change ¬ charge x rate > maxAmount
      omega
    simp [mulRatio, show parity ≠ 0 by decide, fit, charge, up]
  · have h := forward_fits hn hc hr
    rw [reverse_forward _ hr] at h
    exact h

/-- XRP endpoint projection. The hook-adjusted balance, effective reserve
    and the result of accountSend are inputs. -/
def liquid (balance reserve : Int) := if balance < reserve then 0 else balance - reserve

def xrpEndpoint (isLast sent : Bool) (balance reserve requested : Int) : Int × Int :=
  let x := if isLast then requested else min (liquid balance reserve) requested
  if sent then (x, x) else (0, 0)

def validForward (isLast : Bool) (cache : Option Int) (balance reserve x : Int) : Bool × Int :=
  match cache with
  | none => (false, 0)
  | some _ =>
    if !isLast && decide (liquid balance reserve < x) then (false, liquid balance reserve)
    else (true, x)

theorem xrp_source {balance reserve requested : Int}
    (hb : 0 ≤ balance) (hr : 0 ≤ reserve) (hq : 0 ≤ requested) :
    let p := xrpEndpoint false true balance reserve requested
    p.1 = p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ requested ∧ p.1 ≤ balance ∧
    min balance reserve ≤ balance - p.1 ∧
    (∀ x, x ≤ requested → min balance reserve ≤ balance - x → x ≤ p.1) := by
  simp only [xrpEndpoint, Bool.false_eq_true, if_false, if_true, liquid]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro x hx hy; split <;> omega) | (split <;> omega)

theorem xrp_replay (isLast : Bool) (balance reserve requested : Int) :
    let x := (xrpEndpoint isLast true balance reserve requested).1
    validForward isLast (some x) balance reserve x = (true, x) ∧
    xrpEndpoint isLast true balance reserve x = (x, x) := by
  cases isLast <;> simp [xrpEndpoint, validForward]
  all_goals omega

theorem valid_forward_iff (isLast : Bool) (cache : Option Int) (balance reserve x : Int) :
    (validForward isLast cache balance reserve x).1 = true ↔
      cache.isSome = true ∧ (isLast = true ∨ x ≤ liquid balance reserve) := by
  cases cache <;> cases isLast <;> simp [validForward]
  split <;> simp_all <;> omega

theorem xrp_failed_send (isLast : Bool) (balance reserve requested : Int) :
    xrpEndpoint isLast false balance reserve requested = (0, 0) := by rfl


/-! Finite traces of successful integer fills, with an explicit nonnegative
send maximum. Inputs and outputs are separately accumulated in exact units.
No assumption is made about how a strand is ranked or discovered. -/

structure Fill where
  input : Nat
  output : Nat
  deriving Repr

def sumBy (field : Fill → Nat) : List Fill → Nat
  | [] => 0
  | f :: fs => field f + sumBy field fs

theorem sumBy_perm (field : Fill → Nat) {fs gs : List Fill} (h : fs.Perm gs) :
    sumBy field fs = sumBy field gs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumBy, ih]
  | swap => simp only [sumBy]; omega
  | trans _ _ h k => exact h.trans k

/-- Each selected fill respects both remaining amounts. A no-fill retry
    contributes nothing to the lists and can be projected out. -/
inductive Fills : Nat → Nat → List Fill → Nat → Nat → Prop where
  | stop (i o : Nat) : Fills i o [] i o
  | take {i o ri ro : Nat} {f : Fill} {fs : List Fill}
      (haveInput : 0 < i) (progress : 0 < f.output)
      (spent : f.input ≤ i) (delivered : f.output ≤ o)
      (rest : Fills (i - f.input) (o - f.output) fs ri ro) :
      Fills i o (f :: fs) ri ro

theorem fill_totals {i o ri ro : Nat} {fs : List Fill} (h : Fills i o fs ri ro) :
    sumBy Fill.input fs + ri = i ∧ sumBy Fill.output fs + ro = o ∧ fs.length ≤ o - ro := by
  induction h with
  | stop => simp [sumBy]
  | take _ progress spent delivered _ ih =>
    simp only [sumBy, List.length_cons]
    omega

theorem sorted_totals {i o ri ro : Nat} {fs is os : List Fill} (h : Fills i o fs ri ro)
    (hi : fs.Perm is) (ho : fs.Perm os) :
    sumBy Fill.input is + ri = i ∧ sumBy Fill.output os + ro = o := by
  rw [← sumBy_perm _ hi, ← sumBy_perm _ ho]
  exact ⟨(fill_totals h).1, (fill_totals h).2.1⟩

inductive Crossing where | no | yes | sell deriving DecidableEq, Repr
inductive Verdict where | success | partialPath | dry | exception deriving DecidableEq, Repr

/-- StrandFlow.h's final checks once aggregate additions have returned values.
    In the branches testing remaining input, a send maximum is present. -/
def verdict (mode : Crossing) (allowPartial fixed : Bool) (req actual remIn : Nat) : Verdict :=
  if actual ≠ req ∧ actual > req then .exception
  else if actual ≠ req ∧ allowPartial = false ∧
      (mode = .no ∨ (fixed = true ∧ mode ≠ .sell)) then .partialPath
  else if actual ≠ req ∧ allowPartial = true ∧ actual = 0 then .dry
  else if mode ≠ .no ∧ allowPartial = false ∧
      (fixed = false ∨ mode = .sell) ∧ remIn ≠ 0 then .partialPath
  else .success

theorem partial_success (mode : Crossing) (fixed : Bool) {req actual remIn : Nat} (hq : 0 < req) :
    verdict mode true fixed req actual remIn = .success ↔ 0 < actual ∧ actual ≤ req := by
  simp [verdict]
  (repeat' split) <;> simp <;> omega

theorem full_payment (fixed : Bool) (req actual remIn : Nat) :
    verdict .no false fixed req actual remIn = .success ↔ actual = req := by
  simp [verdict]
  (repeat' split) <;> simp <;> omega

theorem buy_fill_or_kill (req actual remIn : Nat) :
    verdict .yes false true req actual remIn = .success ↔ actual = req := by
  simp [verdict]
  (repeat' split) <;> simp <;> omega

theorem sell_fill_or_kill (fixed : Bool) (req actual remIn : Nat) :
    verdict .sell false fixed req actual remIn = .success ↔ actual ≤ req ∧ remIn = 0 := by
  simp [verdict]
  (repeat' split) <;> simp <;> omega

theorem legacy_buy_fill_or_kill (req actual remIn : Nat) :
    verdict .yes false false req actual remIn = .success ↔ actual ≤ req ∧ remIn = 0 := by
  simp [verdict]
  (repeat' split) <;> simp <;> omega

theorem payment_trace {i o ri ro : Nat} {fs : List Fill} (h : Fills i o fs ri ro)
    (hq : 0 < o) (allowPartial fixed : Bool)
    (ok : verdict .no allowPartial fixed o (sumBy Fill.output fs) ri = .success) :
    sumBy Fill.input fs ≤ i ∧ 0 < sumBy Fill.output fs ∧ sumBy Fill.output fs ≤ o ∧
    (allowPartial = false → sumBy Fill.output fs = o) := by
  obtain ⟨hi, ho, _⟩ := fill_totals h
  cases allowPartial
  · have he := (full_payment _ _ _ _).mp ok
    exact ⟨by omega, by omega, by omega, fun _ => he⟩
  · obtain ⟨hl, hu⟩ := (partial_success _ _ hq).mp ok
    exact ⟨by omega, hl, hu, by simp⟩


abbrev natLimit : Nat := 9223372036854775807

/-- A successful checked addition on nonnegative integer step amounts
    is equivalent to remaining within the signed 64-bit upper bound. -/
def checkedSum (field : Fill → Nat) : Nat → List Fill → Option Nat
  | acc, [] => some acc
  | acc, f :: fs =>
    if acc + field f ≤ natLimit then checkedSum field (acc + field f) fs else none

theorem checked_sum_exact (field : Fill → Nat) (fs : List Fill) (acc : Nat) (ok : acc ≤ natLimit) :
    checkedSum field acc fs =
    (if acc + sumBy field fs ≤ natLimit then some (acc + sumBy field fs) else none) := by
  induction fs generalizing acc with
  | nil => simp [checkedSum, sumBy, ok]
  | cons f fs ih =>
    rw [checkedSum, sumBy]
    split
    · rename_i h
      rw [ih _ h, Nat.add_assoc]
    · rename_i h
      rw [if_neg (by omega)]

theorem checked_sorted_totals {i o ri ro : Nat} {fs is os : List Fill} (h : Fills i o fs ri ro)
    (hi : fs.Perm is) (ho : fs.Perm os) (bi : i ≤ natLimit) (bo : o ≤ natLimit) :
    checkedSum Fill.input 0 is = some (i - ri) ∧
    checkedSum Fill.output 0 os = some (o - ro) := by
  obtain ⟨hin, hout⟩ := sorted_totals h hi ho
  rw [checked_sum_exact _ _ _ (Nat.zero_le _), checked_sum_exact _ _ _ (Nat.zero_le _)]
  rw [if_pos (by omega), if_pos (by omega)]
  exact ⟨congrArg some (by omega), congrArg some (by omega)⟩

theorem integer_fill_or_kill {i o ri ro : Nat} {fs : List Fill} (h : Fills i o fs ri ro) :
    (verdict .yes false true o (sumBy Fill.output fs) ri = .success ↔ ro = 0) ∧
    (verdict .sell false true o (sumBy Fill.output fs) ri = .success ↔ ri = 0) ∧
    (verdict .yes false false o (sumBy Fill.output fs) ri = .success ↔ ri = 0) := by
  obtain ⟨_, hout, _⟩ := fill_totals h
  rw [buy_fill_or_kill, sell_fill_or_kill, legacy_buy_fill_or_kill]
  omega

-- Small kernel reductions exercise signed direction, overflow, rate clipping,
-- and the difference between the two fill-or-kill cases.
example : mulRatio (-5) 1 2 false = .convert (-3) := by decide
example : mulRatio (-5) 1 2 true = .convert (-2) := by decide
example : mulRatio maxAmount 2 1 false = .overflow := by decide
example : mulRatio 0 1 0 true = .zeroDenominator := by decide
example : deliverable 4 1500000000 = 2 := by decide
example : charge 2 1500000000 = 3 := by decide
example : verdict .yes false true 9 9 2 = .success := by decide
example : verdict .sell false true 9 9 2 = .partialPath := by decide

#print axioms floor_bounds
#print axioms ceil_bounds
#print axioms parity_identity
#print axioms wide_product
#print axioms wide_rounding
#print axioms convert_in_range
#print axioms within_budget
#print axioms maximum_delivery
#print axioms clipped_offer
#print axioms reverse_forward
#print axioms reverse_optimal
#print axioms mpt_endpoint
#print axioms xrp_source
#print axioms xrp_replay
#print axioms valid_forward_iff
#print axioms checked_sorted_totals
#print axioms payment_trace
#print axioms integer_fill_or_kill

end XRPL.Exchange
