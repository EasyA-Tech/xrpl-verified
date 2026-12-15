import OfferCreate
import OfferQuality

/-! Tick selection and adjustment of the non-exact offer side.
    Arithmetic observations refer to successful STAmount operations. -/
namespace XRPL.OfferTick
open OfferCreate (Packet Amount Asset)

def selected (a : Asset) (observed : Option Nat) : Nat :=
  if a.native || a.token then 16 else min 16 (observed.getD 16)

def tick (x : Packet) (paysTick getsTick : Option Nat) : Nat :=
  min (selected x.pays.asset paysTick) (selected x.gets.asset getsTick)

def active (mptV2 : Bool) (quality digits : Nat) : Bool :=
  decide (digits < 16) && !(mptV2 && quality == 0)

inductive Action
  | skip
  | multiply (rounded : Nat)
  | divide (rounded : Nat)
  | unchanged
  deriving Repr, DecidableEq

def action (x : Packet) (mptV2 : Bool) (quality digits : Nat) : Action :=
  if !active mptV2 quality digits then .skip
  else if OfferCreate.flag x 0x80000 then
    if x.pays.asset.token then .unchanged else .multiply (OfferQuality.round quality digits)
  else if x.gets.asset.token then .unchanged else .divide (OfferQuality.round quality digits)

structure Facts where
  paysTick : Option Nat
  getsTick : Option Nat
  quality : Nat
  adjusted : Amount
  rerated : Nat
  deriving Repr, DecidableEq

structure Result where
  pays : Amount
  gets : Amount
  quality : Nat
  stopped : Bool
  deriving Repr, DecidableEq

def update (x : Packet) (a : Amount) : Action → Amount × Amount
  | .multiply _ => ({a with asset := x.pays.asset},x.gets)
  | .divide _ => (x.pays,{a with asset := x.gets.asset})
  | _ => (x.pays,x.gets)

def decision (x : Packet) (mptV2 : Bool) (f : Facts) :=
  action x mptV2 f.quality (tick x f.paysTick f.getsTick)

def finish (x : Packet) (f : Facts) (a : Action) : Result :=
  let (p,g) := update x f.adjusted a
  let stop := a != .skip && (p.mantissa == 0 || g.mantissa == 0)
  let changed := a != .skip && a != .unchanged
  ⟨p,g,if !stop && changed then f.rerated else f.quality,stop⟩

def apply (x : Packet) (mptV2 : Bool) (f : Facts) : Result :=
  finish x f (decision x mptV2 f)

variable {x : Packet} {f : Facts} {v : Bool} {q d : Nat}

theorem active_iff : active v q d = true ↔ d < 16 ∧ (v = true → q ≠ 0) := by
  cases v <;> simp [active]

theorem tick_max (x : Packet) (p g : Option Nat) : tick x p g ≤ 16 := by
  unfold tick selected
  split <;> omega

def candidate (a : Asset) (observed : Option Nat) : Option Nat :=
  if a.native || a.token then none else observed

def reduceTick (n : Nat) (o : Option Nat) :=
  match o with
  | none => n
  | some z => min n z

theorem selection (x : Packet) (p g : Option Nat) :
    tick x p g =
      reduceTick (reduceTick 16 (candidate x.pays.asset p)) (candidate x.gets.asset g) := by
  cases p <;> cases g <;> simp only [tick,selected,candidate,Option.getD_some,Option.getD_none]
  all_goals split <;> split <;> simp only [reduceTick] <;> omega

theorem selection_lower (x : Packet) (p g : Option Nat) {n : Nat} :
    n ≤ tick x p g ↔ n ≤ 16 ∧
      (∀ y, candidate x.pays.asset p = some y → n ≤ y) ∧
      (∀ y, candidate x.gets.asset g = some y → n ≤ y) := by
  rw [selection]
  cases candidate x.pays.asset p <;> cases candidate x.gets.asset g <;>
    simp [reduceTick,Nat.le_min,and_assoc]

theorem selection_used (x : Packet) (p g : Option Nat) :
    let z := tick x p g
    z = 16 ∨ candidate x.pays.asset p = some z ∨ candidate x.gets.asset g = some z := by
  simp only [selection]
  cases candidate x.pays.asset p <;> cases candidate x.gets.asset g <;>
    simp [reduceTick] <;> omega

theorem selected_range (x : Packet) {p g : Option Nat}
    (hp : ∀ z, p = some z → 3 ≤ z) (hg : ∀ z, g = some z → 3 ≤ z) :
    3 ≤ tick x p g ∧ tick x p g ≤ 16 := by
  refine ⟨(selection_lower _ _ _).mpr ⟨by decide,?_,?_⟩,tick_max _ _ _⟩
  · intro y found
    unfold candidate at found
    split at found
    · contradiction
    · exact hp y found
  · intro y found
    unfold candidate at found
    split at found
    · contradiction
    · exact hg y found

theorem skip_iff : action x v q d = .skip ↔ 16 ≤ d ∨ v = true ∧ q = 0 := by
  unfold action
  by_cases h : active v q d = true
  · have ⟨lt,nz⟩ := active_iff.mp h
    simp [h,Nat.not_le.mpr lt]
    split <;> split <;> simp_all
  · rw [if_pos (by simpa using h)]
    by_cases small : d < 16
    · simp [active,small] at h
      simp [h]
    · simp [Nat.le_of_not_lt small]

theorem multiply_iff {w : Nat} : action x v q d = .multiply w ↔
    active v q d = true ∧ OfferCreate.flag x 0x80000 = true ∧ x.pays.asset.token = false ∧
      w = OfferQuality.round q d := by
  cases a : active v q d <;> cases h : OfferCreate.flag x 0x80000 <;>
    cases p : x.pays.asset.token <;> cases g : x.gets.asset.token <;>
      simp [action,a,h,p,g,eq_comm]

theorem divide_iff {w : Nat} : action x v q d = .divide w ↔
    active v q d = true ∧ OfferCreate.flag x 0x80000 = false ∧ x.gets.asset.token = false ∧
      w = OfferQuality.round q d := by
  cases a : active v q d <;> cases h : OfferCreate.flag x 0x80000 <;>
    cases p : x.pays.asset.token <;> cases g : x.gets.asset.token <;>
      simp [action,a,h,p,g,eq_comm]

theorem unchanged_iff : action x v q d = .unchanged ↔
    active v q d = true ∧
      (if OfferCreate.flag x 0x80000 then x.pays.asset.token else x.gets.asset.token) = true := by
  cases a : active v q d <;> cases h : OfferCreate.flag x 0x80000 <;>
    cases p : x.pays.asset.token <;> cases g : x.gets.asset.token <;> simp [action,a,h,p,g]

theorem skipped (h : decision x v f = .skip) : apply x v f = ⟨x.pays,x.gets,f.quality,false⟩ := by
  rw [apply,h]
  rfl

theorem mpt_zero (h : f.quality = 0) :
    apply x true f = ⟨x.pays,x.gets,0,false⟩ := by
  have z : decision x true f = .skip := skip_iff.mpr (.inr ⟨rfl,h⟩)
  rw [skipped z,h]

theorem no_tick (h : tick x f.paysTick f.getsTick = 16) (v : Bool) :
    apply x v f = ⟨x.pays,x.gets,f.quality,false⟩ :=
  skipped (skip_iff.mpr (.inl (Nat.le_of_eq h.symm)))

theorem assets (x : Packet) (v : Bool) (f : Facts) :
    (apply x v f).pays.asset = x.pays.asset ∧ (apply x v f).gets.asset = x.gets.asset := by
  unfold apply
  cases decision x v f <;> exact ⟨rfl,rfl⟩

theorem exact_side (x : Packet) (v : Bool) (f : Facts) :
    (OfferCreate.flag x 0x80000 = true → (apply x v f).gets = x.gets) ∧
    (OfferCreate.flag x 0x80000 = false → (apply x v f).pays = x.pays) := by
  unfold apply
  cases a : decision x v f with
  | skip | unchanged => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | multiply w =>
    have sell := (multiply_iff.mp a).2.1
    exact ⟨fun _ => rfl,by rw [sell]; simp⟩
  | divide w =>
    have buy := (divide_iff.mp a).2.1
    exact ⟨by rw [buy]; simp,fun _ => rfl⟩

theorem token_side (x : Packet) (v : Bool) (f : Facts) :
    (x.pays.asset.token = true → (apply x v f).pays = x.pays) ∧
    (x.gets.asset.token = true → (apply x v f).gets = x.gets) := by
  unfold apply
  cases a : decision x v f with
  | skip | unchanged => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | multiply w =>
    have h := (multiply_iff.mp a).2.2.1
    exact ⟨by rw [h]; simp,fun _ => rfl⟩
  | divide w =>
    have h := (divide_iff.mp a).2.2.1
    exact ⟨fun _ => rfl,by rw [h]; simp⟩

theorem stopped_iff (x : Packet) (v : Bool) (f : Facts) :
    (apply x v f).stopped = true ↔ decision x v f ≠ .skip ∧
      ((apply x v f).pays.mantissa = 0 ∨ (apply x v f).gets.mantissa = 0) := by
  unfold apply
  cases decision x v f <;> simp [finish,update]

theorem nonzero (p : x.pays.mantissa ≠ 0) (g : x.gets.mantissa ≠ 0)
    (go : (apply x v f).stopped = false) :
    (apply x v f).pays.mantissa ≠ 0 ∧ (apply x v f).gets.mantissa ≠ 0 := by
  by_cases h : decision x v f = .skip
  · rw [skipped h]; exact ⟨p,g⟩
  · have no := mt (stopped_iff x v f).mpr (by rw [go]; decide)
    exact not_or.mp (fun eq => no ⟨h,eq⟩)

theorem arithmetic_nonzero (ok : OfferQuality.Bounded f.quality) {w : Nat}
    (use : decision x true f = .multiply w ∨ decision x true f = .divide w) :
    w ≠ 0 ∧ OfferQuality.Bounded w ∧ f.quality ≤ w := by
  have spec : active true f.quality (tick x f.paysTick f.getsTick) = true ∧
      w = OfferQuality.round f.quality (tick x f.paysTick f.getsTick) := by
    rcases use with eq | eq
    · obtain ⟨a,_,_,r⟩ := multiply_iff.mp eq
      exact ⟨a,r⟩
    · obtain ⟨a,_,_,r⟩ := divide_iff.mp eq
      exact ⟨a,r⟩
  rw [spec.2]
  exact ⟨mt (OfferQuality.zero_iff ok).mp ((active_iff.mp spec.1).2 rfl),
    OfferQuality.stays ok _,(OfferQuality.round_bounds ok _).1⟩

end XRPL.OfferTick
