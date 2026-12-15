import CrossingRequest
import CrossingCleanup

/-! Residual calculation and the distinction between engine status
    and transaction status. -/
namespace XRPL.CrossingResidual
open Crossing
open CrossingCleanup (Normal)
open CrossingPrice (Launch Failed Unfunded)
open OfferCreate (Packet Amount flag)
open OfferDecision (Cross)
open Activation (Rules)
variable {r : Rules} {x : Packet} {m : Math} {f : Facts} {p : Plan}
  {z : Reply} {rate : Nat} {c : Cross} {a : Amount}

def debit (m : Math) (rate : Nat) (z : Reply) : Option Amount :=
  if rate = one then some z.actualIn else m.net z.actualIn rate

def Sell (x : Packet) (m : Math) (rate : Nat) (z : Reply) (c : Cross) :=
  ∃ net after output, debit m rate z = some net ∧
    m.minus x.gets (castAsset net x.gets.asset) = some after ∧
    let rem := clamp (castAsset after x.gets.asset)
    m.sell rem (m.quality x.pays x.gets) x.pays.asset = some output ∧
    c = ⟨0,castAsset output x.pays.asset,rem⟩

def Buy (x : Packet) (m : Math) (z : Reply) (c : Cross) :=
  ∃ after input, m.minus x.pays (castAsset z.actualOut x.pays.asset) = some after ∧
    let rem := clamp (castAsset after x.pays.asset)
    m.buy rem (m.quality x.pays x.gets) x.gets.asset = some input ∧
    c = ⟨0,rem,castAsset input x.gets.asset⟩

theorem sell_iff (mode : flag x 0x80000 = true) :
    scale x m rate z = some c ↔ Sell x m rate z c := by
  by_cases charge : rate = one <;>
    simp only [scale,mode,charge,if_true,if_false,Option.bind_eq_bind,
      Option.bind_eq_some,Option.pure_def,Option.some.injEq,debit,Sell]
  all_goals
    constructor
    · rintro ⟨net,get,after,sub,out,divide,eq⟩
      exact ⟨net,after,out,get,sub,divide,eq.symm⟩
    · rintro ⟨net,after,out,get,sub,divide,eq⟩
      exact ⟨net,get,after,sub,out,divide,eq.symm⟩

theorem buy_iff (mode : flag x 0x80000 = false) :
    scale x m rate z = some c ↔ Buy x m z c := by
  simp only [scale,mode,Bool.false_eq_true,if_false,Option.bind_eq_bind,
    Option.bind_eq_some,Option.pure_def,Option.some.injEq,Buy]
  constructor
  · rintro ⟨after,sub,input,mul,eq⟩
    exact ⟨after,input,sub,mul,eq.symm⟩
  · rintro ⟨after,input,sub,mul,eq⟩
    exact ⟨after,sub,input,mul,eq.symm⟩

theorem clamp_asset (a : Amount) :
    (clamp a).asset = a.asset ∧ (clamp a).negative = false ∧
    signed (clamp a) = max 0 (signed a) := by
  cases neg : a.negative with
  | true =>
    have no : ¬0 < signed a := by simp [CrossingRequest.positive,Amount.positive,neg]
    rw [clamp,if_pos neg,Int.max_eq_left (Int.not_lt.mp no)]
    simp [signed,clear]
  | false =>
    have pos : 0 ≤ signed a := by
      rw [signed]
      simp only [neg,Bool.false_eq_true,if_false]
      exact Int.ofNat_nonneg _
    simp [clamp,neg,Int.max_eq_right pos]

theorem scaled (h : scale x m rate z = some c) :
    c.code = 0 ∧ c.pays.asset = x.pays.asset ∧ c.gets.asset = x.gets.asset ∧
    (if flag x 0x80000 then c.gets.negative else c.pays.negative) = false := by
  cases mode : flag x 0x80000 with
  | true =>
    obtain ⟨_,after,_,_,_,_,rfl⟩ := (sell_iff mode).mp h
    exact ⟨rfl,rfl,(clamp_asset _).1,(clamp_asset _).2.1⟩
  | false =>
    obtain ⟨after,_,_,_,rfl⟩ := (buy_iff mode).mp h
    exact ⟨rfl,(clamp_asset _).1,rfl,(clamp_asset _).2.1⟩

def Completed (x : Packet) (m : Math) (f : Facts) (p : Plan) (z : Reply) :=
  z.code ≠ 0 ∨ ∃ a, f.finish = some a ∧
    ((!p.allow && !a.positive) = true ∨ ∃ c, scale x m p.rate z = some c)

def Success (r : Rules) (x : Packet) (m : Math) (f : Facts) :=
  ∃ p z, Launch r x m f p ∧ f.response = some z ∧ Normal z.removable ∧ Completed x m f p z

theorem complete_iff : (residual x m f p z).code = 0 ↔ Completed x m f p z := by
  by_cases fail : z.code ≠ 0
  · simp [Completed,residual,fail,unchanged]
  cases finish : f.finish with
  | none => simp [Completed,residual,fail,finish,unchanged]
  | some a =>
    simp only [Completed,residual,fail,finish,if_false,false_or,Option.some.injEq,
      exists_eq_left']
    split
    · next g => simp [g]
    next g =>
      simp only [g,false_or]
      cases e : scale x m p.rate z with
      | none => simp [unchanged]
      | some c => simp [(scaled e).1]

theorem success_iff : (run r x m f).cross.code = 0 ↔ Success r x m f := by
  simp only [Success,← CrossingPrice.launch_iff]
  cases h : plan r x m f with
  | error n =>
    rcases (CrossingPrice.error_iff n).mp h with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [run,h,unchanged]
  | ok p =>
    cases e : f.response with
    | none => simp [run,h,invoke,e,unchanged]
    | some z =>
      cases g : (scan (calls z.removable)).stopped <;>
        simp [run,h,invoke,e,← CrossingCleanup.normal,g,unchanged,complete_iff]

theorem cleanup (started : plan r x m f = .ok p) (reply : f.response = some z)
    (ok : Normal z.removable) : (run r x m f).cross = residual x m f p z := by
  simp [run,started,invoke,reply,CrossingCleanup.normal.mpr ok]

theorem path_failure (started : plan r x m f = .ok p) (reply : f.response = some z)
    (ok : Normal z.removable) (failed : z.code ≠ 0) :
    (run r x m f).cross = unchanged x 0 := by
  rw [cleanup started reply ok,residual,if_pos failed]

theorem exhausted (started : plan r x m f = .ok p) (reply : f.response = some z)
    (ok : Normal z.removable) (success : z.code = 0) (finish : f.finish = some a)
    (restricted : p.allow = false) (empty : a.positive = false) :
    (run r x m f).cross = ⟨0,clear x.pays,clear x.gets⟩ := by
  simp [cleanup started reply ok,residual,success,finish,restricted,empty]

theorem after_scale (started : plan r x m f = .ok p) (reply : f.response = some z)
    (ok : Normal z.removable) (success : z.code = 0) (finish : f.finish = some a)
    (left : p.allow = true ∨ a.positive = true) :
    (run r x m f).cross = (scale x m p.rate z).getD (unchanged x 144) := by
  rcases left with live|pos <;>
    simp_all only [cleanup started reply ok,residual,success,finish,ne_eq,not_true_eq_false,
      if_false,Bool.not_true,Bool.false_and,Bool.and_false,Bool.false_eq_true]

def Shape (x : Packet) (c : Cross) :=
  c.pays.asset = x.pays.asset ∧ c.gets.asset = x.gets.asset ∧
  (c.code = 0 ∨ c = unchanged x 144)

theorem shape : Shape x (residual x m f p z) := by
  by_cases fail : z.code ≠ 0
  · simp [Shape,residual,fail,unchanged]
  cases e : f.finish with
  | none => simp [Shape,residual,fail,e,unchanged]
  | some a =>
    simp only [residual,fail,if_false,e]
    split
    · exact ⟨rfl,rfl,.inl rfl⟩
    cases h : scale x m p.rate z with
    | none => exact ⟨rfl,rfl,.inr rfl⟩
    | some c =>
      obtain ⟨code,pay,get,_⟩ := scaled h
      exact ⟨pay,get,.inl code⟩

theorem invoked (started : plan r x m f = .ok p) : Shape x (run r x m f).cross := by
  cases reply : f.response with
  | none => simp [run,started,invoke,reply,Shape,unchanged]
  | some z =>
    by_cases yes : Normal z.removable
    · rw [cleanup started reply yes]; exact shape
    · rw [CrossingCleanup.abort started reply yes]; exact ⟨rfl,rfl,.inr rfl⟩

theorem assets :
    (run r x m f).cross.pays.asset = x.pays.asset ∧
    (run r x m f).cross.gets.asset = x.gets.asset := by
  cases started : plan r x m f with
  | ok p => exact ⟨(invoked started).1,(invoked started).2.1⟩
  | error c => simp [run,started,unchanged]

theorem unfunded_iff : (run r x m f).cross.code = 103 ↔ Unfunded x f := by
  have eq : plan r x m f = .error 103 ↔ Unfunded x f := by
    simp [CrossingPrice.error_iff]
  rw [← eq]
  cases h : plan r x m f with
  | error c => simp [run,h,unchanged]
  | ok p =>
    rcases (invoked h).2.2 with code|code <;> simp [code,unchanged]

theorem failure (bad : (run r x m f).cross.code ≠ 0) :
    ((run r x m f).cross = unchanged x 103 ∨ (run r x m f).cross = unchanged x 144) := by
  cases h : plan r x m f with
  | error c =>
    rcases (CrossingPrice.error_iff c).mp h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [run,h]
  | ok p => exact .inr ((invoked h).2.2.resolve_left bad)

theorem internal_iff : (run r x m f).cross.code = 144 ↔
    ¬ Unfunded x f ∧ ¬ Success r x m f := by
  rw [← unfunded_iff (r := r) (m := m),← success_iff]
  by_cases fail : (run r x m f).cross.code ≠ 0
  · rcases failure fail with eq|eq <;> simp [eq,unchanged]
  · omega

end XRPL.CrossingResidual
