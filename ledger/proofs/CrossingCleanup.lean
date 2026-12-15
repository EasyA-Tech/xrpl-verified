import Crossing

/-! Stale offer deletion is attempted in the primary sandbox before the
    cancellation sandbox. A returned failure code does not stop the loop. -/
namespace XRPL.CrossingCleanup
open Crossing
open Activation (Rules)
open OfferCreate (Packet)
variable {a : Call} {as bs : List Call} {es : List Stale}
  {r : Rules} {x : Packet} {m : Math} {f : Facts} {p : Plan} {z : Reply}

def regular : Removal → Bool
  | .absent | .code _ => true
  | .peekFailure | .exception => false

def Normal (es : List Stale) :=
  ∀ e ∈ es, regular e.primary = true ∧ regular e.cancel = true

def observed (a : Call) : Option Attempt :=
  match a.result with
  | .absent | .peekFailure => none
  | .exception => some ⟨a.index,a.primary,none⟩
  | .code n => some ⟨a.index,a.primary,some n⟩

def observedSide (side : Bool) (e : Stale) :=
  observed ⟨e.index,side,if side then e.primary else e.cancel⟩

def accepted (side : Bool) (e : Stale) : Option Nat :=
  if (if side then e.primary else e.cancel) = .code 0 then some e.index else none

def successful (side : Bool) (a : Attempt) :=
  if a.primary = side ∧ a.status = some 0 then some a.index else none

theorem scan_iff : (scan as).stopped = false ↔ ∀ a ∈ as, regular a.result = true := by
  induction as with
  | nil => simp [scan]
  | cons a as ih => cases h : a.result <;> simp [scan,h,regular,ih]

theorem normal : (scan (calls es)).stopped = false ↔ Normal es := by
  rw [scan_iff]
  simp [calls,Normal]
  constructor
  · intro h e he
    exact ⟨h _ e he (.inl rfl),h _ e he (.inr rfl)⟩
  · rintro h a e he (rfl|rfl)
    · exact (h e he).1
    · exact (h e he).2

theorem complete (good : ∀ a ∈ as, regular a.result = true) :
    (scan as).attempts = as.filterMap observed := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp good
    cases h : a.result <;> simp [h,regular] at yes <;> simp [scan,h,observed,ih rest]

theorem first_exception (good : ∀ b ∈ as, regular b.result = true)
    (bad : regular a.result = false) :
    scan (as ++ a::bs) = ⟨as.filterMap observed ++ (observed a).toList,true⟩ := by
  induction as with
  | nil => cases h : a.result <;> simp [h,regular] at bad <;> simp [scan,h,observed]
  | cons b as ih =>
    obtain ⟨yes,rest⟩ := List.forall_mem_cons.mp good
    cases h : b.result <;> simp [h,regular] at yes <;> simp [scan,h,observed,ih rest]

theorem stopped (h : (scan as).stopped = true) :
    ∃ pre b tail, as = pre ++ b::tail ∧ (∀ a ∈ pre, regular a.result = true) ∧
      regular b.result = false ∧
      (scan as).attempts = pre.filterMap observed ++ (observed b).toList := by
  induction as with
  | nil => contradiction
  | cons b rest ih =>
    cases g : regular b.result with
    | false => exact ⟨[],b,rest,rfl,by simp,g,congrArg Sweep.attempts
        (first_exception (as := []) (bs := rest) (by simp) g)⟩
    | true =>
      have later : (scan rest).stopped = true := by
        cases e : b.result <;> simp [e,regular] at g <;> simpa [scan,e] using h
      obtain ⟨pre,c,tail,rfl,good,bad,_⟩ := ih later
      have ok : ∀ a ∈ b::pre, regular a.result = true := List.forall_mem_cons.mpr ⟨g,good⟩
      exact ⟨b::pre,c,tail,rfl,ok,bad,congrArg Sweep.attempts
        (first_exception (bs := tail) ok bad)⟩

theorem attempts (started : plan r x m f = .ok p) (answered : f.response = some z) :
    (run r x m f).attempts = (scan (calls z.removable)).attempts := by
  simp [run,started,invoke,answered]

theorem targets (started : plan r x m f = .ok p) (answered : f.response = some z) :
    (run r x m f).targets = z.removable.map Stale.index := by
  simp [run,started,invoke,answered]

theorem called (started : plan r x m f = .ok p) (answered : f.response = some z)
    (ok : Normal z.removable) :
    (run r x m f).attempts = (calls z.removable).filterMap observed := by
  rw [attempts started answered,complete (scan_iff.mp (normal.mpr ok))]

theorem abort (started : plan r x m f = .ok p) (answered : f.response = some z)
    (bad : ¬ Normal z.removable) :
    (run r x m f).cross = unchanged x 144 := by
  have yes : (scan (calls z.removable)).stopped = true := by
    cases h : (scan (calls z.removable)).stopped
    · exact (bad (normal.mp h)).elim
    · rfl
  simp [run,started,invoke,answered,yes]

theorem sides (side : Bool) (es : List Stale) :
    ((calls es).filterMap observed).filter (fun a => a.primary == side) =
      es.filterMap (observedSide side) := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    rw [calls,List.flatMap_cons,List.filterMap_append,List.filter_append]
    rw [calls] at ih
    rw [ih]
    cases side <;> cases h : e.primary <;> cases k : e.cancel <;>
      simp [observed,observedSide,h,k]

theorem each (side : Bool) (es : List Stale) :
    ((calls es).filterMap observed).filterMap (successful side) =
      es.filterMap (accepted side) := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    rw [calls,List.flatMap_cons,List.filterMap_append,List.filterMap_append]
    rw [calls] at ih
    rw [ih]
    cases side <;> cases h : e.primary <;> cases k : e.cancel <;>
      simp [List.filterMap_cons,observed,successful,accepted,h,k] <;> split <;> simp_all

theorem drops_eq (started : plan r x m f = .ok p) (answered : f.response = some z)
    (ok : Normal z.removable) (side : Bool) :
    drops (run r x m f) side = z.removable.filterMap (accepted side) := by
  change (run r x m f).attempts.filterMap (successful side) = _
  rw [called started answered ok,each]

theorem drops_iff (started : plan r x m f = .ok p) (answered : f.response = some z)
    (ok : Normal z.removable) (side : Bool) (i : Nat) :
    i ∈ drops (run r x m f) side ↔
      ∃ e ∈ z.removable, e.index = i ∧ (if side then e.primary else e.cancel) = .code 0 := by
  rw [drops_eq started answered ok,List.mem_filterMap]
  simp [accepted,and_comm (b := _ = i)]

theorem trace_sublist (as : List Call) :
    (scan as).attempts.Sublist (as.filterMap observed) := by
  induction as with
  | nil => exact .refl _
  | cons a as ih =>
    cases h : a.result <;> simp [scan,h,observed] <;> exact ih

theorem accepted_sublist (es : List Stale) (side : Bool) :
    (es.filterMap (accepted side)).Sublist (es.map Stale.index) := by
  induction es with
  | nil => exact .refl _
  | cons e es ih =>
    by_cases ok : (if side then e.primary else e.cancel) = .code 0
    · rw [List.filterMap_cons_some (show accepted side e = some e.index by simp [accepted,ok])]
      exact ih.cons₂ _
    · rw [List.filterMap_cons_none (show accepted side e = none by simp [accepted,ok])]
      exact ih.cons _

theorem ordered (r : Rules) (x : Packet) (m : Math) (f : Facts) (side : Bool) :
    (drops (run r x m f) side).Sublist (run r x m f).targets := by
  cases h : plan r x m f with
  | error c => simp [run,h,drops]
  | ok p =>
    cases e : f.response with
    | none => simp [run,h,invoke,e,drops]
    | some z =>
      change ((run r x m f).attempts.filterMap (successful side)).Sublist _
      rw [attempts h e,targets h e]
      have filter := (trace_sublist (calls z.removable)).filterMap (successful side)
      rw [each] at filter
      exact filter.trans (accepted_sublist _ _)

theorem unique (side : Bool) (distinct : (run r x m f).targets.Nodup) :
    (drops (run r x m f) side).Nodup := (ordered _ _ _ _ side).nodup distinct

end XRPL.CrossingCleanup
