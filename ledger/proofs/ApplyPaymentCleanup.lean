import ApplyPaymentDomain

/-! removeExpired on ordered credential lookups. Directory observations are
    those at the instant of each attempted erase. Partial directory edits on
    a failed erase are outside the returned credential projection. -/
namespace XRPL.ApplyPaymentCleanup
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_1_3 fixCleanup3_4_0)
open CredentialPolicy (Id Time expired)
open CredActions (Row asPolicy UnitOwner unitOwner eraseCode)
open CommonFlight (first)

structure Item where
  id : Id
  row : Option Row
  erase : CredActions.Facts

def stale (t : Time) (i : Item) := i.row.any fun u => expired t (asPolicy u)
def zero (r : Rules) (i : Item) := enabled r fixCleanup3_4_0.id && i.id == 0
def status (i : Item) := (i.row.map fun u => eraseCode u i.erase).getD 0

def attempt (r : Rules) (t : Time) (i : Item) := !zero r i && stale t i
def err (r : Rules) (t : Time) (i : Item) : Int :=
  if zero r i then 144 else
  if stale t i && enabled r fixCleanup3_1_3.id then status i else 0

def visited (r : Rules) (t : Time) : List Item → List Item
  | [] => []
  | i :: xs => i :: if err r t i = 0 then visited r t xs else []

def tried (r : Rules) (t : Time) (xs : List Item) :=
  (visited r t xs).filter (attempt r t)

def removed (r : Rules) (t : Time) (xs : List Item) :=
  (tried r t xs).filter fun i => status i == 0

def releases (r : Rules) (t : Time) (xs : List Item) : List UnitOwner :=
  (removed r t xs).filterMap fun i => i.row.map unitOwner

def result (r : Rules) (t : Time) (xs : List Item) :=
  first (xs.map (err r t))

def dropped (t : Time) (i : Item) := stale t i && status i == 0

/-- Consulted only after the sweep completes. -/
def after (t : Time) (xs : List Item) : List Row :=
  xs.filterMap fun i => if dropped t i then none else i.row

def verify (r : Rules) (t : Time) (xs : List Item) : Int :=
  if result r t xs ≠ 0 then result r t xs else
  if (after t xs).any Row.accepted then 0 else if xs.any (stale t) then 148 else 139

def cleanup (r : Rules) (t : Time) (xs : List Item) : Int :=
  if result r t xs ≠ 0 then result r t xs else if xs.any (stale t) then 148 else 0

def Normal (r : Rules) (t : Time) (xs : List Item) :=
  ∀ i ∈ xs, zero r i = false ∧ (stale t i = true → status i = 0)

def before (xs : List Item) := xs.filterMap (fun i => i.row.map asPolicy)

variable {r : Rules} {t : Time} {xs ys : List Item} {i : Item} {a : Row}

theorem stop : err r t i = 0 ↔ zero r i = false ∧
    (stale t i = true → enabled r fixCleanup3_1_3.id = true → status i = 0) := by
  simp [err,CommonStages.ite_eq_iff]

theorem done : result r t xs = 0 ↔ ∀ i ∈ xs, err r t i = 0 := by
  simp [result,CommonFlight.first_iff]

theorem normal (ok : Normal r t xs) : result r t xs = 0 :=
  done.mpr fun i mem => stop.mpr ⟨(ok i mem).1,fun h _ => (ok i mem).2 h⟩

theorem strict (strict : enabled r fixCleanup3_1_3.id = true) :
    result r t xs = 0 ↔ Normal r t xs := by simp [done,stop,Normal,strict]

theorem complete (h : result r t xs = 0) : visited r t xs = xs := by
  rw [done] at h
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    simp [visited,h.1,ih h.2]

theorem first_error (h : result r t xs = 0) (bad : err r t i ≠ 0) :
    result r t (xs ++ i::ys) = err r t i ∧ visited r t (xs ++ i::ys) = xs ++ [i] := by
  constructor
  · rw [result,List.map_append,List.map_cons]
    exact CommonFlight.first_failure _ _ _ bad (CommonFlight.first_iff _ |>.mp h)
  rw [done] at h
  induction xs with
  | nil => simp [visited,bad]
  | cons j xs ih =>
    rw [List.forall_mem_cons] at h
    simp [visited,h.1,ih h.2]

theorem issued (mem : i ∈ removed r t xs) :
    ∃ u, i.row = some u ∧ expired t (asPolicy u) = true ∧
      CredActions.erase i.row i.erase = ⟨0,none,some (unitOwner u),none⟩ := by
  obtain ⟨m,ok⟩ := List.mem_filter.mp mem
  have h := (List.mem_filter.mp m).2
  cases e : i.row with
  | none => simp [attempt,stale,e] at h
  | some u =>
    simp [status,e] at ok
    simp [attempt,stale,e] at h
    exact ⟨u,rfl,h.2,CredActions.erased ok⟩

theorem exact (ok : Normal r t xs) :
    removed r t xs = xs.filter (stale t) := by
  unfold removed tried
  rw [complete (normal ok),List.filter_filter]
  apply List.filter_congr
  intro i mem
  obtain ⟨z,h⟩ := ok i mem
  cases e : stale t i <;> simp_all [attempt]

theorem release (ok : Normal r t xs) {a : UnitOwner} :
    a ∈ releases r t xs ↔
    ∃ i ∈ xs, ∃ u, i.row = some u ∧ expired t (asPolicy u) = true ∧ unitOwner u = a := by
  rw [releases,exact ok]
  simp only [List.mem_filterMap,List.mem_filter]
  constructor
  · rintro ⟨i,⟨m,h⟩,eq⟩
    cases e : i.row with
    | none => simp [e] at eq
    | some u => exact ⟨i,m,u,e,by simpa [stale,e] using h,by simpa [e] using eq⟩
  rintro ⟨i,m,u,e,q,rfl⟩
  exact ⟨i,⟨m,by simp [stale,e,q]⟩,by simp [e]⟩

theorem retained (ok : Normal r t xs) :
    (after t xs).map asPolicy = DomainAdmission.remains t (before xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [Normal,List.forall_mem_cons] at ok
    have tail := ih ok.2
    unfold after before DomainAdmission.remains at *
    simp [dropped,stale] at tail
    cases e : i.row with
    | none => simp [dropped,stale,e,tail]
    | some u =>
      cases a : expired t (asPolicy u)
      · simp [dropped,stale,e,a,tail]
      have good := ok.1.2 (by simp [stale,e,a])
      simp [dropped,stale,e,a,good,tail]

theorem found (t : Time) (xs : List Item) :
    xs.any (stale t) = (before xs).any (expired t) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold before at *
    cases e : i.row <;> simp [stale,e,← ih]

theorem domain (ok : Normal r t xs) :
    verify r t xs = DomainAdmission.verify t (before xs) := by
  rw [verify,if_neg (fun h => h (normal ok)),DomainAdmission.verify,← retained ok,
    List.any_map,found]
  rfl

theorem clean : cleanup r t xs = 0 ↔ result r t xs = 0 ∧ xs.any (stale t) = false := by
  simp [cleanup,CommonStages.ite_eq_iff]

theorem deposit (ok : Normal r t xs) :
    cleanup r t xs = 148 ↔ ∃ i ∈ xs, stale t i = true := by
  simp [cleanup,normal ok,CommonStages.ite_eq_iff,List.any_eq_true]

end XRPL.ApplyPaymentCleanup
