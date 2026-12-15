import ApplyPaymentRoute

/-! Exact ordered observations and account effects before the route split. -/
namespace XRPL.ApplyPaymentPrefix
open ApplyPayment
open Activation (Rules)

variable {r : Rules} {x : Packet} {f : Facts} {a k : Nat} {s d : Account}
def Room (f : Facts) := ∃ s, f.src = some s ∧ s.sponsoring ≠ 2^32 - 1
def Ready (x : Packet) (f : Facts) :=
  f.dst.isSome = true ∨ sponsor x = false ∨ Room f
def base (r : Rules) (x : Packet) (f : Facts) : Prefix :=
  ⟨(clean r x f).1,f.src,f.dst,(clean r x f).2,false,false,false,route r x⟩

theorem skipped (no : required r x = false) : clean r x f = (0,[]) := by simp [clean,no]
theorem missing (req : required r x = true) (absent : f.owner = none) :
    clean r x f = (144,[]) := by simp [clean,req,absent]

theorem calls (req : required r x = true) (found : f.owner = some a) :
    (clean r x f).2 =
    (if x.account = a then [] else [x.account]) ++
    (if x.destination = a ∨ x.account = x.destination then [] else [x.destination]) := by
  by_cases src : x.account = a <;> by_cases dst : x.destination = a <;>
    by_cases eq : x.account = x.destination <;> simp_all [clean]

theorem planned (req : required r x = true) (found : f.owner = some a) :
    k ∈ (clean r x f).2 ↔ k ≠ a ∧ (k = x.account ∨ k = x.destination) := by
  rw [calls req found]
  split <;> split <;> simp_all <;> omega

theorem unique (r : Rules) (x : Packet) (f : Facts) :
    (clean r x f).2.Nodup ∧ (clean r x f).2.length ≤ 2 := by
  cases req : required r x
  · simp [skipped req]
  cases got : f.owner with
  | none => simp [missing req got]
  | some a =>
    rw [calls req got]
    split <;> split <;> simp_all

theorem first (req : required r x = true) (found : f.owner = some a)
    (check : x.account ≠ a) (bad : f.senderErr ≠ 0) :
    (clean r x f).1 = f.senderErr := by simp [clean,req,found,check,bad]

theorem second (req : required r x = true) (found : f.owner = some a)
    (pass : x.account ≠ a → f.senderErr = 0)
    (check : x.destination ≠ a) (distinct : x.account ≠ x.destination) :
    (clean r x f).1 = f.destinationErr := by
  by_cases h : x.account = a <;> simp_all [clean]

theorem both (req : required r x = true) (found : f.owner = some a) :
    (clean r x f).1 = 0 ↔
      (x.account ≠ a → f.senderErr = 0) ∧
      (x.destination ≠ a → x.account ≠ x.destination → f.destinationErr = 0) := by
  by_cases src : x.account = a <;> by_cases dst : x.destination = a <;>
    by_cases eq : x.account = x.destination <;> simp_all [clean,CommonStages.ite_eq_iff]

theorem unchanged (bad : (clean r x f).1 ≠ 0) : prepare r x f = base r x f := by
  simp [prepare,bad,base]

theorem existing (pass : (clean r x f).1 = 0) (old : f.dst = some d) :
    prepare r x f = {(base r x f) with updated := true} := by
  simp [base,prepare,old,pass]

theorem absent (pass : (clean r x f).1 = 0) (old : f.dst = none) :
    prepare r x f = create x f (base r x f) := by
  simp [base,prepare,old,pass]

theorem plain (pass : (clean r x f).1 = 0) (old : f.dst = none) (no : sponsor x = false) :
    prepare r x f = ⟨0,f.src,some {sequence := f.sequence},(clean r x f).2,
      false,true,false,route r x⟩ := by
  rw [absent pass old]
  simp [create,no,base,pass]

theorem sponsored (pass : (clean r x f).1 = 0) (old : f.dst = none) (yes : sponsor x = true)
    (source : f.src = some s) (ok : s.sponsoring ≠ 2^32 - 1) :
    prepare r x f = ⟨0,some {s with sponsoring := s.sponsoring + 1},
      some {sequence := f.sequence,sponsor := some x.account},
      (clean r x f).2,true,true,false,route r x⟩ := by
  rw [absent pass old]
  simp [create,yes,base,pass,source,ok]

theorem no_source (pass : (clean r x f).1 = 0) (old : f.dst = none) (yes : sponsor x = true)
    (missing : f.src = none) :
    prepare r x f = {(base r x f) with code := -192} := by
  simp [absent pass old,create,yes,missing]

theorem full (pass : (clean r x f).1 = 0) (old : f.dst = none) (yes : sponsor x = true)
    (source : f.src = some s) (cap : s.sponsoring = 2^32 - 1) :
    prepare r x f = {(base r x f) with code := 144} := by
  simp [absent pass old,create,yes,source,cap]

theorem pass_iff :
    (prepare r x f).code = 0 ↔ (clean r x f).1 = 0 ∧ Ready x f := by
  by_cases pass : (clean r x f).1 = 0
  · cases old : f.dst with
    | some d => simp [existing pass old,base,pass,Ready,old]
    | none =>
      cases yes : sponsor x
      · simp [plain pass old yes,pass,Ready,yes]
      cases source : f.src with
      | none => simp [no_source pass old yes source,Ready,Room,old,yes,source]
      | some s =>
        by_cases cap : s.sponsoring = 2^32 - 1
        · simp [full pass old yes source cap,Ready,Room,old,yes,source,cap]
        simp [sponsored pass old yes source cap,pass,Ready,Room,source,cap]
  simp [unchanged pass,base,pass]

theorem projections (r : Rules) (x : Packet) (f : Facts) :
    (prepare r x f).cleanup = (clean r x f).2 ∧
    (prepare r x f).route = route r x := by
  unfold prepare create
  dsimp only
  (repeat' split) <;> exact ⟨rfl,rfl⟩

theorem failed (bad : (prepare r x f).code ≠ 0) :
    prepare r x f = {(base r x f) with code := (prepare r x f).code} := by
  unfold prepare at *
  unfold create base at *
  dsimp only at *
  (repeat' split at bad) <;> simp_all

theorem edits (pass : (prepare r x f).code = 0) :
    (prepare r x f).updated = f.dst.isSome ∧ (prepare r x f).inserted = f.dst.isNone ∧
    (prepare r x f).sponsored = (f.dst.isNone && sponsor x) ∧
    (prepare r x f).dst.isSome = true := by
  obtain ⟨h,ready⟩ := pass_iff.mp pass
  cases old : f.dst with
  | some d => simp [existing h old,base,old]
  | none =>
    cases flag : sponsor x
    · simp [plain h old flag]
    simp [Ready,flag,old,Room] at ready
    obtain ⟨s,src,room⟩ := ready
    simp [sponsored h old flag src room]

end XRPL.ApplyPaymentPrefix
