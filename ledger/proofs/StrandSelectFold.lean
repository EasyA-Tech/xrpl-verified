import StepPolicyQuality

/-! Debt-threaded quality upper bounds and average-quality functions. -/
namespace XRPL.StrandSelectFold
open StepPolicyQuality (Debt parity)

abbrev Step (α : Type) := Debt → Option α × Debt

def scan {α : Type} (compose : α → α → α) (acc : Option α) (dir : Debt) :
    List (Step α) → Option α
  | [] => acc
  | s :: ss =>
    match s dir with
    | (none,_) => none
    | (some q,d) => scan compose (some (acc.elim q (fun a => compose a q))) d ss

def upper (compose : Nat → Nat → Nat) (steps : List (Step Nat)) : Option Nat :=
  scan compose (some parity) .issues steps

def curve {α : Type} (combine : α → α → α) (steps : List (Step α)) : Option α :=
  scan combine none .issues steps

theorem upper_empty (f : Nat → Nat → Nat) : upper f [] = some parity := rfl

theorem curve_empty {α : Type} (f : α → α → α) : curve f [] = none := rfl

variable {α : Type} {dir next out : Debt} {steps tail : List (Step α)} {values : List α}
    {op : α → α → α} {acc : Option α} {s : Step α}

def read (d : Debt) : List (Step α) → Option (List α × Debt)
  | [] => some ([],d)
  | step :: rest =>
    match step d with
    | (none,_) => none
    | (some q,e) => (read e rest).map (fun (xs,f) => (q :: xs,f))

theorem length (h : read dir steps = some (values,out)) : values.length = steps.length := by
  induction steps generalizing dir values with
  | nil => simp [read] at h; simp [← h.1]
  | cons x xs ih =>
    rw [read] at h
    split at h
    · contradiction
    next q d eq =>
      cases rd : read d xs with
      | none => simp [rd] at h
      | some v =>
        obtain ⟨vs,e⟩ := v
        simp [rd] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ih rd]

theorem append (h : read dir steps = some (values,next)) :
    read dir (steps ++ tail) = (read next tail).map (fun (xs,d) => (values ++ xs,d)) := by
  induction steps generalizing dir values with
  | nil =>
    simp [read] at h
    obtain ⟨rfl,rfl⟩ := h
    cases eq : read dir tail <;> simp [eq]
  | cons x xs ih =>
    rw [read] at h
    split at h
    · contradiction
    next q d eq =>
      cases rd : read d xs with
      | none => simp [rd] at h
      | some v =>
        obtain ⟨vs,e⟩ := v
        simp [rd] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [read,eq,ih rd,Function.comp_def]

theorem absent_iff :
    read dir steps = none ↔
    ∃ pre s post vs d, steps = pre ++ s :: post ∧
      read dir pre = some (vs,d) ∧ (s d).1 = none := by
  constructor
  · induction steps generalizing dir with
    | nil => simp [read]
    | cons s xs ih =>
      intro no
      rw [read] at no
      split at no
      next d eq => exact ⟨[],s,xs,[],dir,rfl,rfl,by rw [eq]⟩
      next q d eq =>
        obtain ⟨pre,t,post,vs,e,a,b,c⟩ := ih (dir := d) (by simpa using no)
        exact ⟨s :: pre,t,post,q :: vs,e,by simp [a],by simp [read,eq,b],c⟩
  · rintro ⟨pre,s,post,vs,d,rfl,h,off⟩
    rw [append h,read]
    cases eq : s d with
    | mk o e =>
      rw [eq] at off
      simp only at off
      rw [off]
      rfl

def reduce (f : α → α → α) (a : Option α) (xs : List α) : Option α :=
  match a,xs with
  | none,[] => none
  | none,q :: qs => some (qs.foldl f q)
  | some n,qs => some (qs.foldl f n)

/-- The accumulator is always the left operand. No associativity is assumed. -/
theorem scan_eq : scan op acc dir steps =
    (read dir steps).bind (fun data => reduce op acc data.1) := by
  induction steps generalizing dir acc with
  | nil => cases acc <;> rfl
  | cons s xs ih =>
    rw [scan,read]
    split
    · rfl
    next q d eq =>
      rw [ih]
      cases read d xs
      · rfl
      next pair => cases pair; cases acc <;> rfl

theorem upper_iff {f : Nat → Nat → Nat} {ss : List (Step Nat)} {q : Nat} :
    upper f ss = some q ↔ ∃ vs d, read .issues ss = some (vs,d) ∧ vs.foldl f parity = q := by
  rw [upper,scan_eq]
  cases read .issues ss with
  | none => simp
  | some pair => cases pair; simp [reduce]

theorem no_bound {f : Nat → Nat → Nat} {ss : List (Step Nat)} :
    upper f ss = none ↔ read .issues ss = none := by
  rw [upper,scan_eq]
  cases read .issues ss with
  | none => simp
  | some pair => cases pair; simp [reduce]

theorem curve_iff {y : α} : curve op steps = some y ↔
    ∃ x xs d, read .issues steps = some (x :: xs,d) ∧ xs.foldl op x = y := by
  rw [curve,scan_eq]
  cases read .issues steps with
  | none => simp
  | some pair =>
    obtain ⟨vs,d⟩ := pair
    cases vs <;> simp [reduce,and_assoc]

theorem no_curve : curve op steps = none ↔ steps = [] ∨ read .issues steps = none := by
  rw [curve,scan_eq]
  cases steps with
  | nil => simp [read,reduce]
  | cons s xs =>
    cases h : read .issues (s :: xs) with
    | none => simp
    | some pair =>
      obtain ⟨vs,d⟩ := pair
      have len := length h
      cases vs <;> simp [reduce] at len ⊢

end XRPL.StrandSelectFold
