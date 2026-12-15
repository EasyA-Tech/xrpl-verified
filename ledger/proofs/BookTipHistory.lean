import BookTip

/-! Repeated calls with the view supplied after each prior-entry deletion.
    The first false result ends the run and can contain the last erase. -/
namespace XRPL.BookTipHistory
open BookTip

def results (s : Cursor) : List View → List Result
  | [] => []
  | v::vs =>
    let r := step s v
    r :: (if r.found then results r.tip vs else [])

def hits (s : Cursor) (vs : List View) : List Cursor :=
  ((results s vs).filter Result.found).map Result.tip

def calls (s : Cursor) (vs : List View) : List Nat :=
  (results s vs).filterMap Result.erased

def previous (s : Cursor) (vs : List View) : List Cursor :=
  (s :: hits s vs).take (results s vs).length

variable {s : Cursor} {v : View} {vs : List View}

theorem hits_nil (s : Cursor) : hits s [] = [] := rfl
theorem calls_nil (s : Cursor) : calls s [] = [] := rfl

theorem hit (h : (step s v).found = true) (vs : List View) :
    hits s (v::vs) = (step s v).tip :: hits (step s v).tip vs := by
  simp [hits,results,h]

theorem miss (h : (step s v).found = false) (vs : List View) : hits s (v::vs) = [] := by
  simp [hits,results,h]

theorem called (h : (step s v).found = true) (vs : List View) :
    calls s (v::vs) = (erase s).toList ++ calls (step s v).tip vs := by
  cases a : erase s <;> simp [calls,results,h,erased,a]

theorem finished (h : (step s v).found = false) (vs : List View) :
    calls s (v::vs) = (erase s).toList := by
  cases a : erase s <;> simp [calls,results,h,erased,a]

theorem erasures (s : Cursor) (vs : List View) :
    calls s vs = (previous s vs).filterMap erase := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    cases h : (step s v).found with
    | false =>
      rw [finished h]
      cases a : erase s <;> simp [previous,results,miss h,h,a]
    | true =>
      rw [called h,ih]
      cases a : erase s <;> simp [previous,results,hit h,h,a]

theorem length (s : Cursor) (vs : List View) :
    (hits s vs).length ≤ (results s vs).length ∧
    (results s vs).length ≤ (hits s vs).length + 1 ∧
    (results s vs).length ≤ vs.length := by
  induction vs generalizing s with
  | nil => simp [results,hits_nil]
  | cons v vs ih =>
    have := ih (step s v).tip
    cases h : (step s v).found
    · simp [results,miss h,h]
    · simp only [results,h,if_true,hit h,List.length_cons]
      omega

theorem ended (h : (results s vs).length = (hits s vs).length + 1) :
    calls s vs = (s :: hits s vs).filterMap erase := by
  rw [erasures,previous,h,← List.length_cons,List.take_length]

theorem used (h : (results s vs).length < vs.length) :
    (results s vs).length = (hits s vs).length + 1 := by
  induction vs generalizing s with
  | nil => contradiction
  | cons v vs ih =>
    cases hitNow : (step s v).found
    · simp [results,miss hitNow,hitNow]
    · simp only [results,hitNow,if_true,hit hitNow,List.length_cons] at h ⊢
      rw [ih (Nat.lt_of_succ_lt_succ h)]

end XRPL.BookTipHistory
