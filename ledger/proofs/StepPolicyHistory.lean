import StepPolicyCheck

/-! Consecutive construction checks with explicit prior sets. Observation
    fields and direct-path steps outside these checks are supplied. -/
namespace XRPL.StepPolicyHistory
open StepPolicy (Policy Book)
open StepPolicyCheck (Facts Seen check mark track Fresh)
open OfferCreate (Asset)

structure Item where
  policy : Policy
  book : Book
  facts : Facts
  deriving DecidableEq, Repr

def attempt (s : Seen) (x : Item) := check x.policy x.book x.facts s

def run (s : Seen) : List Item → Int × Seen
  | [] => (0,s)
  | x::xs =>
    let r := attempt s x
    if r.1 = 0 then run r.2 xs else r

def out (x : Item) := x.book.output
def tracked (x : Item) := track x.policy x.book x.facts

def accepted (s : Seen) (xs : List Item) :=
  (xs.map out).Nodup ∧ (∀ x ∈ xs, Fresh s (out x)) ∧
  xs.Pairwise (fun x y => tracked x = true → out y ≠ x.book.input)

def localOK (x : Item) :=
  StepPolicyCheck.shape x.book = true ∧ StepPolicyCheck.existing x.book x.facts = true ∧
    StepPolicyCheck.lineCheck x.policy x.book x.facts = 0 ∧
    x.facts.tradeIn = 0 ∧ x.facts.tradeOut = 0

variable {s : Seen} {x : Item} {xs : List Item}

theorem success : (attempt s x).1 = 0 ↔ localOK x ∧ Fresh s (out x) := by
  rw [attempt,StepPolicyCheck.ok_iff]
  unfold localOK out
  exact ⟨fun ⟨f,new,ok⟩ => ⟨⟨f,ok⟩,new⟩,fun ⟨⟨f,ok⟩,new⟩ => ⟨f,new,ok⟩⟩

theorem mark_effect (ok : (attempt s x).1 = 0) :
    (attempt s x).2 = mark x.policy x.book x.facts s :=
  (StepPolicyCheck.effect ..).trans (if_pos (success.mp ok).1.1)

theorem books (ok : (attempt s x).1 = 0) :
    (attempt s x).2.books = out x :: s.books := by
  rw [mark_effect ok]
  exact if_neg (success.mp ok).2.1

theorem fresh_after (ok : (attempt s x).1 = 0) {a : Asset} :
    Fresh (attempt s x).2 a ↔ a ≠ out x ∧ Fresh s a ∧ (tracked x = true → a ≠ x.book.input) := by
  unfold Fresh
  rw [books ok,mark_effect ok,StepPolicyCheck.direct]
  change _ ∧ _ ∧ a ∉ s.direct1 ↔ _
  simp only [List.mem_cons,not_or,not_and,tracked,Ne]
  exact ⟨fun ⟨⟨ne,old⟩,⟨⟨no,prev⟩,last⟩⟩ => ⟨ne,⟨old,prev,last⟩,no⟩,
    fun ⟨ne,⟨old,prev,last⟩,no⟩ => ⟨⟨ne,old⟩,⟨no,prev⟩,last⟩⟩

theorem tail (ok : (attempt s x).1 = 0) :
    accepted s (x::xs) ↔ accepted (attempt s x).2 xs := by
  simp only [accepted,List.map_cons,List.nodup_cons,List.forall_mem_cons,
    List.pairwise_cons,List.mem_map,fresh_after ok]
  constructor
  · rintro ⟨⟨no,nd⟩,⟨_,all⟩,early,later⟩
    exact ⟨nd,fun y hy => ⟨fun h => no ⟨y,hy,h⟩,all y hy,early y hy⟩,later⟩
  · rintro ⟨nd,all,later⟩
    exact ⟨⟨fun ⟨y,hy,h⟩ => (all y hy).1 h,nd⟩,
      ⟨(success.mp ok).2,fun y hy => (all y hy).2.1⟩,fun y hy => (all y hy).2.2,later⟩

theorem run_iff : (run s xs).1 = 0 ↔ (∀ x ∈ xs, localOK x) ∧ accepted s xs := by
  induction xs generalizing s with
  | nil => simp [run,accepted]
  | cons x xs ih =>
    by_cases ok : (attempt s x).1 = 0
    · simp only [run,if_pos ok,ih,List.forall_mem_cons,tail ok,(success.mp ok).1,true_and]
    · rw [run,if_neg ok]
      refine ⟨fun h => False.elim (ok h),?_⟩
      intro h
      exact success.mpr ⟨h.1 _ List.mem_cons_self,h.2.2.1 _ List.mem_cons_self⟩

theorem retained (ok : (run s xs).1 = 0) :
    (run s xs).2.books = (xs.map out).reverse ++ s.books ∧
    (run s xs).2.direct1 = s.direct1 ∧
    ∀ a, a ∈ (run s xs).2.direct0 ↔ a ∈ s.direct0 ∨
      ∃ x ∈ xs, tracked x = true ∧ a = x.book.input := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    obtain ⟨localPass,all⟩ := run_iff.mp ok
    have pass := (success (s := s) (x := x)).mpr
      ⟨localPass _ List.mem_cons_self,all.2.1 _ List.mem_cons_self⟩
    rw [run,if_pos pass] at ok ⊢
    obtain ⟨bs,d1,d0⟩ := ih ok
    refine ⟨?_,?_,?_⟩
    · simp [bs,books pass]
    · rw [d1,mark_effect pass]
      rfl
    · intro a
      rw [d0,mark_effect pass,StepPolicyCheck.direct]
      simp [tracked,or_assoc,or_left_comm,or_comm]

theorem stop {code : Int} (bad : code ≠ 0) (failed : (run s xs).1 = code) :
    ∃ prefixSeen pre x rest, xs = pre ++ x::rest ∧ run s pre = (0,prefixSeen) ∧
      attempt prefixSeen x = run s xs := by
  induction xs generalizing s with
  | nil => exact False.elim (bad failed.symm)
  | cons x xs ih =>
    by_cases pass : (attempt s x).1 = 0
    · rw [run,if_pos pass] at failed ⊢
      obtain ⟨after,pre,y,rest,eq,ok,out⟩ := ih failed
      exact ⟨after,x::pre,y,rest,by rw [eq];rfl,by rw [run,if_pos pass,ok],out⟩
    · rw [run,if_neg pass]
      exact ⟨s,[],x,xs,rfl,rfl,rfl⟩

end XRPL.StepPolicyHistory
