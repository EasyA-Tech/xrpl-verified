import BookTipRange
import OfferDetach

/-! Interpret offerDelete in a mutable-view projection. A cached row is
    read through its handle when requested. The terminal action on success
    accounts for releasing the owner unit and erasing the offer row. -/
namespace XRPL.BookTipApply
open BookTip
open OfferCancel (Row refs)
open OfferDetach (trial)

structure Model (α : Type) where
  cached : α → Nat → Row
  remove : OfferDetach.Remove α
  release : α → Row → α
  snapshot : α → View

structure Stage (α : Type) where
  state : α
  deletion : Option OfferCancel.Result

variable {α : Type}

def detach (m : Model α) (a : α) (r : Row) : Stage α :=
  let staged := (trial m.remove a r).staged
  let result := OfferDetach.result m.remove a r
  ⟨if result.code = 0 then m.release staged r else staged,some result⟩

def stage (m : Model α) (a : α) (s : Cursor) : Stage α :=
  match erase s with
  | none => ⟨a,none⟩
  | some i => detach m a (m.cached a i)

def view (m : Model α) (a : α) (s : Cursor) : View :=
  m.snapshot (stage m a s).state

def call (m : Model α) (a : α) (s : Cursor) : Result :=
  step s (view m a s)

def Aligned (m : Model α) (a : α) (s : Cursor) :=
  ∀ i, erase s = some i → (m.cached a i).index = i

variable {m : Model α} {s : Cursor} {a u : α} {i : Nat} {r : Row}

theorem no_erase (h : erase s = none) (m : Model α) (a : α) :
    stage m a s = ⟨a,none⟩ ∧ call m a s = step s (m.snapshot a) := by
  simp [stage,call,view,h]

theorem requested (m : Model α) (a : α) (s : Cursor) :
    (stage m a s).deletion.isSome = true ↔ s.valid = true ∧ s.entry = true := by
  cases hs : s.valid <;> cases he : s.entry <;> simp [stage,erase,hs,he,detach]

theorem erased (m : Model α) (a : α) (s : Cursor) :
    (call m a s).erased = erase s := BookTip.erased ..

theorem success (req : erase s = some i) (row : m.cached a i = r)
    (ok : OfferDetach.run m.remove a r.index (refs r) = some u) :
    stage m a s = ⟨m.release u r,some ⟨0,none,refs r,-1⟩⟩ ∧
    call m a s = step s (m.snapshot (m.release u r)) := by
  obtain ⟨result,staged⟩ := OfferDetach.result_success ok
  simp [stage,req,row,detach,result,staged,call,view]

theorem stopped (req : erase s = some i) (row : m.cached a i = r)
    (no : OfferDetach.run m.remove a r.index (refs r) = none) :
    ∃ pre p post mid, refs r = pre ++ p::post ∧
      OfferDetach.run m.remove a r.index pre = some mid ∧
      (m.remove mid p r.index).2 = false ∧
      stage m a s = ⟨(m.remove mid p r.index).1,some ⟨-195,some r,pre ++ [p],0⟩⟩ ∧
      call m a s = step s (m.snapshot (m.remove mid p r.index).1) := by
  obtain ⟨pre,p,post,mid,parts,pass,fail,staged,result⟩ := OfferDetach.result_stop no
  refine ⟨pre,p,post,mid,parts,pass,fail,?_⟩
  simp [stage,req,row,detach,result,staged,call,view]

theorem exact_index (agree : Aligned m a s) (req : erase s = some i)
    (ok : OfferDetach.run m.remove a i (refs (m.cached a i)) = some u) :
    call m a s = step s (m.snapshot (m.release u (m.cached a i))) :=
  (success req rfl (by rw [agree i req]; exact ok)).2

structure Sequence (α : Type) where
  final : α
  cursor : Cursor
  views : List View
  outputs : List Result
  requests : List Nat

def run (m : Model α) : Nat → α → Cursor → Sequence α
  | 0,a,s => ⟨a,s,[],[],[]⟩
  | n+1,a,s =>
    let u := (stage m a s).state
    let v := m.snapshot u
    let y := step s v
    if y.found then
      let more := run m n u y.tip
      ⟨more.final,more.cursor,v::more.views,y::more.outputs,
       (erase s).toList ++ more.requests⟩
    else ⟨u,y.tip,[v],[y],(erase s).toList⟩

theorem execution (m : Model α) (n : Nat) (a : α) (s : Cursor) :
    (run m n a s).outputs = BookTipHistory.results s (run m n a s).views ∧
    (run m n a s).requests = BookTipHistory.calls s (run m n a s).views ∧
    (run m n a s).views.length ≤ n := by
  induction n generalizing a s with
  | zero => exact ⟨rfl,rfl,Nat.le_refl 0⟩
  | succ n ih =>
    let u := (stage m a s).state
    have rest := ih u (step s (m.snapshot u)).tip
    have reach := rest.2.2
    cases h : (step s (m.snapshot u)).found with
    | false =>
      rw [run]
      simp only [u] at h
      simp only [h,Bool.false_eq_true,if_false,BookTipHistory.finished h,BookTipHistory.results,
        List.length_cons,List.length_nil]
      exact ⟨trivial,trivial,by omega⟩
    | true =>
      rw [run]
      simp only [u] at rest h reach
      simp only [h,if_true,BookTipHistory.called h,BookTipHistory.results,List.length_cons]
      exact ⟨congrArg _ rest.1,congrArg _ rest.2.1,Nat.succ_le_succ reach⟩

theorem terminal (m : Model α) (a : α) (s : Cursor) (n : Nat)
    (miss : (call m a s).found = false) :
    (run m (n+1) a s).final = (stage m a s).state ∧
    (run m (n+1) a s).requests = (erase s).toList := by
  simp only [call,view] at miss
  simp only [run,miss,Bool.false_eq_true,if_false,and_self]

end XRPL.BookTipApply
