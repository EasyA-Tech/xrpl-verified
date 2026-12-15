import BookTipPage
import BookTipRange
import DirectoryShrink

/-! An isolated book directory. Every listed offer is live. The only
    change visible before each next call is successful removal of the
    previous head from this chain. -/
namespace XRPL.BookTipQueue
open DirectoryChain (State Valid Separate read remove front)
open DirectoryLinks (entries)
open BookTip (View Cursor Head candidates pick step erase)
open BookTipHistory (hits calls)
open OfferIndex (page)

def current (s : State) := if (s.indexes 0).isEmpty then front s.pages else 0

def drop (s : State) (i : Nat) : State := (remove s (current s) i false).1

def snap (k : Nat) (s : State) : View :=
  ⟨if s.alive then [k] else [],fun j => BookTipPage.first j (read s) s.pages.length,fun _ => true⟩

def views (k : Nat) : Nat → State → List View
  | 0,_ => []
  | n+1,s =>
    snap k s :: match entries s with
    | [] => []
    | i::_ => views k n (drop s i)

variable {s : State} {c : Cursor} {k i n : Nat} {xs : List Nat}

theorem sorted (k : Nat) (s : State) : BookTip.Sorted (snap k s) := by
  simp only [BookTip.Sorted,snap]
  split <;> simp

theorem front_entry (ok : Valid s) (eq : entries s = i::xs) (k : Nat) :
    s.alive = true ∧ (s.indexes (current s)).head? = some i ∧
    (snap k s).first k = .hit (page k (current s)) i := by
  have live : s.alive = true := by
    cases h : s.alive
    · simp [entries,h] at eq
    rfl
  have hit := BookTipPage.resolved (get := read s) ok (fun _ _ => rfl)
    (Nat.le_refl _) k
  change (snap k s).first k = _ at hit
  rw [hit]
  rw [DirectoryOrder.layout ok] at eq
  simp only [DirectoryOrder.pages,List.flatMap_cons] at eq
  cases x : s.indexes 0 with
  | cons j rest =>
    rw [x,List.cons_append] at eq
    obtain rfl := (List.cons.inj eq).1
    simp [current,x,BookTipPage.expected,live,OfferIndex.page_zero]
  | nil =>
    rw [x,List.nil_append] at eq
    cases e : s.pages with
    | nil => simp [e] at eq
    | cons p ps =>
      have mem : p ∈ s.pages := by simp [e]
      have non := (ok.present p (Nat.ne_of_gt (ok.width p mem).1)).mp mem
      cases h : s.indexes p with
      | nil => contradiction
      | cons j more =>
        rw [e,List.flatMap_cons,h,List.cons_append] at eq
        obtain rfl := (List.cons.inj eq).1
        simp [current,x,BookTipPage.expected,live,e,front,h]

theorem reduction (ok : Valid s) (sep : Separate s) (eq : entries s = i::xs) :
    Valid (drop s i) ∧ Separate (drop s i) ∧ entries (drop s i) = xs := by
  have mem := List.mem_of_mem_head? (show i ∈ (s.indexes (current s)).head? from
    (front_entry ok eq 0).2.1)
  refine ⟨DirectoryShrink.valid ok,DirectoryShrink.separate ok sep,?_⟩
  rw [drop,DirectoryOrder.erase_order ok sep mem,eq,List.erase_cons_head]

theorem found (ok : Valid s) (eq : entries s = i::xs)
    (lo : c.book < k) (hi : k < c.limit) :
    step c (snap k s) =
      ⟨true,pick c (snap k s) k (page k (current s)) i,[k],erase c⟩ := by
  obtain ⟨live,_,hit⟩ := front_entry ok eq k
  have cs : candidates c (snap k s) = [k] := by
    simp [candidates,snap,live,BookTip.eligible,lo,hi]
  rw [step,cs,BookTipBest.scan_hit hit,BookTipBest.pick_clear]

theorem no_hit (ok : Valid s) (eq : entries s = []) (c : Cursor) (k : Nat) :
    (step c (snap k s)).found = false := by
  apply BookTipBest.unavailable.mpr
  intro j _ _ _
  change ¬ ∃ d i, BookTipPage.first j (read s) s.pages.length = .hit d i
  rw [BookTipPage.exists_hit ok (fun _ _ => rfl) (Nat.le_refl _)]
  exact fun ne => ne eq

theorem fifo (ok : Valid s) (sep : Separate s)
    (lo : c.book < k) (hi : k < c.limit) (budget : (entries s).length < n) :
    (hits c (views k n s)).map Cursor.index = entries s ∧
    calls c (views k n s) = (erase c).toList ++ entries s ∧
    (views k n s).length = (entries s).length + 1 := by
  induction n generalizing c s with
  | zero => omega
  | succ n ih =>
    cases eq : entries s with
    | nil =>
      have miss := no_hit ok eq c k
      simp [views,eq,BookTipHistory.miss miss,BookTipHistory.finished miss]
    | cons i xs =>
      have out := found ok eq lo hi
      have pass : (step c (snap k s)).found = true := by rw [out]
      obtain ⟨valid,separate,gone⟩ := reduction ok sep eq
      let next := pick c (snap k s) k (page k (current s)) i
      have nextLow : next.book < k := by change k-1 < k; omega
      have nextBudget : (entries (drop s i)).length < n := by
        rw [eq,List.length_cons] at budget
        rw [gone]
        omega
      obtain ⟨order,requested,len⟩ := ih valid separate nextLow hi nextBudget
      rw [gone] at order requested len
      have key : erase next = some i := rfl
      rw [views]
      simp only [eq,BookTipHistory.hit pass,BookTipHistory.called pass,out]
      change i :: (hits next (views k n (drop s i))).map Cursor.index = i::xs ∧
        (erase c).toList ++ calls next (views k n (drop s i)) = (erase c).toList ++ i::xs ∧ _
      simp [order,requested,key,len]

theorem exactly_once (ok : Valid s) (sep : Separate s)
    (lo : c.book < k) (hi : k < c.limit) (budget : (entries s).length < n)
    (initial : erase c = none) :
    calls c (views k n s) = entries s ∧ (calls c (views k n s)).Nodup := by
  rw [(fifo ok sep lo hi budget).2.1,initial]
  exact ⟨rfl,DirectoryOrder.unique ok sep⟩

end XRPL.BookTipQueue
