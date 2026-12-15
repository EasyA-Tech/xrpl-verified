import BookTip
import DirectoryScan
import OfferIndex

/-! Counterpart of dirFirst and the zero-position internalDirNext. The
    budget counts non-root pages. An unfinished chase is kept distinct
    from a completed observation until the explicit first projection. -/
namespace XRPL.BookTipPage
open BookTip (Head)
open DirectoryChain (State Valid Page front back)
open DirectoryScan (Reader Agrees)
open DirectoryLinks (entries)
open OfferIndex (page)

def inspect (root : Nat) (p : Nat) (v : Page) : Option Head :=
  match v.indexes with
  | i::_ => some (.hit (page root p) i)
  | [] => if v.next = 0 then some .empty else none

def visit (root : Nat) (get : Reader) : Nat → Nat → Option Head
  | 0,p => (get p).elim (some .absent) (inspect root p)
  | n+1,p =>
    match get p with
    | none => some .absent
    | some v =>
      match inspect root p v with
      | some h => some h
      | none => visit root get n v.next

def first (root : Nat) (get : Reader) (fuel : Nat) : Head :=
  (visit root get fuel 0).getD .absent

def expected (root : Nat) (s : State) : Head :=
  if !s.alive then .absent else
    match s.indexes 0 with
    | i::_ => .hit root i
    | [] =>
      match s.pages with
      | [] => .empty
      | p::_ => .hit (page root p) ((s.indexes p).head?.getD 0)

def entry : Head → Option Nat
  | .hit _ i => some i
  | _ => none

variable {s : State} {get : Reader} {fuel p root i d : Nat} {v : Page} {h : Head}

theorem absent (missing : get p = none) (root fuel : Nat) :
    visit root get fuel p = some .absent := by cases fuel <;> simp [visit,missing]

theorem now (read : get p = some v) (seen : inspect root p v = some h) (fuel : Nat) :
    visit root get fuel p = some h := by
  cases fuel <;> simp [visit,read,seen]

theorem next (read : get p = some v) (skip : inspect root p v = none) (fuel : Nat) :
    visit root get (fuel+1) p = visit root get fuel v.next := by
  simp [visit,read,skip]

theorem inspect_hit {xs : List Nat} (eq : v.indexes = i::xs) (p root : Nat) :
    inspect root p v = some (.hit (page root p) i) := by simp [inspect,eq]

theorem child {ps : List Nat} (ok : Valid s) (same : Agrees s get) (e : s.pages = p::ps)
    (root fuel : Nat) :
    visit root get fuel p = some (.hit (page root p) ((s.indexes p).head?.getD 0)) := by
  have mem : p ∈ s.pages := by simp [e]
  have pos := (ok.width p mem).1
  have seen := same p (.inr mem)
  rw [DirectoryLinks.read_link (xs := []) ok e] at seen
  have notEmpty := (ok.present p (Nat.ne_of_gt pos)).mp mem
  cases xs : s.indexes p with
  | nil => contradiction
  | cons i more =>
    rw [xs] at seen
    exact now seen rfl fuel

theorem complete (ok : Valid s) (same : Agrees s get) (budget : s.pages.length ≤ fuel)
    (root : Nat) : visit root get fuel 0 = some (expected root s) := by
  have read := same 0 (.inl rfl)
  rw [DirectoryChain.read] at read
  cases live : s.alive with
  | false =>
    simp only [live,Bool.false_eq_true,false_and,if_false] at read
    rw [absent read]
    simp [expected,live]
  | true =>
    rw [if_pos ⟨live,.inl rfl⟩] at read
    cases xs : s.indexes 0 with
    | cons i rest =>
      rw [xs] at read
      simp only [expected,live,Bool.not_true,Bool.false_eq_true,if_false,xs]
      exact now read rfl fuel
    | nil =>
      rw [xs] at read
      simp only [expected,live,Bool.not_true,Bool.false_eq_true,if_false,xs]
      cases e : s.pages with
      | nil =>
        apply now read
        simp [inspect,DirectoryChain.next,e,front]
      | cons p ps =>
        have pos := (ok.width p (by simp [e])).1
        have forward : DirectoryChain.next s 0 = p := by simp [DirectoryChain.next,e,front]
        rw [forward] at read
        cases fuel with
        | zero => simp [e] at budget
        | succ n =>
          rw [next read (by simp [inspect,Nat.ne_of_gt pos])]
          exact child ok same e root n

theorem resolved (ok : Valid s) (same : Agrees s get) (budget : s.pages.length ≤ fuel)
    (root : Nat) : first root get fuel = expected root s := by
  simp only [first,complete ok same budget,Option.getD_some]

theorem head (ok : Valid s) (same : Agrees s get) (budget : s.pages.length ≤ fuel)
    (root : Nat) : entry (first root get fuel) = (entries s).head? := by
  rw [resolved ok same budget,DirectoryOrder.layout ok]
  cases live : s.alive with
  | false =>
    obtain ⟨none,empty⟩ := ok.absent live
    simp [entry,expected,live,DirectoryOrder.pages,none,empty]
  | true =>
    cases xs : s.indexes 0 with
    | cons i rest => simp [entry,expected,live,DirectoryOrder.pages,xs]
    | nil =>
      cases e : s.pages with
      | nil => simp [entry,expected,live,DirectoryOrder.pages,xs,e]
      | cons p ps =>
        have mem : p ∈ s.pages := by simp [e]
        have notEmpty := (ok.present p (Nat.ne_of_gt (ok.width p mem).1)).mp mem
        cases ep : s.indexes p with
        | nil => contradiction
        | cons j more => simp [entry,expected,live,DirectoryOrder.pages,xs,e,ep]

theorem seen (ok : Valid s) (same : Agrees s get) (budget : s.pages.length ≤ fuel)
    (found : first root get fuel = .hit d i) :
    (entries s).head? = some i ∧ ∃ q, d = page root q ∧ (s.indexes q).head? = some i := by
  refine ⟨by rw [← head ok same budget root,found]; rfl,?_⟩
  rw [resolved ok same budget,expected] at found
  split at found
  · contradiction
  split at found
  · next j more hx =>
    obtain ⟨rfl,rfl⟩ := Head.hit.inj found
    exact ⟨0,rfl,by simp [hx]⟩
  split at found
  · contradiction
  · next q qs e =>
    have mem : q ∈ s.pages := by rw [e];simp
    have non := (ok.present q (Nat.ne_of_gt (ok.width q mem).1)).mp mem
    cases hq : s.indexes q with
    | nil => contradiction
    | cons j rest =>
      rw [hq] at found
      obtain ⟨rfl,rfl⟩ := Head.hit.inj found
      exact ⟨q,rfl,by simp [hq]⟩

theorem exists_hit (ok : Valid s) (same : Agrees s get) (budget : s.pages.length ≤ fuel)
    (root : Nat) :
    (∃ d i, first root get fuel = .hit d i) ↔ entries s ≠ [] := by
  rw [Ne,← List.head?_eq_none_iff,← head ok same budget root]
  cases first root get fuel <;> simp [entry]

end XRPL.BookTipPage
