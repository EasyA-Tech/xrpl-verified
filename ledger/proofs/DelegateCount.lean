import DelegateBook
import CredCount

/-! Compare each retained owner delta with the actual presence change
    selected by account and sponsor, including grants replaced in place. -/
namespace XRPL.DelegateCount
open DelegateBook DelegateSet
open CredCount (Select payer covered funds ownerAt)

def unit (r : Row) : CredActions.UnitOwner := (r.account,r.sponsor)
def value (p : Select) (r : Option Row) : Int := CredActions.amount p (r.map unit)
def count (p : Select) (s : State) (k : Key) := value p (s k)
def total (p : Select) (s : State) (ks : List Key) := (ks.map (count p s)).sum

def delta (p : Select) (old : Option Row) (out : Result) :=
  value p (out.row <|> old) * out.delta

def line (p : Select) (s : State) (e : Event) :=
  if kept s e then delta p (s (slot e)) (result s e) else 0

def journal (p : Select) (s : State) : List Event → Int
  | [] => 0
  | e::es => line p s e + journal p (step s e) es

variable {s : State} {e : Event} {ks : List Key} {es : List Event}

theorem local_change (p : Select) {x : Packet} {f : Facts} {old : Option Row} {out : Result}
    (h : Effect x f old out) : value p out.row = value p old + delta p old out := by
  have zero : value p none = 0 := rfl
  cases h with
  | failed => simp [fail,delta]
  | created => simp [delta,zero]
  | updated => simp [delta]; rfl
  | deleted => simp [delta,zero]; omega

theorem reconcile (p : Select) (s : State) (e : Event) :
    count p (step s e) (slot e) = count p s (slot e) + line p s e := by
  by_cases h : kept s e = true
  · simp only [line,count,step,h,if_true,and_self]
    exact local_change p DelegateDispatch.dispatch_effect
  simp [line,count,step,h]

theorem untouched (p : Select) (s : State) (abs : slot e ∉ ks) :
    total p (step s e) ks = total p s ks := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro k hk
  have ne : k ≠ slot e := fun eq => abs (eq ▸ hk)
  rw [count,count,frame ne]

theorem sum_change (p : Select) (s : State) (nd : ks.Nodup) (hit : slot e ∈ ks) :
    total p (step s e) ks = total p s ks + line p s e := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    have plus (v : State) : total p v (k::ks) = count p v k + total p v ks := by simp [total]
    rw [plus,plus]
    rcases List.mem_cons.mp hit with eq | tail
    · subst k
      rw [untouched p s notin,reconcile p]
      omega
    · have ne : k ≠ slot e := fun eq => notin (eq.symm ▸ tail)
      have same : count p (step s e) k = count p s k := by rw [count,count,frame ne]
      rw [same,ih uniq tail,Int.add_assoc]

theorem balance (p : Select) (s : State) (nd : ks.Nodup) (all : ∀ e ∈ es, slot e ∈ ks) :
    journal p s es = total p (run s es) ks - total p s ks := by
  induction es generalizing s with
  | nil => simp [journal,run]
  | cons e es ih =>
    rw [journal,ih _ (fun x mem => all _ (List.mem_cons_of_mem _ mem)),
      sum_change p _ nd (all e List.mem_cons_self)]
    change line p s e + (total p (run s (e :: es)) ks - _) = _
    omega

theorem burden (a : Nat) (s : State) (ks : List Key) :
    total (payer a) s ks = total (ownerAt a) s ks - total (covered a) s ks + total (funds a) s ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [total,List.map_cons,List.sum_cons,count,value] at *
    rw [CredCount.paid]
    omega

theorem range (p : Select) (s : State) (ks : List Key) :
    0 ≤ total p s ks ∧ total p s ks ≤ ks.length := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih =>
    have b : count p s k = 0 ∨ count p s k = 1 := by
      unfold count value CredActions.amount
      split <;> simp
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem absent (p : Select) (ks : List Key) : total p empty ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have base : count p empty k = 0 := rfl
    simp only [total,List.map_cons,List.sum_cons,base,Int.zero_add] at *
    exact ih

theorem from_empty (p : Select) (nd : ks.Nodup) (all : ∀ e ∈ es, slot e ∈ ks) :
    journal p empty es = total p (run empty es) ks ∧
    0 ≤ journal p empty es ∧ journal p empty es ≤ ks.length := by
  rw [balance p _ nd all,absent,Int.sub_zero]
  exact ⟨rfl,range p _ ks⟩


end XRPL.DelegateCount
