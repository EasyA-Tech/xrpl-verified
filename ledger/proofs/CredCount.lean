import CredBook

/-! Account for the credential owner and its optional reserve sponsor on
    a finite list of keys. All operations use the retained result. -/
namespace XRPL.CredCount
open CredBook CredActions CredOrigin

abbrev Select := UnitOwner → Bool

def ownerAt (a : Nat) (u : UnitOwner) := u.1 == a
def covered (a : Nat) (u : UnitOwner) := u.1 == a && u.2.isSome
def funds (a : Nat) (u : UnitOwner) := u.2 == some a
def payer (a : Nat) (u : UnitOwner) := u.2.getD u.1 == a

def count (p : Select) (s : State) (k : Key) := amount p (units (s.rows k))

def total (p : Select) (s : State) (ks : List Key) := (ks.map (count p s)).sum

def line (p : Select) (s : State) (e : Event) : Int :=
  match runOne s e with
  | .posted out => move p out
  | _ => 0

def journal (p : Select) (s : State) : List Event → Option Int
  | [] => some 0
  | e::es => (step s e).bind (fun t => (journal p t es).map (fun d => line p s e + d))

variable {s t : State} {e : Event} {ks : List Key} {es : List Event}

theorem reconcile (p : Select) (ok : Good s) (g : step s e = some t) :
    count p t (slot e) = count p s (slot e) + line p s e := by
  rcases one_iff.mp g with ⟨h,rfl⟩ | ⟨out,h,rfl⟩
  · simp [line,h]
  simp only [count,line,h,write,if_true]
  exact CredCleanup.post_projection (ok (slot e)).1 (submitted h).2.2 p

theorem untouched (p : Select) (g : step s e = some t) (abs : slot e ∉ ks) :
    total p t ks = total p s ks := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro k hk
  have ne : k ≠ slot e := fun eq => abs (eq ▸ hk)
  rw [count,count,(frame ne g).1]

theorem sum_change (p : Select) (ok : Good s) (g : step s e = some t)
    (nd : ks.Nodup) (hit : slot e ∈ ks) : total p t ks = total p s ks + line p s e := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    have plus (v : State) : total p v (k::ks) = count p v k + total p v ks := by simp [total]
    rw [plus,plus]
    rcases List.mem_cons.mp hit with eq | tail
    · subst k
      rw [untouched p g notin,reconcile p ok g]
      omega
    · have ne : k ≠ slot e := fun eq => notin (eq.symm ▸ tail)
      have same : count p t k = count p s k := by rw [count,count,(frame ne g).1]
      rw [same,ih uniq tail,Int.add_assoc]

theorem balance (p : Select) (ok : Good s) (g : finish s es = some t)
    (nd : ks.Nodup) (all : ∀ e ∈ es, Bounded e.x ∧ slot e ∈ ks) :
    journal p s es = some (total p t ks - total p s ks) := by
  induction es generalizing s with
  | nil =>
    rw [finish] at g
    cases g
    simp [journal]
  | cons e es ih =>
    obtain ⟨b,m⟩ := all e List.mem_cons_self
    obtain ⟨v,next,tail⟩ := Option.bind_eq_some.mp g
    rw [journal,next,Option.some_bind,ih (preserved ok b next) tail
      (fun x mem => all _ (List.mem_cons_of_mem _ mem)),sum_change p ok next nd m]
    change some (line p s e + (total p t ks - (total p s ks + line p s e))) = _
    congr 1
    omega

theorem paid (a : Nat) (v : Option UnitOwner) :
    amount (payer a) v =
      amount (ownerAt a) v - amount (covered a) v + amount (funds a) v := by
  cases v with
  | none => rfl
  | some u =>
    cases hs : u.2 <;> simp [amount,payer,ownerAt,covered,funds,hs]

theorem burden (a : Nat) (s : State) (ks : List Key) :
    total (payer a) s ks = total (ownerAt a) s ks - total (covered a) s ks + total (funds a) s ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [total,List.map_cons,List.sum_cons,count] at *
    rw [paid]
    omega

theorem range (p : Select) (s : State) (ks : List Key) :
    0 ≤ total p s ks ∧ total p s ks ≤ ks.length := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih =>
    have b : count p s k = 0 ∨ count p s k = 1 := by
      unfold count amount
      split <;> simp
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem absent (p : Select) (ks : List Key) : total p initial ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have base : count p initial k = 0 := rfl
    simp only [total,List.map_cons,List.sum_cons,base,Int.zero_add] at *
    exact ih

theorem from_empty (p : Select) (g : finish initial es = some t)
    (nd : ks.Nodup) (all : ∀ e ∈ es, Bounded e.x ∧ slot e ∈ ks) :
    journal p initial es = some (total p t ks) ∧
    0 ≤ total p t ks ∧ total p t ks ≤ ks.length := by
  have eq := balance p initial_ok g nd all
  rw [absent,Int.sub_zero] at eq
  exact ⟨eq,range p t ks⟩

end XRPL.CredCount
