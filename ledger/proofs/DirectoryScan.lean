import DirectoryOrder

/-! A directory reader with an explicit page budget. It follows the stored
    next pointers and checks the predecessor of each fetched page. -/
namespace XRPL.DirectoryScan
open DirectoryChain
open DirectoryLinks (entries)

abbrev Reader := Nat → Option Page

def descend (get : Reader) (last : Nat) : Nat → Nat → Nat → Option (List Nat)
  | 0,prev,p => if p = 0 ∧ last = prev then some [] else none
  | fuel+1,prev,p =>
    if p = 0 then if last = prev then some [] else none
    else do
      let v ← get p
      if v.prev ≠ prev then none else
        let more ← descend get last fuel p v.next
        return v.indexes ++ more

def scan (get : Reader) (budget : Nat) : Option (List Nat) :=
  match get 0 with
  | none => some []
  | some root => (descend get root.prev budget 0 root.next).map (root.indexes ++ ·)

def Agrees (s : State) (get : Reader) := ∀ p, p = 0 ∨ p ∈ s.pages → get p = read s p

variable {s : State} {get : Reader} {xs ys : List Nat} {fuel p i : Nat}

theorem empty (get : Reader) (last fuel : Nat) : descend get last fuel last 0 = some [] := by
  cases fuel <;> simp [descend]

theorem tail (ok : Valid s) (live : s.alive = true) (same : Agrees s get)
    (cut : s.pages = xs ++ ys) (budget : ys.length ≤ fuel) :
    descend get (back s.pages) fuel (back xs) (front ys) = some (ys.flatMap s.indexes) := by
  induction ys generalizing xs fuel with
  | nil =>
    simp only [List.append_nil] at cut
    rw [cut]
    exact empty _ _ _
  | cons q ys ih =>
    obtain ⟨positive,_,_,forward,prior⟩ := DirectoryLinks.around ok cut
    have present : q ∈ s.pages := by rw [cut]; simp
    have retrieved : get q = some ⟨back xs,front ys,s.indexes q⟩ := by
      rw [same _ (.inr present),DirectoryChain.read,if_pos ⟨live,.inr present⟩,forward,prior]
    cases fuel with
    | zero => simp at budget
    | succ n =>
      have rest := ih (xs := xs ++ [q]) (fuel := n) (by simpa using cut)
        (Nat.le_of_succ_le_succ budget)
      have endQ : back (xs ++ [q]) = q := by simp [back]
      rw [endQ] at rest
      change descend _ _ _ _ q = _
      rw [descend,if_neg (Nat.ne_of_gt positive),retrieved]
      simp [rest]

theorem complete (ok : Valid s) (same : Agrees s get)
    (budget : s.pages.length ≤ fuel) : scan get fuel = some (entries s) := by
  rw [scan,same _ (.inl rfl),DirectoryChain.read]
  cases live : s.alive with
  | false => simp [entries,live]
  | true =>
    have rest := tail (xs := []) (ys := s.pages) ok live same rfl budget
    have eq : descend get (previous s 0) fuel 0 (next s 0) = some (s.pages.flatMap s.indexes) := rest
    rw [DirectoryOrder.layout ok]
    simp [eq,DirectoryOrder.pages]

theorem short (ok : Valid s) (live : s.alive = true) (same : Agrees s get)
    (cut : s.pages = xs ++ ys) (budget : fuel < ys.length) :
    descend get (back s.pages) fuel (back xs) (front ys) = none := by
  induction ys generalizing xs fuel with
  | nil => simp at budget
  | cons q ys ih =>
    obtain ⟨positive,_,_,forward,prior⟩ := DirectoryLinks.around ok cut
    have present : q ∈ s.pages := by rw [cut]; simp
    have retrieved : get q = some ⟨back xs,front ys,s.indexes q⟩ := by
      rw [same _ (.inr present),DirectoryChain.read,if_pos ⟨live,.inr present⟩,forward,prior]
    change descend _ _ _ _ q = _
    cases fuel with
    | zero => simp [descend,Nat.ne_of_gt positive]
    | succ n =>
      have rest := ih (xs := xs ++ [q]) (fuel := n) (by simpa using cut)
        (Nat.lt_of_succ_lt_succ budget)
      rw [show back (xs ++ [q]) = q by simp [back]] at rest
      rw [descend,if_neg (Nat.ne_of_gt positive),retrieved]
      simp [rest]

theorem exact (ok : Valid s) (same : Agrees s get) :
    scan get fuel = if s.pages.length ≤ fuel then some (entries s) else none := by
  split
  · next h => exact complete ok same h
  · next h =>
    have live : s.alive = true := by
      cases g : s.alive with
      | true => rfl
      | false => simp [(ok.absent g).1] at h
    have rest := short (xs := []) (ys := s.pages) ok live same rfl (Nat.lt_of_not_ge h)
    have eq : descend get (previous s 0) fuel 0 (next s 0) = none := rest
    rw [scan,same _ (.inl rfl),DirectoryChain.read]
    simp [eq,live]


end XRPL.DirectoryScan
