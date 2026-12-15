import StrandForward

/-! A chain of cached payments. Each nonempty link delivers a positive
    quantity, and every interior output agrees with the next input. -/
namespace XRPL.StrandPath
open Strand
open BookStep (Amounts)

def read (xs : List Cache) (i : Nat) := xs[i]?.bind Cache.amount

inductive Path (xs : List Cache) : Nat → Nat → Nat → Nat → Prop
  | nil (i p : Nat) : Path xs i i p p
  | link {i j out} {a : Amounts} (cached : read xs i = some a)
      (positive : a.get ≠ 0) (rest : Path xs (i+1) j a.get out) :
      Path xs i j a.pay out

def Coherent (f : Observe) :=
  ∀ q, q.dir ≠ Dir.valid → failure (f q) = none → (f q).cache.amount = some (f q).amount

def Change (s z : State) (i : Nat) :=
  z.steps.length = s.steps.length ∧
  (∀ k, k ≠ i → z.steps[k]? = s.steps[k]?) ∧ read z.steps i = some z.amount

variable {s z u : State} {f : Observe} {i j k p q out target : Nat} {d : Dir}
  {xs ys : List Cache} {a : Amounts}

theorem range (h : Path xs i j p out) : i ≤ j := by
  induction h <;> omega

theorem join (h : Path xs i j p q) (tail : Path xs j k q out) : Path xs i k p out := by
  induction h with
  | nil => exact tail
  | link cached positive rest ih => exact .link cached positive (ih tail)

theorem replace (h : Path xs i j p out)
    (same : ∀ k, i ≤ k → k < j → ys[k]? = xs[k]?) : Path ys i j p out := by
  induction h with
  | nil => exact .nil _ _
  | @link i j out a cached positive rest ih =>
    have upper := range rest
    exact .link (a:=a) (by rw [read,same i (Nat.le_refl _) (by omega)];exact cached)
      positive (ih (fun k l r => same k (by omega) r))

theorem first (h : Path xs i j p out) (pos : i < j) :
    ∃ a, read xs i = some a ∧ a.pay = p := by
  cases h with
  | nil => omega
  | link cached _ _ => exact ⟨_,cached,rfl⟩

theorem last (h : Path xs i j p out) (pos : i < j) :
    ∃ a, read xs (j-1) = some a ∧ a.get = out ∧ out ≠ 0 := by
  induction h with
  | nil => omega
  | @link i j out a cached positive rest ih =>
    by_cases more : i+1 < j
    · exact ih more
    have high := range rest
    have eq : j = i+1 := by omega
    have refl' {s t x : Nat} (h : Path xs s t x out) (e : s = t) : x = out := by
      cases h with
      | nil => rfl
      | link _ _ tail => have lo := range tail;omega
    have endEq := refl' rest eq.symm
    rw [eq]
    exact ⟨a,cached,endEq,endEq ▸ positive⟩

theorem cached (h : Path xs 0 xs.length p out) (nonempty : 0 < xs.length) :
    endpoints xs = some ⟨p,out⟩ ∧ out ≠ 0 := by
  obtain ⟨u,lo,eq⟩ := first h nonempty
  obtain ⟨v,hi,eq',pos⟩ := last h nonempty
  simp only [read,Option.bind_eq_some] at lo hi
  obtain ⟨l,x,y⟩ := lo
  obtain ⟨r,z,w⟩ := hi
  simp [endpoints,List.head?_eq_getElem?,List.getLast?_eq_getElem?,x,y,z,w,eq,eq',pos]

theorem changed (co : Coherent f) (ordinary : d ≠ Dir.valid) (inside : i < s.steps.length)
    (live : (invoke f s i d target).reason = none) : Change s (invoke f s i d target) i := by
  refine ⟨List.length_set,fun k ne => List.getElem?_set_ne (Ne.symm ne),?_⟩
  simp only [read,invoke,List.getElem?_set_self inside,Option.bind_some]
  exact co (ask s i d target) ordinary live

theorem outer (a : Change s z i) (b : Change z u i) : Change s u i :=
  ⟨b.1.trans a.1,fun k ne => (b.2.1 k ne).trans (a.2.1 k ne),b.2.2⟩

theorem single (hit : Change s z i) (ok : z.amount.get ≠ 0) :
    Path z.steps i (i+1) z.amount.pay z.amount.get :=
  .link hit.2.2 ok (.nil _ _)

end XRPL.StrandPath
