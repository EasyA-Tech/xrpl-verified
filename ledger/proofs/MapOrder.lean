import DirectoryBookCheck

/-! Strict unsigned order is the order of the first distinct branch.
    This holds without any assumptions about SHA-512Half. -/
namespace XRPL.MapOrder
open SHAMap (Key Blob selectBranch)
open CredDomainKeys (unsigned)

def value (m : Nat) (xs : Blob) := xs.foldl (fun acc b => acc*256 + b.val) m

theorem less (xs ys : Blob) (len : xs.length = ys.length) {m n : Nat} (lt : m < n) :
    value m xs < value n ys := by
  induction xs generalizing ys m n with
  | nil =>
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp len.symm
    exact lt
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      exact ih ys (Nat.succ.inj len) (m := m*256 + a.val) (n := n*256 + b.val) (by omega)

theorem bytes {n : Nat} (a b : Fin n → Fin 256) (i : Fin n)
    (early : ∀ j, j < i → a j = b j) (lt : a i < b i) (m : Nat) :
    value m (List.ofFn a) < value m (List.ofFn b) := by
  induction n generalizing m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    refine Fin.cases ?_ (fun k => ?_) i early lt
    · intro _ l
      exact less _ _ (by simp) (m := m*256 + (a 0).val) (n := m*256 + (b 0).val) (by omega)
    · intro prior last
      change value (m*256 + (a 0).val) _ < value (m*256 + (b 0).val) _
      rw [prior 0 (show 0 < k.val + 1 from Nat.zero_lt_succ _)]
      exact ih (fun j => a j.succ) (fun j => b j.succ) k
        (fun j h => prior j.succ (Nat.succ_lt_succ (Fin.lt_def.mp h))) last _

theorem branch {a b : Key} {d : Nat} (ok : d < 64)
    (early : ∀ j < d, selectBranch a j = selectBranch b j)
    (lt : selectBranch a d < selectBranch b d) : unsigned a < unsigned b := by
  let i : Fin 32 := ⟨d/2,by omega⟩
  have index : i.val = d/2 := rfl
  apply bytes a b i _ _ 0
  · intro j pre
    apply Fin.ext
    rw [← SHAMap.byte_reconstruction a j,← SHAMap.byte_reconstruction b j,
      early (2*j.val) (by omega),early (2*j.val+1) (by omega)]
  rw [Fin.lt_def,← SHAMap.byte_reconstruction a i,← SHAMap.byte_reconstruction b i]
  rw [Fin.lt_def] at lt
  by_cases e : d = 2*i.val
  · rw [← e]
    omega
  have o : d = 2*i.val+1 := by omega
  rw [early (2*i.val) (by omega),← o]
  omega

end XRPL.MapOrder
