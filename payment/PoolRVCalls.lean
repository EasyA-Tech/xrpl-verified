import PoolRVSigned

namespace XRPL.PoolRVCalls
open PoolRV PoolRVSigned Op

def covered (n : Nat) := n = 0 ∨ n = 10 ∨ n = 11 ∨ n = 12

def allowed : Op → Prop
  | .invalid | .ret => True
  | .addi _ x _ | .srli _ x _ => covered x
  | .add _ x y | .sub _ x y | .beq x y _ | .bge x y _ => covered x ∧ covered y

def agree (r u : Reg) := ∀ n, covered n → r n = u n

theorem update {r u : Reg} (h : agree r u) (n : Nat) (w : W) :
    agree (write r n w) (write u n w) := by
  intro i ok
  simp only [write,h i ok]

theorem independent {code : List Op} (ok : ∀ op ∈ code, allowed op)
    (fuel pc : Nat) {r u : Reg} (h : agree r u) : run code fuel pc r = run code fuel pc u := by
  induction fuel generalizing pc r u with
  | zero => rfl
  | succ n ih =>
    have valid : allowed (code[pc]?.getD .invalid) := by
      by_cases l : pc < code.length
      · rw [List.getElem?_eq_getElem l]
        exact ok _ (List.getElem_mem l)
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt l)]
        exact True.intro
    rw [run,run]
    cases e : code[pc]?.getD .invalid <;> rw [e] at valid <;> dsimp only
    case ret => exact congrArg some (h 10 (.inr (.inl rfl)))
    case addi | srli =>
      rw [h _ valid]
      exact ih _ (update h _ _)
    case add | sub =>
      rw [h _ valid.1,h _ valid.2]
      exact ih _ (update h _ _)
    case beq | bge =>
      rw [h _ valid.1,h _ valid.2]
      exact ih _ h

theorem insensitive {code : Code} (r : Reg) (z : r 0 = 0)
    (uses : ∀ op ∈ code.map decode, allowed op)
    (init : (code.map decode)[0]? = some (.addi 12 0 (-1))) :
    run (code.map decode) 15 0 r = eval code (r 10) (r 11) := by
  rw [eval,run,run,init]
  dsimp only [Option.getD]
  apply independent uses
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl
  all_goals simp [write,z,start]

theorem all (r : Reg) (z : r 0 = 0) :
    (run (addFits.map decode) 15 0 r,run (addValue.map decode) 15 0 r) =
      spec ((r 10).toInt+(r 11).toInt) ∧
    (run (subFits.map decode) 15 0 r,run (subValue.map decode) 15 0 r) =
      spec ((r 10).toInt-(r 11).toInt) := by
  obtain ⟨a,b,c,d⟩ := PoolRVPath.decoded
  have h₁ := insensitive (code := addFits) r z
    (by rw [a]; simp [PoolRVPath.addCode,allowed,covered]) (by rw [a]; rfl)
  have h₂ := insensitive (code := addValue) r z
    (by rw [b]; simp [PoolRVPath.addCode,allowed,covered]) (by rw [b]; rfl)
  have h₃ := insensitive (code := subFits) r z
    (by rw [c]; simp [PoolRVPath.subCode,allowed,covered]) (by rw [c]; rfl)
  have h₄ := insensitive (code := subValue) r z
    (by rw [d]; simp [PoolRVPath.subCode,allowed,covered]) (by rw [d]; rfl)
  rw [h₁,h₂,h₃,h₄]
  exact ⟨PoolRVSigned.add _ _,PoolRVSigned.sub _ _⟩

end XRPL.PoolRVCalls
