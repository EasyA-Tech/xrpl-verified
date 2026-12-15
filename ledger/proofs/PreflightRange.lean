import ApplySteps

/-! Rule out positive fee-claiming codes at every common preflight stage. -/
namespace XRPL.PreflightRange
open CommonFlight GateDispatch
open CommonStages (ite_eq_iff)

theorem first_bound (xs : List Int) (bound : ∀ x ∈ xs, x ≤ 0) : first xs ≤ 0 := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [List.forall_mem_cons] at bound
    rw [first]
    split
    · exact ih bound.2
    exact bound.1

theorem network_bound (kind n : Nat) (m : Option Nat) : networkCode kind n m ≤ 0 := by
  unfold networkCode
  split
  · decide
  split
  · split <;> decide
  cases m <;> simp <;> split <;> decide

theorem zero_bound (k n : Nat) (m : Option Nat) (z : Bool) (flags mask : Nat) :
    preflight0 k n m z flags mask ≤ 0 := by
  apply first_bound
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨by split <;> decide,network_bound ..,by split <;> decide,by split <;> decide⟩

theorem delegation_bound (e b g : Bool) (src : Nat) (d : Option Nat) :
    delegation e b g src d ≤ 0 := by
  unfold delegation
  split <;> repeat' first | decide | split

theorem keys_bound (a b : Bool) (f : List Nat → Bool) (sig : Sig) :
    keys a b f sig ≤ 0 := by
  unfold keys
  dsimp only
  repeat' first | decide | split

theorem sponsor_bound (c : Context) (t : Tx) : sponsor c t ≤ 0 := by
  unfold sponsor
  dsimp only
  repeat' first | exact keys_bound .. | decide | split

theorem first_stage (c : Context) (t : Tx) : preflight1 c t ≤ 0 := by
  apply first_bound
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨delegation_bound ..,zero_bound ..,by split <;> decide,by split <;> decide,
    keys_bound ..,by split <;> decide,by split <;> decide,by split <;> decide,
    sponsor_bound ..,by split <;> decide⟩

theorem simulate_bound (d : Bool) (s : Sig) (n : Int)
    (ret : simulation d s = some n) : n ≤ 0 := by
  unfold simulation at ret
  repeat' first | contradiction | (cases ret; decide) | split at ret

theorem second_stage (c : Context) (t : Tx) : preflight2 c t ≤ 0 := by
  rw [preflight2]
  cases eq : simulation c.dry t.sig with
  | some n => exact simulate_bound _ _ _ eq
  | none => dsimp only; repeat' first | decide | split

theorem generic_bound (r : Activation.Rules) (q : Request) (c : Calls)
    (specific : c.specific ≤ 0) (post : c.post ≤ 0) : generic r q c ≤ 0 := by
  apply first_bound
  simp only [stages,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨by split <;> decide,by split <;> decide,first_stage ..,
    by unfold preflightUniversal; split <;> decide,specific,second_stage ..,post⟩

theorem system_bound (r : Activation.Rules) (q : Request) : system r q ≤ 0 := by
  apply first_bound
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨zero_bound ..,by split <;> decide,by split <;> decide,by split <;> decide,by split <;> decide⟩

theorem range (r : Activation.Rules) (q : Request) (c : Calls)
    (specific : c.specific ≤ 0) (post : c.post ≤ 0) : check r q c ≤ 0 := by
  unfold check
  repeat' first | exact generic_bound r q c specific post | exact system_bound .. | decide | split

end XRPL.PreflightRange
