import DelegateUtils
import GateDispatch

/-! Eligibility at issue and at use. Stored permissions are read directly.
    An ordinary delegated request is also subject to the current type gate. -/
namespace XRPL.DelegatePolicy
open Activation (Rules typeGate)
open DelegateSet DelegateRegistry DelegateUtils
open CommonStages (Early)

variable {r : Rules} {old : Option Row} {k d flags v : Nat}
  {fields : List Nat} {semantic : Early}

theorem previous (well : Well old) (held : v ∈ values old) :
    ∃ prior, delegable prior v = true := by
  cases old with
  | none => simp [values] at held
  | some a =>
    obtain ⟨prior,ok⟩ := (well a rfl).2.2.2.2
    exact ⟨prior,ok _ held⟩

theorem bounded (openGate : typeGate r k = some true) : k < 65536 := by
  have typed : k ∈ Catalog.transactions := by
    by_cases h : k ∈ Catalog.transactions
    · exact h
    · have no := (Activation.unknown_iff (r := r) (k := k)).mpr h
      rw [no] at openGate
      contradiction
  have bounds : ∀ t ∈ Catalog.transactions, t < 65536 := by decide
  exact bounds _ typed

theorem current_whole (well : Well old) (openGate : typeGate r k = some true)
    (held : k+1 ∈ values old) : delegable r (k+1) = true := by
  obtain ⟨prior,ok⟩ := previous well held
  have eligible := (DelegateRegistry.whole_iff (bounded openGate)).mp ok
  exact (DelegateRegistry.whole_iff (bounded openGate)).mpr ⟨eligible.1,openGate⟩

theorem current_granular (openGate : typeGate r k = some true) (held : v ∈ granular old k) :
    delegable r v = true :=
  (DelegateRegistry.granular_iff (DelegateUtils.granular_iff.mp held).2).mpr openGate

/-- This filter is a comparison operation. The source performs no row rewrite here. -/
def eligible (r : Rules) (old : Option Row) : Option Row :=
  old.map (fun a => {a with permissions := a.permissions.filter (delegable r)})

theorem eligible_iff : v ∈ values (eligible r old) ↔ v ∈ values old ∧ delegable r v = true := by
  cases old <;> simp [eligible,values]

theorem unchanged_whole (well : Well old) (openGate : typeGate r k = some true) :
    whole (eligible r old) k = whole old k := by
  have same : k+1 ∈ values (eligible r old) ↔ k+1 ∈ values old :=
    eligible_iff.trans ⟨And.left,fun h => ⟨h,current_whole well openGate h⟩⟩
  simp [whole,same]

theorem unchanged_granular (openGate : typeGate r k = some true) :
    granular (eligible r old) k = granular old k := by
  unfold granular
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.contains_iff_mem,eligible_iff,beq_iff_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,(DelegateRegistry.granular_iff h.2).mpr openGate⟩,h.2⟩⟩

theorem unchanged (well : Well old) (openGate : typeGate r k = some true) :
    observations (eligible r old) k flags fields = observations old k flags fields := by
  have same : (eligible r old).isSome = old.isSome := by cases old <;> rfl
  simp only [observations,same,unchanged_whole well openGate,unchanged_granular openGate]

theorem after_flight {q : GateDispatch.Request} {c : GateDispatch.Calls}
    (ordinary : Activation.change q.tx.kind = false) (well : Well old)
    (pass : GateDispatch.check r q c = 0) :
    check q.tx.delegate (eligible r old) q.tx.kind q.tx.flags fields semantic =
      check q.tx.delegate old q.tx.kind q.tx.flags fields semantic := by
  rcases (GateDispatch.check_iff.mp pass).2.2 with system | ok
  · exact (Bool.false_ne_true (ordinary.symm.trans system.1)).elim
  · simp only [check,unchanged well ok.2.1]

theorem current_grant (well : Well old) (openGate : typeGate r k = some true)
    (pass : check (some d) old k flags fields semantic = .success) :
    ∃ v ∈ values old, delegable r v = true ∧ (v = k+1 ∨ target v = some k) := by
  rcases check_iff.mp pass with held | h
  · exact ⟨_,held,current_whole well openGate held,.inl rfl⟩
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h.1
    have mem := DelegateUtils.granular_iff.mp hv
    exact ⟨_,mem.1,current_granular openGate hv,.inr mem.2⟩


end XRPL.DelegatePolicy
