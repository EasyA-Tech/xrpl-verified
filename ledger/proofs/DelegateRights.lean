import DelegateBook
import DelegateTypes

/-! Provenance of permission checks with independently evolving amendment rules. -/
namespace XRPL.DelegateRights
open DelegateBook
open DelegateRegistry (delegable target)

def Authorization (es : List Event) (k : DelegateSet.Key) (v : Nat) :=
  ∃ e, Latest empty k es e ∧ e.request.tx.delegate = none ∧
    v ∈ e.x.permissions ∧ delegable e.rules v = true

variable {es : List Event} {k : DelegateSet.Key} {v : Nat} {e : Event}
  {r : Activation.Rules} {p : DelegateTypes.Packet} {d : Nat}

theorem history_iff : Authorization es k v ↔ v ∈ rights (run empty es) k := by
  constructor
  · rintro ⟨e,last,_,mem,_⟩
    rwa [(latest_rights last).1]
  intro mem
  cases live : run empty es k with
  | none => simp [rights,live] at mem
  | some row =>
    obtain ⟨e,last,_⟩ := latest live
    rw [(latest_rights last).1] at mem
    obtain ⟨_,self,_,_,_,auth⟩ := latest_authority last
    exact ⟨e,last,self,mem,auth _ mem⟩

theorem after_change (last : Latest empty k es e) :
    Authorization es k v ↔ v ∈ e.x.permissions := by
  rw [history_iff,(latest_rights last).1]

theorem current {kind flags : Nat} {fields : List Nat} {semantic : CommonStages.Early}
    (gate : Activation.typeGate r kind = some true)
    (pass : DelegateUtils.check (some d) (run empty es k) kind flags fields semantic = .success) :
    ∃ v, Authorization es k v ∧ delegable r v = true ∧ (v = kind+1 ∨ target v = some kind) := by
  obtain ⟨v,mem,enabled,selects⟩ := DelegatePolicy.current_grant
    (history fresh es k).2 gate pass
  exact ⟨v,history_iff.mpr mem,enabled,selects⟩

theorem revoked {kind flags : Nat} {fields : List Nat} {semantic : CommonStages.Early}
    (last : Latest empty k es e) (noneLeft : e.x.permissions = []) :
    DelegateUtils.check (some d) (run empty es k) kind flags fields semantic ≠ .success := by
  rw [(latest_rights last).2.mpr noneLeft]
  intro h
  rcases DelegateUtils.check_iff.mp h with h|h
  · simp [DelegateUtils.values] at h
  have held := h.1
  obtain ⟨_,mem⟩ := List.exists_mem_of_ne_nil _ held
  have falseMem := (DelegateUtils.granular_iff.mp mem).1
  simp [DelegateUtils.values] at falseMem

def Present (es : List Event) (p : DelegateTypes.Packet) :=
  ∀ d, p.q.tx.delegate = some d →
    Authorization es (p.q.tx.src,d) (p.q.tx.kind+1)

def check (es : List Event) (p : DelegateTypes.Packet) :=
  DelegateTypes.check (table (run empty es)) p

theorem exact_pass : check es p = 0 ↔ GateDispatch.check p.r p.q p.c = 0 ∧ Present es p := by
  rw [check,DelegateTypes.pass_iff]
  refine and_congr_right fun _ => ?_
  unfold DelegateGrant.allows Present
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [history_iff]
  unfold table rights
  cases run empty es (p.q.tx.src,a) <;> simp

theorem use_grant (sent : p.q.tx.delegate = some d) (ok : check es p = 0) :
    Activation.Active p.r AmendmentTable.featurePermissionDelegationV1_1.id ∧
    delegable p.r (p.q.tx.kind+1) = true ∧ d ≠ p.q.tx.src ∧
    Authorization es (p.q.tx.src,d) (p.q.tx.kind+1) := by
  obtain ⟨active,eligible,other,_⟩ := DelegateTypes.delegated sent ok
  exact ⟨active,eligible,other,(exact_pass.mp ok).2 d sent⟩

theorem withdrawn (sent : p.q.tx.delegate = some d)
    (last : Latest empty (p.q.tx.src,d) es e) (abs : p.q.tx.kind+1 ∉ e.x.permissions) :
    check es p ≠ 0 := by
  intro pass
  exact abs ((after_change last).mp ((exact_pass.mp pass).2 d sent))


end XRPL.DelegateRights
