import PayPathSeq

/-! All accounts decodable in the required-field profile are enumerated
    from the tree itself. The support theorem needs no caller roster. -/
namespace XRPL.PayUniverse
open SHAMap PayPath
open PaySequence (seq)
open PayInput (Case Ready)
open StateTable (order touched)
open RootCodec (decode)
open Mutation (layout canonical Region)

def collect : Tree → List Key
  | .empty => []
  | .leaf bs k => if (decode bs).isSome then [k] else []
  | .inner c => (List.ofFn (fun i => collect (c i))).flatten

def accounts (t : Tree) := order (collect t)

variable {t : Tree} {k : Key} {P : Region} {d : Nat}

theorem locate (ok : layout P d t) :
    k ∈ collect t ↔ ∃ bs r, lookup k d t = some bs ∧ decode bs = some r := by
  induction t generalizing d P with
  | empty => simp [collect,lookup]
  | leaf data q =>
    cases val : decode data <;>
      by_cases same : q = k <;> simp [collect,val,lookup,same,Ne.symm,eq_comm]
  | inner c ih =>
    rw [layout] at ok
    rw [collect,List.mem_flatten]
    constructor
    · rintro ⟨sub,mem,hit⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      obtain ⟨bs,r,found,read⟩ := (ih i (ok.2 i)).mp hit
      exact ⟨bs,r,Mutation.lift_child ok found,read⟩
    rintro ⟨bs,r,found,read⟩
    rw [lookup,if_pos ok.1] at found
    exact ⟨_,List.mem_ofFn.mpr ⟨selectBranch k d,rfl⟩,
      (ih _ (ok.2 _)).mpr ⟨bs,r,found,read⟩⟩

theorem members (ok : Mutation.canonical t) :
    k ∈ accounts t ↔ seq t k ≠ none := by
  rw [accounts,StateTable.mem_order,locate ok.1.1,PaySequence.seq,RootView.read]
  cases lookup k 0 t with
  | none => simp
  | some bs => cases h : decode bs <;> simp [h]

theorem sorted (ok : Mutation.canonical t) :
    (accounts t).Nodup ∧ (∀ k, k ∈ accounts t ↔ ∃ r, RootView.read t k = some r) := by
  refine ⟨StateTable.order_unique _,?_⟩
  intro j
  rw [members ok,PaySequence.seq]
  cases RootView.read t j <;> simp

variable {sys : System} {s v : State} {i : Input} {child : Child}
  {is : List Input} {ds : List Child}

theorem canonical_end (tr : Trace sys s is ds v) (ok : Mutation.canonical s.tree) :
    Mutation.canonical v.tree := by
  induction tr with
  | nil => exact ok
  | cons h _ ih => exact ih (PayPath.canonical h)

theorem stable (tr : Trace sys s is ds v) (ok : Mutation.canonical s.tree) :
    accounts v.tree = accounts s.tree := by
  refine StateJournal.strict_ext StateTable.rank _ _
    (StateTable.ascending _) (StateTable.ascending _) ?_
  intro j
  rw [members ok,members (canonical_end tr ok)]
  exact not_congr (PayPathSeq.absent tr j)

theorem burn (os : List StateTable.Command) (fee : Int) :
    touched (os ++ [.burn fee]) = touched os := by
  induction os with
  | nil => rfl
  | cons head _ ih => cases head <;> simp [touched,ih]

theorem keys {z : Case} (h : Ready z) :
    k ∈ PayCertificate.keys z ↔ k = z.src ∨
      (PayDispatch.stage z = .original ∧ k = z.dst) := by
  unfold PayCertificate.keys InvariantCommit.support InvariantCommit.operations
  rw [PayCertificate.selection h]
  change k ∈ touched (if z.p.fee = 0 then PayStage.ops z (PayDispatch.stage z)
    else PayStage.ops z (PayDispatch.stage z) ++ [.burn z.p.fee]) ↔ _
  have eq (os : List StateTable.Command) :
      touched (if z.p.fee = 0 then os else os ++ [.burn z.p.fee]) = touched os := by
    split
    · rfl
    exact burn ..
  rw [eq]
  cases PayDispatch.stage z <;>
    simp [PayStage.ops,PayOps.touched_pay,PayOps.touched_reset]

theorem cover {z : Case} (h : Ready z) (a : RootView.read t z.src = some z.a)
    (b : RootView.read t z.dst = some z.b) (ok : Mutation.canonical t) :
    order (PayCertificate.keys z ++ collect t) = accounts t := by
  refine StateJournal.strict_ext StateTable.rank _ _
    (StateTable.ascending _) (StateTable.ascending _) ?_
  intro j
  rw [StateTable.mem_order,List.mem_append,keys h]
  refine ⟨?_,fun hit => Or.inr ((StateTable.mem_order j _).mp hit)⟩
  rintro ((rfl|⟨_,rfl⟩)|hit)
  · exact ((sorted ok).2 _).mpr ⟨_,a⟩
  · exact ((sorted ok).2 _).mpr ⟨_,b⟩
  exact (StateTable.mem_order _ _).mpr hit

end XRPL.PayUniverse
