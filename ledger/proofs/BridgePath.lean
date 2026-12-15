import BridgeStep
import BridgeShare

/-! Execute ordinary claims on one bridge. The claim counter, slots and
    post-fee account projection are carried from step to step. -/
namespace XRPL.BridgePath
open BridgePost (Ledger Outcome reject manual automatic)
open BridgeIDs (Claim State Step Edit Trace Valid)
open BridgeSetup (Spec Row Store key read)
open BridgeManual (Context)
open BridgeTransfer (Accounts total)
open BridgeFinalize (Input Covers)

structure Policy where
  localLock : Bool
  reward : Int
  signers : Nat → Except Int BridgeWitness.Env
  transfer : BridgeTransfer.Env
  divide : Int → Nat → Int
  reserve : Nat → Int
  insert : Nat → Nat → Option Nat
  remove : Nat → Nat → Nat → Bool

inductive Command where
  | reserve (x : BridgeAllocate.Request) (before : Int)
  | owner (x : BridgeManual.Request)
  | witness (a : BridgeAuto.Request) (p : BridgeAuto.Proof)

abbrev Action := Policy × Command

def row (b : Spec) (s : Ledger) (p : Policy) : Row :=
  {spec := b, account := BridgeSetup.door b p.localLock, page := 0,
    reward := p.reward, minimum := none, claim := s.ids.cursor}

def store (b : Spec) (s : Ledger) (p : Policy) : Store :=
  fun k => if k = key b p.localLock then some (row b s p) else none

def ctx (b : Spec) (s : Ledger) (p : Policy) : Context :=
  ⟨b,store b s p,p.signers,p.transfer,p.divide,p.remove⟩

def increment (s : Accounts) (a : Nat) : Accounts :=
  fun k => if k = a then (s k).map (fun v => {v with owners := v.owners+1}) else s k

def facts (s : Ledger) (p : Policy) (x : BridgeAllocate.Request) (before : Int) :
    BridgeAllocate.Facts :=
  let acct := s.balances x.owner
  ⟨acct.map (fun _ => before),p.reserve x.owner,acct.isSome,true,
    p.insert x.owner (BridgeIDs.next s.ids.cursor)⟩

def allocate (b : Spec) (s : Ledger) (p : Policy) (x : BridgeAllocate.Request)
    (before : Int) : Outcome :=
  match BridgeAllocate.allocate b (store b s p) x s.ids (facts s p x before) with
  | .error code => reject s code
  | .ok y => ⟨0,⟨y.state,increment s.balances x.owner⟩,.allocate y.id,none⟩

def apply (b : Spec) (s : Ledger) (a : Action) : Outcome :=
  match a with
  | (p,.reserve x before) => allocate b s p x before
  | (p,.owner x) => manual (ctx b s p) s x
  | (p,.witness x proof) => automatic (ctx b s p) s x proof

def run (b : Spec) (s : Ledger) : List Action → List Outcome × Ledger
  | [] => ([],s)
  | a :: as =>
    let o := apply b s a
    let (os,u) := run b o.ledger as
    (o::os,u)

variable {b : Spec} {p : Policy} {s u : Ledger} {as : List Action} {a : Action}
  {os : List Outcome} {xs : List Nat} {r : Row} {x : BridgeAllocate.Request} {before : Int}

theorem loaded (b : Spec) (s : Ledger) (p : Policy) :
    read (store b s p) b = some (row b s p) := by
  apply BridgeSetup.read_iff.mpr
  refine ⟨rfl,?_⟩
  by_cases eq : key b true = key b p.localLock
  · left; simp [store,eq]
  right
  have side : p.localLock = false := by
    cases h : p.localLock with
    | false => rfl
    | true => simp [h] at eq
  simp [store,BridgeSetup.readAt,eq,side] at *
  exact Or.inl eq

theorem synced (h : read (store b s p) b = some r) : r.claim = s.ids.cursor := by
  cases Option.some.inj (h.symm.trans (loaded b s p))
  rfl

theorem same_drops (m : Accounts) (k : Nat) :
    BridgeTransfer.drops (increment m k) = BridgeTransfer.drops m := by
  funext a
  by_cases eq : a = k <;> simp [BridgeTransfer.drops,increment,eq,Function.comp_def]

theorem created (b : Spec) (s : Ledger) (p : Policy) (x : BridgeAllocate.Request)
    (before : Int) :
    let o := allocate b s p x before
    Step s.ids o.edit o.ledger.ids ∧ o.paid = none ∧
      BridgeTransfer.drops o.ledger.balances = BridgeTransfer.drops s.balances ∧
      (o.code ≠ 0 → o = reject s o.code) ∧ (∀ id, o.edit ≠ .consume id) := by
  simp only [allocate]
  split
  · exact ⟨.skip _,rfl,rfl,fun _ => rfl,fun _ h => by contradiction⟩
  rename_i y h
  exact ⟨(BridgeAllocate.allocated h (fun _ => synced)).1,rfl,same_drops _ _,
    fun bad => (bad rfl).elim,fun _ he => by contradiction⟩

theorem effect (b : Spec) (s : Ledger) (a : Action) :
    let o := apply b s a
    Step s.ids o.edit o.ledger.ids := by
  rcases a with ⟨p,cmd⟩
  cases cmd with
  | reserve x prev => exact (created b s p x prev).1
  | owner x => exact (BridgeStep.by_owner (ctx b s p) s x).effect
  | witness x pr => exact (BridgeStep.by_witness (ctx b s p) s x pr).effect

theorem projected (h : run b s as = (os,u)) : Trace s.ids (os.map Outcome.edit) u.ids := by
  induction as generalizing s os with
  | nil =>
    cases h
    exact .nil _
  | cons a as ih =>
    cases ht : run b (apply b s a).ledger as with
    | mk tail v =>
      simp only [run,ht] at h
      cases h
      exact .cons (effect b s a) (ih ht)

theorem once (ok : Valid s.ids) (h : run b s as = (os,u)) :
    Valid u.ids ∧ s.ids.cursor ≤ u.ids.cursor ∧
      ((os.map Outcome.edit).filterMap BridgeIDs.consumed).Nodup :=
  ⟨BridgeIDs.valid ok (projected h),BridgeIDs.monotone ok (projected h),
    BridgeIDs.at_most_once ok (projected h)⟩

theorem no_second (ok : Valid s.ids) (h : run b s as = (os,u)) {k : Nat}
    (mem : Edit.consume k ∈ os.map Outcome.edit) :
    BridgeIDs.Retired u.ids k := by
  have tr := projected h
  suffices ∀ {first last : State} {es}, Valid first → Trace first es last →
      Edit.consume k ∈ es → BridgeIDs.Retired last k from this ok tr mem
  intro first last es valid path
  induction path with
  | nil => simp
  | cons one tail ih =>
    intro inside
    rcases List.mem_cons.mp inside with rfl|next
    · exact (BridgeIDs.never_again (BridgeIDs.step valid one)
        (BridgeIDs.after_consume valid one) tail).1
    exact ih (BridgeIDs.step valid one) next

def Covered (xs : List Nat) (o : Outcome) := ∀ i, o.paid = some i → Covers xs i

theorem one (b : Spec) (s : Ledger) (a : Action) (nd : xs.Nodup)
    (cover : Covered xs (apply b s a)) :
    total (apply b s a).ledger.balances xs = total s.balances xs := by
  rcases a with ⟨p,cmd⟩
  cases cmd with
  | reserve x prev =>
    unfold total
    rw [apply,(created b s p x prev).2.2.1]
  | owner x => exact BridgeStep.conserved (BridgeStep.by_owner (ctx b s p) s x) nd cover
  | witness x pr => exact BridgeStep.conserved (BridgeStep.by_witness (ctx b s p) s x pr) nd cover

theorem balance (h : run b s as = (os,u)) (nd : xs.Nodup)
    (cover : ∀ o ∈ os, Covered xs o) :
    total u.balances xs = total s.balances xs := by
  induction as generalizing s os with
  | nil => cases h; rfl
  | cons a rest ih =>
    cases ht : run b (apply b s a).ledger rest with
    | mk tail v =>
      simp only [run,ht] at h
      cases h
      exact (ih ht (fun o m => cover _ (List.mem_cons_of_mem _ m))).trans
        (one b s a nd (cover _ List.mem_cons_self))

theorem rolled (b : Spec) (s : Ledger) (a : Action) (fail : (apply b s a).code ≠ 0) :
    (apply b s a).ledger = s ∧ (apply b s a).edit = .skip := by
  rcases a with ⟨p,cmd⟩
  cases cmd with
  | reserve x prev =>
    rw [apply,(created b s p x prev).2.2.2.1 fail]; exact ⟨rfl,rfl⟩
  | owner x => exact (BridgeStep.by_owner (ctx b s p) s x).rolled fail
  | witness x pr => exact (BridgeStep.by_witness (ctx b s p) s x pr).rolled fail

theorem paid_iff (b : Spec) (s : Ledger) (a : Action) :
    (apply b s a).paid.isSome = true ↔ ∃ id, (apply b s a).edit = .consume id := by
  have reduce {id : Nat} {c : Context} {o : Outcome} (h : BridgeStep.Correct c s id o) :
      o.paid.isSome = true ↔ ∃ k, o.edit = .consume k := by
    rw [← BridgeStep.paid_iff h]
    rcases h.kind with eq|eq|eq <;> simp [eq]
  rcases a with ⟨p,cmd⟩
  cases cmd with
  | reserve x prev =>
    have h := created b s p x prev
    simp [apply,h.2.1,h.2.2.2.2]
  | owner x => exact reduce (BridgeStep.by_owner (ctx b s p) s x)
  | witness x pr => exact reduce (BridgeStep.by_witness (ctx b s p) s x pr)

end XRPL.BridgePath
