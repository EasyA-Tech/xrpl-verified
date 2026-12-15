import StatePush

/-! Synthetic fixture for callback generation, shared frame, and raw application.
    The commands here exercise the table interface independently of transaction
    dispatch or the rules that authorize particular ledger operations. -/
namespace XRPL.StateExample
open SHAMap (Key)
open StateTable
open StateJournal (snapshot state)
open TreeUpdate (sameKey)

def key (n : Fin 256) : Key := fun _ => n

def base (k : Key) : Option Accounting.Entry :=
  if sameKey k (key 1) then some (.account 100) else
  if sameKey k (key 2) then some (.account 20) else
  if sameKey k (key 3) then some (.escrow (some 30)) else
  if sameKey k (key 4) then some (.account 7) else
  if sameKey k (key 6) then some (.account 9) else
  if sameKey k (key 7) then some .other else none

def ops : List Command :=
  [.atKey (key 3) (.rawErase ⟨13,.escrow (some 30)⟩),
   .atKey (key 4) (.peek 14 true),
   .atKey (key 5) (.insert ⟨15,.other⟩),
   .atKey (key 1) (.peek 11 true),
   .atKey (key 2) (.peek 12 true),
   .atKey (key 1) (.write 11 (.account 78)),
   .atKey (key 2) (.erase 12),
   .burn 2,
   .atKey (key 2) (.insert ⟨22,.account 70⟩),
   .atKey (key 5) (.peek 35 true),
   .atKey (key 5) (.erase 15),
   .atKey (key 7) (.replace ⟨17,.other⟩),
   .atKey (key 1) (.update 11)]

def t := (run base ops).getD initial
def roster := domain ops [key 6]

def expected : List Accounting.Change :=
  [⟨some (.account 100),.account 78,false⟩,
   ⟨some (.account 20),.account 70,false⟩,
   ⟨some (.escrow (some 30)),.escrow (some 30),true⟩,
   ⟨some .other,.other,false⟩]

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem success : run base ops = some t := by
  have yes : (run base ops).isSome = true := by decide
  unfold t
  cases eq : run base ops <;> simp [eq] at yes ⊢

theorem actions :
    t.item (key 1) = .modify ⟨11,.account 78⟩ ∧
    t.item (key 2) = .modify ⟨22,.account 70⟩ ∧
    t.item (key 3) = .erase ⟨13,.escrow (some 30)⟩ ∧
    t.item (key 4) = .cache ⟨14,.account 7⟩ ∧
    t.item (key 5) = .empty ∧ t.item (key 6) = .empty ∧
    t.item (key 7) = .modify ⟨17,.other⟩ := by decide

theorem roster_exact : roster = [key 1,key 2,key 3,key 4,key 5,key 6,key 7] := by
  refine StateJournal.strict_ext rank _ _ (ascending _) ?_ ?_
  · decide
  · intro k
    simp [roster,mem_domain,ops,touched,or_assoc,or_left_comm,or_comm]

theorem callbacks : visits base t roster = expected := by rw [roster_exact]; rfl

theorem common : stable base t roster = [.account 7,.account 9] := by rw [roster_exact]; decide

theorem total_drops :
    Accounting.total (snapshot base roster) = 166 ∧
    Accounting.total (snapshot (result base t) roster) = 164 := by rw [roster_exact]; decide

theorem paid : t.destroyed = 2 := by rw [(run_fee success).1]; rfl

theorem checked : Accounting.accepts (visits base t roster) t.destroyed 2 = true := by
  rw [callbacks,paid]; decide

theorem accepted : StateJournal.Accepted roster base 166 ops t 2 :=
  ⟨success,covers success _,order_unique _,checked,by rw [paid]; decide⟩

theorem commit :
    Accounting.Commit (state base roster 166) (state (result base t) roster 164) 2 2 := by
  have hit := StateJournal.accepted_step accepted
  rw [paid] at hit
  exact hit

theorem applied : ∃ u, run base (StatePush.flush t roster) = some u ∧
    result base u = result base t ∧ Registered base u ∧ u.destroyed = 2 := by
  rw [← paid]
  exact StatePush.flush_initial (run_valid success) accepted.unique accepted.covers

theorem registered : Registered base t := by
  intro k
  by_cases inside : k ∈ touched ops
  · simp [ops,touched] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first | exact True.intro | rfl
  · rw [(frame_outside success inside).1]
    trivial

def childOps : List Command :=
  [.atKey (key 1) (.replace ⟨31,.account 77⟩),
   .atKey (key 3) (.insert ⟨33,.escrow (some 1)⟩),
   .atKey (key 2) (.replace ⟨32,.account 69⟩),
   .burn 1]

def child := (run (read base t) childOps).getD initial

theorem child_success : run (read base t) childOps = some child := by
  have yes : (run (read base t) childOps).isSome = true := by decide
  unfold child
  cases eq : run (read base t) childOps <;> simp [eq] at yes ⊢

theorem child_checked :
    Accounting.accepts (visits (read base t) child roster) child.destroyed 1 = true := by
  rw [roster_exact]
  decide

theorem child_covered : Covers child roster := by
  intro k active
  have inside := (mem_domain ..).mp (covers child_success [] k active)
  simp [childOps,touched] at inside
  rw [roster_exact]
  simp
  rcases inside with h|h|h <;> simp [h]

theorem nested :
    ∃ u, replay base t (StatePush.flush child roster) = some u ∧
      Covers u roster ∧ Registered base u ∧
      result base u = result (read base t) child ∧
      Accounting.Commit (state base roster 166) (state (result base u) roster 163) 3 3 := by
  have one : child.destroyed = 1 := by rw [(run_fee child_success).1]; rfl
  have bound : t.destroyed + child.destroyed < Accounting.cap := by rw [paid,one]; decide
  have hit := StatePush.merged_commit (run_valid success) (run_valid child_success) registered
    accepted.unique accepted.covers child_covered checked child_checked bound 166
  rw [paid,one] at hit
  exact hit

theorem rejected :
    (run base [.atKey (key 1) (.insert ⟨1,.other⟩)]).isNone = true ∧
    (run base [.atKey (key 1) (.peek 11 true),.atKey (key 1) (.erase 12)]).isNone = true ∧
    (run base [.burn Arithmetic.hi,.burn 1]).isNone = true ∧
    Accounting.accepts (visits base t roster) 1 2 = false ∧
    Accounting.accepts (visits base t roster) 2 1 = false := by
  rw [callbacks]; decide

end XRPL.StateExample
