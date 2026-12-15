import InvariantProposal
import SponsorArithmetic
import AccountDelete

/-! Synthetic memberships and counts over the actual keyed callback
    generator. The fixture intentionally isolates these three checks. -/
namespace XRPL.SponsorCases
open InvariantSponsor
open InvariantProposal (Env check)
open InvariantView (Context Attempt Ready)
open SHAMap (Key Hash)
open TreeUpdate (sameKey)

def rules : Activation.Rules := ⟨[],[AmendmentTable.featureCosign.id]⟩

def key (n : Fin 256) : Key := fun _ => n

def base (k : Key) : Option Accounting.Entry :=
  if sameKey k (key 1) then some (.account 100) else
  if sameKey k (key 2) then some (.account 500) else none

def ctx : Context := ⟨base,95,rules,1⟩

def ops : List StateTable.Command :=
  [.atKey (key 3) (.insert ⟨13,.other⟩),
   .atKey (key 1) (.replace ⟨11,.account 99⟩),
   .atKey (key 2) (.replace ⟨12,.account 500⟩)]

def facts (k : Key) : InvariantCleanup.Facts :=
  if sameKey k (key 1) then {owners := 5, sponsoredOwnerCount := true, sponsor := true} else
  if sameKey k (key 2) then {sponsoringOwnerCount := true, sponsoringAccountCount := true}
  else {newOther := 145, sponsor := true}

def data (k : Key) : Fields :=
  if sameKey k (key 1) then {terminal := {sponsored := 5}} else
  if sameKey k (key 2) then {terminal := {sponsoring := 5, accounts := 1}}
  else {newObject := {proposedType := 0}}

def trial : Attempt :=
  ⟨ops,(StateTable.run base ops).getD StateTable.initial,facts,{entries := 0}⟩

def callbacks := rows ctx trial data

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem keys : StateTable.domain trial.ops [] = [key 1,key 2,key 3] := by
  refine StateJournal.strict_ext StateTable.rank _ _ (StateTable.ascending _) ?_ ?_
  · decide
  · intro k
    simp [StateTable.mem_domain,trial,ops,StateTable.touched,or_assoc,or_left_comm,or_comm]

theorem execution : StateTable.run ctx.base trial.ops = some trial.table := by
  change StateTable.run base ops = some ((StateTable.run base ops).getD StateTable.initial)
  have success : (StateTable.run base ops).isSome = true := by decide
  cases h : StateTable.run base ops <;> simp [h] at success ⊢

theorem ready : Ready ctx trial 0 1 := by
  have edits : InvariantView.changes ctx trial = [
      ⟨some (.account 100),.account 99,false⟩,
      ⟨some (.account 500),.account 500,false⟩,
      ⟨none,.other,false⟩] := by rw [InvariantView.changes,keys]; rfl
  refine ⟨execution,by decide,by rw [edits]; decide,?_,by unfold InvariantWords.fits; decide,
    by unfold InvariantWords.fits; decide,by decide⟩
  rw [edits]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold Accounting.bounded
  decide

theorem arithmetic : SponsorArithmetic.Defined callbacks := by
  apply SponsorArithmetic.sized
  rw [callbacks,row_count,InvariantView.changes,keys]; decide

theorem all_three :
    owners callbacks = true ∧ accounts callbacks = true ∧
    check rules 95 0 {} callbacks = true := by
  rw [callbacks,rows,keys]
  decide

theorem finite : SponsorArithmetic.finite callbacks = some (true,true) := by
  rw [SponsorArithmetic.equivalent arithmetic,all_three.1,all_three.2.1]

theorem movements :
    movement callbacks .sponsored = 5 ∧ movement callbacks .sponsoring = 5 ∧
    movement callbacks .objects = 5 ∧ movement callbacks .accounts = 1 ∧
    movement callbacks .presence = 1 := by
  rw [callbacks,rows,keys]; decide

theorem mismatch :
    check rules 95 147 {} callbacks = false ∧ check rules 94 0 {} callbacks = false ∧
    check ⟨[],[]⟩ 94 0 {} callbacks = true := by
  rw [callbacks,rows,keys]; decide

def changed (k : Key) : Fields :=
  if sameKey k (key 3) then {newObject := {proposedType := 71}} else data k

def lower (k : Key) := {trial with lookups := fun j => if sameKey k j then {(facts j) with owners := 4} else facts j}

def noRelationship := {trial with lookups := fun k => if sameKey k (key 1) then {(facts k) with sponsor := false} else facts k}

theorem distinct_conditions :
    owners (rows ctx trial changed) = false ∧
    owners (rows ctx (lower (key 1)) data) = false ∧
    accounts (rows ctx noRelationship data) = false := by
  have same : (lower (key 1)).ops = trial.ops := rfl
  have same₂ : noRelationship.ops = trial.ops := rfl
  simp only [rows,same,same₂,keys]
  decide

/-- Successful ordinary and failed fee-claim outcomes are both eligible
    for deleting a proposal together with a deleted Ticket. -/
def deleted (k : Key) (tag : Nat) (f : Fields) : Row :=
  (k,⟨⟨some .other,.other,true⟩,{oldOther := tag,newOther := tag}⟩,f)

def cancellation (k : Key) (ref : Coordinates) :=
  deleted k 145 {oldTicket := ref}

def consumption (h : Hash) (ref : Coordinates) :=
  deleted (h (InvariantProposal.ticketInput ref)) 84 {finalTicket := ref}

theorem linked_delete (h : Hash) (k : Key) (ref : Coordinates) (rc : Int) :
    check rules 0 rc {hash := h} [cancellation k ref,consumption h ref] = true := by
  apply (InvariantProposal.check_iff (by simp)).mpr
  intro _
  refine ⟨?_,?_,?_⟩
  · simp [InvariantProposal.live,cancellation,consumption,deleted]
  · simp only [InvariantProposal.Effects,InvariantProposal.count]
    simp [InvariantProposal.Paired,InvariantProposal.created,InvariantProposal.modified,
      InvariantProposal.erased,InvariantProposal.proposal,InvariantProposal.ticketDeleted,
      InvariantProposal.consistent,cancellation,consumption,deleted,InvariantCleanup.source,
      InvariantCleanup.target,InvariantCleanup.tag,InvariantProposal.ticketKey]
  · simp

theorem orphan (h : Hash) (k : Key) (ref : Coordinates) (rc : Int) :
    check rules 0 rc {hash := h,existsProposal := fun _ => true}
      [cancellation k ref,consumption h ref] = false := by
  rw [← Bool.not_eq_true,InvariantProposal.check_iff (by simp)]
  intro pass
  have enabled : Activation.Active rules AmendmentTable.featureCosign.id := by
    exact Activation.enabled_iff.mp (by decide)
  have none := InvariantProposal.no_orphan (pass enabled)
    (List.mem_cons_of_mem _ List.mem_cons_self) (by rfl)
  contradiction

theorem cancel_only (h : Hash) (k : Key) (ref : Coordinates) :
    check rules 94 0 {hash := h} [cancellation k ref] = true ∧
    check rules 94 147 {hash := h} [cancellation k ref] = false ∧
    check rules 0 0 {hash := h} [cancellation k ref] = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem commit :
    Accounting.Commit (StateJournal.state base (StateTable.domain ops []) 600)
      (StateJournal.state (StateTable.result base trial.table) (StateTable.domain ops []) 599)
      1 1 := by
  have hit : StateTable.run base (ops ++ [.burn 1]) =
      some {trial.table with destroyed := 1} := by
    have one : StateTable.step base trial.table (.burn 1) =
        some {trial.table with destroyed := 1} := by
      apply (StateTable.burn_iff (StateTable.run_valid execution)).mpr
      have fresh := ready.fresh
      rw [fresh,Int.zero_add]
      exact ⟨by decide,by decide,rfl⟩
    have first : StateTable.replay base StateTable.initial ops = some trial.table := execution
    unfold StateTable.run
    rw [StateTable.replay_append,first]
    change StateTable.replay base trial.table [.burn 1] = _
    rw [StateTable.replay,one]; rfl
  have ok : Accounting.accepts (StateTable.visits base trial.table
      (StateTable.domain trial.ops [])) 1 1 = true := by
    rw [keys]; decide
  exact StateJournal.committed (StateTable.run_valid hit) ok 600

open DeleteEligibility (ID Snapshot Tx)

/-- The two fields relevant to the count-versus-presence check on account
    deletion. Other effects of child-object cleanup are outside this pair. -/
def accountPair (a : AccountDelete.Apply) (src dst : Key) : List Row :=
  let endState := AccountDelete.effect a
  let count := endState.destination.sponsoring
  [(src, ⟨⟨some (.account a.srcAccount.balance),.account endState.erased.balance,true⟩,
      {sponsor := endState.erased.sponsor.isSome}⟩,
      {oldSponsor := a.srcAccount.sponsor.isSome}),
   (dst, ⟨⟨some (.account a.dstAccount.balance),.account endState.destination.balance,false⟩,
      {sponsor := endState.destination.sponsor.isSome, sponsoringAccountCount := count != 0}⟩,
      {oldSponsor := a.dstAccount.sponsor.isSome,previous := {accounts := a.dstAccount.sponsoring},
       terminal := {accounts := count}})]

theorem account_movement (a : AccountDelete.Apply) (src dst : Key) :
    movement (accountPair a src dst) .accounts =
      ((AccountDelete.effect a).destination.sponsoring.toNat : Int) -
        a.dstAccount.sponsoring.toNat ∧
    movement (accountPair a src dst) .presence = -(a.srcAccount.sponsor.isSome.toNat : Int) := by
  have canonical (x : Word) : (if x != 0 then x else 0) = x := by
    by_cases h : x = 0
    · subst x; rfl
    · simp only [if_pos (bne_iff_ne.mpr h)]
  simp only [accountPair,movement_cons,movement_nil,delta,before,after,snapshot,counts,
    InvariantCleanup.source,InvariantCleanup.target,Option.map_some,InvariantCleanup.tag,
    beq_self_eq_true,if_true,Bool.true_and,canonical, Bool.false_eq_true,if_false]
  simp only [AccountDelete.effect]
  cases h : a.srcAccount.sponsor <;> simp [Option.map,InvariantCleanup.tag]

theorem account_delete {r : Activation.Rules} {tx : Tx} {s : Snapshot} {a : AccountDelete.Apply}
    {ctx : CommonFlight.Context} {common : CommonFlight.Tx}
    (ok : AccountDelete.result r tx ctx common s a = some 0)
    (link : AccountDelete.Consistent s a) (src dst : Key) :
    accounts (accountPair a src dst) = true := by
  rw [accounts_iff,AccountOK,(account_movement a src dst).1,(account_movement a src dst).2]
  cases h : a.srcAccount.sponsor with
  | none => simp [AccountDelete.effect,h]
  | some id =>
    have same := (AccountDelete.sponsor_count ok link id h).2
    change _ = -(1 : Int)
    omega

end XRPL.SponsorCases
