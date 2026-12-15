import BridgeAuto

/-! Ordinary bridge claims, in the payment sandbox after common fee
    handling. Both manual and automatic settlement use KeepClaim. -/
namespace XRPL.BridgePost
open BridgeIDs (State Claim Edit Step update)
open BridgeManual (Context)
open BridgeTransfer (Accounts)
open BridgeFinalize (run ter auto Input)

structure Ledger where
  ids : State
  balances : Accounts

structure Outcome where
  code : Int
  ledger : Ledger
  edit : Edit
  paid : Option Input

def reject (s : Ledger) (code : Int) : Outcome := ⟨code,s,.skip,none⟩

def consume (s : Ledger) (id : Nat) (accounts : Accounts) (i : Input) : Outcome :=
  ⟨0,⟨update s.ids id none,accounts⟩,.consume id,some i⟩

def retain (s : Ledger) (id : Nat) (v : BridgeAuto.Ready) : Outcome :=
  let row := {v.row with votes := v.update.votes}
  ⟨0,⟨update s.ids id (some row),s.balances⟩,.amend id,none⟩

def manual (c : Context) (s : Ledger) (x : BridgeManual.Request) : Outcome :=
  match BridgeManual.authorize c s.ids s.balances x with
  | .error code => reject s code
  | .ok v =>
    let i := BridgeManual.input c x v
    let r := run c.transfer s.balances i
    if ter r = 0 then consume s x.id r.accounts i else reject s (ter r)

def finish (c : Context) (s : Ledger) (id : Nat) (v : BridgeAuto.Ready) (i : Input) : Outcome :=
  let r := run c.transfer s.balances i
  let code := auto r v.update.changed
  if code ≠ 0 then reject s code
  else if r.removed then consume s id r.accounts i
  else ⟨0,⟨(retain s id v).ledger.ids,r.accounts⟩,.amend id,none⟩

def automatic (c : Context) (s : Ledger) (x : BridgeAuto.Request) (p : BridgeAuto.Proof) :
    Outcome :=
  match BridgeAuto.authorize c s.ids x p with
  | .error code => reject s code
  | .ok v =>
    match BridgeAuto.attempt c x v with
    | none => retain s x.id v
    | some i => finish c s x.id v i

variable {c : Context} {s : Ledger} {x : BridgeManual.Request} {a : BridgeAuto.Request}
    {p : BridgeAuto.Proof} {id : Nat} {v : BridgeAuto.Ready} {i : Input}

theorem ordinary (hit : BridgeAuto.attempt c a v = some i) :
    i.keep = true ∧ i.claimPresent = true ∧ i.owner = v.row.owner ∧
    i.pool = v.row.reward ∧ i.amount = a.amount ∧ i.bypass = false ∧ i.tag = false := by
  simp only [BridgeAuto.attempt,Option.bind_eq_bind,Option.bind_eq_some] at hit
  obtain ⟨_,_,_,_,eq⟩ := hit
  cases Option.some.inj eq
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem no_post (keep : i.keep = true)
    (fail : ter (run c.transfer s.balances i) ≠ 0)
    (soft : ter (run c.transfer s.balances i) ≠ -195) :
    (run c.transfer s.balances i).accounts = s.balances := by
  let m := BridgeTransfer.transfer c.transfer s.balances (BridgeFinalize.mainRequest i)
  let r := BridgeFinalize.rewards c.transfer i m
  by_cases main : m.code = 0
  · by_cases reward : r.code = 0
    · have bad : i.dirOK = false ∧ i.claimPresent = true := by
        cases d : i.dirOK
        · refine ⟨rfl,?_⟩
          cases eq : i.claimPresent with
          | true => rfl
          | false => exact False.elim (fail ((BridgeFinalize.success_iff ..).mpr
              ⟨main,reward,fun h => by simp [eq] at h⟩))
        exact False.elim (fail ((BridgeFinalize.success_iff ..).mpr ⟨main,reward,fun _ => d⟩))
      apply False.elim
      apply soft
      change ter (BridgeFinalize.finish c.transfer s.balances i m) = _
      change (BridgeFinalize.rewards c.transfer i m).code = 0 at reward
      simp [BridgeFinalize.finish,BridgeFinalize.afterReward,BridgeFinalize.complete,
        main,reward,bad.1,bad.2,ter,BridgeFinalize.severe,BridgeFinalize.tef]
    change (BridgeFinalize.finish c.transfer s.balances i m).accounts = _
    change (BridgeFinalize.rewards c.transfer i m).code ≠ 0 at reward
    simp [BridgeFinalize.finish,BridgeFinalize.afterReward,main,reward,keep]
  change (BridgeFinalize.finish c.transfer s.balances i m).accounts = _
  simp [BridgeFinalize.finish,main,keep]

theorem finish_eq (keep : i.keep = true) (present : i.claimPresent = true)
    (changed : v.update.changed = true) :
    let r := run c.transfer s.balances i
    finish c s id v i =
      if ter r = 0 then consume s id r.accounts i
      else if ter r = 144 ∨ ter r = -195 then reject s (ter r)
      else retain s id v := by
  dsimp only [finish]
  let r := run c.transfer s.balances i
  by_cases ok : ter r = 0
  · have removed : r.removed = true := (BridgeFinalize.success ok).2.1.trans present
    simp only [← show r = run c.transfer s.balances i from rfl,auto,ok,removed]
    simp
  have stayed : r.removed = false := (BridgeFinalize.kept_failure keep ok).2
  by_cases err : ter r = 144 ∨ ter r = -195
  · rcases err with err|err <;> simp [← show r = run c.transfer s.balances i from rfl,auto,err]
  have same : r.accounts = s.balances := no_post keep ok (fun e => err (.inr e))
  have gate : auto r v.update.changed = 0 := (BridgeFinalize.auto_iff ..).mpr
    (.inr ⟨changed,not_or.mp err⟩)
  simp only [← show r = run c.transfer s.balances i from rfl,gate,ne_eq,not_true,if_false,
    stayed,Bool.false_eq_true,ok,err,same]
  rfl

theorem manual_paid : (manual c s x).paid = some i ↔
    ∃ v, BridgeManual.Allowed c s.ids s.balances x v ∧
      i = BridgeManual.input c x v ∧ ter (run c.transfer s.balances i) = 0 := by
  constructor
  · intro h
    unfold manual at h
    split at h
    · contradiction
    rename_i v ok
    dsimp only at h
    split at h
    · rename_i hit
      cases Option.some.inj h
      exact ⟨v,BridgeManual.allowed ok,rfl,hit⟩
    contradiction
  rintro ⟨v,ok,rfl,hit⟩
  simp [manual,BridgeManual.authorize_iff.mpr ok,hit,consume]

theorem auto_paid : (automatic c s a p).paid = some i ↔
    ∃ v, BridgeAuto.Allowed c s.ids a p v ∧ BridgeAuto.attempt c a v = some i ∧
      ter (run c.transfer s.balances i) = 0 := by
  constructor
  · intro h
    unfold automatic at h
    split at h
    · contradiction
    rename_i v ok
    split at h
    · contradiction
    rename_i j hit
    have changed := (BridgeAuto.accepted ok).2.2.2.1
    rw [finish_eq (ordinary hit).1 (ordinary hit).2.1 changed] at h
    split at h
    · rename_i paid
      cases Option.some.inj h
      exact ⟨v,BridgeAuto.authorize_iff.mp ok,hit,paid⟩
    split at h <;> contradiction
  rintro ⟨v,auth,hit,paid⟩
  have ok := BridgeAuto.authorize_iff.mpr auth
  have changed := (BridgeAuto.accepted ok).2.2.2.1
  simp [automatic,ok,hit,finish_eq (ordinary hit).1 (ordinary hit).2.1 changed,paid,consume]

theorem auto_retained (ok : BridgeAuto.authorize c s.ids a p = .ok v) :
    automatic c s a p = retain s a.id v ↔
    BridgeAuto.attempt c a v = none ∨
    ∃ j, BridgeAuto.attempt c a v = some j ∧
      let code := ter (run c.transfer s.balances j)
      code ≠ 0 ∧ code ≠ 144 ∧ code ≠ -195 := by
  cases hit : BridgeAuto.attempt c a v with
  | none => simp [automatic,ok,hit]
  | some j =>
    have changed := (BridgeAuto.accepted ok).2.2.2.1
    simp [automatic,ok,hit,finish_eq (ordinary hit).1 (ordinary hit).2.1 changed]
    split
    · rename_i good; simp [good,consume,retain]
    split
    · rename_i bad; rcases bad with bad|bad <;> simp [bad,reject,retain]
    simp_all

end XRPL.BridgePost
