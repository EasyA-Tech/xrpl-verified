import BridgeSetup
import BridgeTransfer

/-! Ordinary XChainCommit with canonical native amount and a stable bridge
    snapshot. The balances at doApply have already been charged. -/
namespace XRPL.BridgeLock
open BridgeSetup (Spec Store Row side issue xrp read)
open BridgeTransfer (Account Accounts Env Outcome drops total charge)

structure Request where
  spec : Spec
  src : Nat
  amount : Int
  deriving DecidableEq, Repr

def spend (x : Request) := if 0 < x.amount then x.amount else 0

def flight (x : Request) : Int :=
  if x.amount ≤ 0 ∨ x.amount > 10^17 then -298
  else if !xrp x.spec.lockIssue && !xrp x.spec.issueIssue then -294
  else 0

def claim (x : Request) (row : Option Row) : Int :=
  match row with
  | none => 140
  | some r =>
    if r.account = x.src then 184
    else match side x.spec r.account with
    | none => 144
    | some locking => if !xrp (issue x.spec locking) then 170 else 0

def apply (e : Env) (s : Accounts) (before : Int) (x : Request) (r : Row) : Outcome :=
  BridgeTransfer.commit e s x.src r.account x.amount before false

def run (e : Env) (s : Accounts) (before : Int) (store : Store) (x : Request) : Outcome :=
  let row := read store x.spec
  if flight x ≠ 0 then ⟨flight x,s⟩
  else if claim x row ≠ 0 then ⟨claim x row,s⟩
  else match row with
  | none => ⟨144,s⟩
  | some r => apply e s before x r

def Ready (x : Request) (r : Row) :=
  0 < x.amount ∧ x.amount ≤ 10^17 ∧ r.account ≠ x.src ∧
  ∃ l, side x.spec r.account = some l ∧ (issue x.spec l).currency = 0

def Permitted (e : Env) (src dst : Nat) (recipient : Account) : Prop :=
  recipient.tag = false ∧ (recipient.restricted = false ∨ e.preauth dst src = true)

def Admitted (e : Env) (s : Accounts) (before : Int) (store : Store) (x : Request) :=
  ∃ r a b, read store x.spec = some r ∧ Ready x r ∧ s x.src = some a ∧
    s r.account = some b ∧ Permitted e x.src r.account b ∧
    x.amount + e.reserve x.src a ≤ before

variable {e : Env} {s : Accounts} {before : Int} {store : Store} {x : Request}
  {r : Row} {a b : Account} {ks : List Nat}

theorem gate (rules : Activation.Rules) :
    Activation.typeGate rules 42 =
      some (Activation.enabled rules AmendmentTable.featureXChainBridge.id) := by
  rw [Activation.typeGate,show Activation.gate 42 =
    some AmendmentTable.featureXChainBridge.id by decide]
  rfl

theorem flight_iff : flight x = 0 ↔
    0 < x.amount ∧ x.amount ≤ 10^17 ∧
    (x.spec.lockIssue.currency = 0 ∨ x.spec.issueIssue.currency = 0) := by
  simp only [flight,BridgeSetup.test_zero (by decide : (-298 : Int) ≠ 0),
    BridgeSetup.test_zero (by decide : (-294 : Int) ≠ 0)]
  by_cases h : x.spec.lockIssue.currency = 0 <;> simp [xrp,and_assoc,h]

theorem claim_iff : claim x (some r) = 0 ↔
    r.account ≠ x.src ∧ ∃ l, side x.spec r.account = some l ∧ (issue x.spec l).currency = 0 := by
  cases h : side x.spec r.account <;> simp [claim,h,xrp,
    BridgeSetup.test_zero (by decide : (184 : Int) ≠ 0)]

theorem gates_iff : flight x = 0 ∧ claim x (some r) = 0 ↔ Ready x r := by
  rw [flight_iff,claim_iff]
  constructor
  · rintro ⟨⟨lo,hi,_⟩,proof⟩
    exact ⟨lo,hi,proof⟩
  rintro ⟨lo,hi,ne,l,p,cur⟩
  refine ⟨⟨lo,hi,?_⟩,ne,l,p,cur⟩
  cases l
  · exact .inr cur
  exact .inl cur

theorem door (e : Env) (s : Accounts) (before : Int) (x : Request) (r : Row) (a : Account) :
    BridgeTransfer.destination e s
      (BridgeTransfer.lock x.src r.account x.amount before a.balance false) = 0 ↔
    ∃ b, s r.account = some b ∧ Permitted e x.src r.account b := by
  cases hd : s r.account with
  | none => simp [BridgeTransfer.destination,BridgeTransfer.lock,hd]
  | some y =>
    cases tag : y.tag <;> cases dep : y.restricted <;>
      cases granted : e.preauth r.account x.src <;>
      simp [BridgeTransfer.destination,BridgeTransfer.lock,hd,Permitted,tag,dep,granted]

theorem apply_iff (ne : r.account ≠ x.src) : (apply e s before x r).code = 0 ↔
    ∃ a b, s x.src = some a ∧ s r.account = some b ∧ Permitted e x.src r.account b ∧
      x.amount + e.reserve x.src a ≤ before := by
  cases hit : s x.src with
  | none => simp [apply,BridgeTransfer.commit,hit]
  | some a =>
    rw [apply,BridgeTransfer.commit_iff ne hit,door]
    constructor
    · rintro ⟨⟨b,found,allowed⟩,amt,_⟩
      exact ⟨a,b,rfl,found,allowed,amt⟩
    rintro ⟨y,b,eq,found,allowed,amt⟩
    cases Option.some.inj eq
    exact ⟨⟨_,found,allowed⟩,amt,by simp [found]⟩

theorem run_eq (found : read store x.spec = some r) (ready : Ready x r) :
    run e s before store x = apply e s before x r := by
  obtain ⟨one,two⟩ := gates_iff.mpr ready
  simp [run,found,one,two]

theorem run_iff : (run e s before store x).code = 0 ↔ Admitted e s before store x := by
  constructor
  · intro h
    have one : flight x = 0 := by
      by_cases yes : flight x = 0
      · exact yes
      simp [run,yes] at h
    cases found : read store x.spec with
    | none => simp [run,found,one,claim] at h
    | some r =>
      by_cases two : claim x (some r) = 0
      · have ready := gates_iff.mp ⟨one,two⟩
        rw [run_eq found ready] at h
        obtain ⟨a,b,ha,hb,auth,enough⟩ := (apply_iff ready.2.2.1).mp h
        exact ⟨r,a,b,found,ready,ha,hb,auth,enough⟩
      simp [run,found,one,two] at h
  rintro ⟨r,a,b,found,ready,ha,hb,auth,enough⟩
  rw [run_eq found ready]
  exact (apply_iff ready.2.2.1).mpr ⟨a,b,ha,hb,auth,enough⟩

theorem rejected (bad : (run e s before store x).code ≠ 0) :
    (run e s before store x).accounts = s := by
  unfold run at *
  dsimp only at *
  split <;> rename_i one
  · rfl
  split <;> rename_i two
  · rfl
  split
  · rfl
  rename_i row h
  rw [if_neg one,if_neg two,h] at bad
  exact BridgeTransfer.commit_failure bad

theorem effect (ok : (run e s before store x).code = 0) :
    let t := (run e s before store x).accounts
    ∃ r a b, read store x.spec = some r ∧ r.spec = x.spec ∧ Ready x r ∧
      s x.src = some a ∧ s r.account = some b ∧
      t x.src = some {a with balance := a.balance - spend x} ∧
      t r.account = some {b with balance := b.balance + spend x} ∧
      ∀ k, k ≠ x.src → k ≠ r.account → t k = s k := by
  obtain ⟨r,a,b,found,ready,ha,hb,_,_⟩ := run_iff.mp ok
  have ne := ready.2.2.1
  refine ⟨r,a,b,found,(BridgeSetup.read_iff.mp found).1,ready,ha,hb,?_⟩
  rw [run_eq found ready,apply,BridgeTransfer.commit_eq _ _ _ _ _ ha] at ok ⊢
  have paid := BridgeTransfer.success ok ne ha
  rw [spend,if_pos ready.1]
  refine ⟨?_,?_,fun k hs hd => BridgeTransfer.frame hs hd e s⟩
  · rw [paid]
    exact BridgeTransfer.source e s a (r := BridgeTransfer.lock x.src r.account x.amount
      before a.balance false) ne
  rw [paid]
  simp [BridgeTransfer.move,BridgeTransfer.lock,BridgeTransfer.same,hb]

def Covers (ks : List Nat) (store : Store) (x : Request) :=
  x.src ∈ ks ∧ ∀ r, read store x.spec = some r → r.account ∈ ks

theorem conserved (e : Env) (s : Accounts) (before : Int) (nd : ks.Nodup)
    (cover : Covers ks store x) :
    total (run e s before store x).accounts ks = total s ks := by
  by_cases ok : (run e s before store x).code = 0
  · obtain ⟨r,_,_,found,ready,_⟩ := run_iff.mp ok
    rw [run_eq found ready]
    exact BridgeTransfer.commit_conserved _ _ _ _ _ nd cover.1 (cover.2 _ found)
  rw [rejected ok]

def charged (e : Env) (s : Accounts) (fee : Int) (store : Store) (x : Request) :=
  run e (charge s x.src fee) (drops s x.src) store x

theorem charged_total (e : Env) (fee : Int) (hit : s x.src = some a)
    (nd : ks.Nodup) (cover : Covers ks store x) :
    total (charged e s fee store x).accounts ks + fee = total s ks := by
  rw [charged,conserved _ _ _ nd cover]
  exact BridgeTransfer.fee_total fee hit nd cover.1

theorem reserve {fee : Int} (hit : s x.src = some a)
    (ok : (charged e s fee store x).code = 0) :
    let pre := a.balance
    let post := {a with balance := pre - fee}
    x.amount + e.reserve x.src post ≤ pre ∧
      (charged e s fee store x).accounts x.src =
        some {a with balance := pre - fee - x.amount} := by
  obtain ⟨r,b,_,found,ready,hb,_,_,enough⟩ := run_iff.mp ok
  have row : b = {a with balance := a.balance - fee} := by
    simpa [charge,hit,BridgeTransfer.same,eq_comm] using hb
  subst b
  refine ⟨by simpa [drops,hit] using enough,?_⟩
  unfold charged at ok ⊢
  rw [run_eq found ready] at ok ⊢
  exact (BridgeTransfer.commit_post ready.2.2.1 hb ok).1
end XRPL.BridgeLock
