import BridgeSetup
import BridgeTransfer

/-! XChainAccountCreateCommit, called XChainCreateAccountCommit in the
    transactor. Native bridge settings and one stable bridge snapshot. -/
namespace XRPL.BridgeCommit
open BridgeSetup
open BridgeTransfer (Env Accounts Account drops total)

structure Request where
  spec : Spec
  src : Nat
  dst : Nat
  amount : Amount
  reward : Amount
  deriving DecidableEq, Repr

def flight (x : Request) : Int :=
  if x.amount.value ≤ 0 || !x.amount.native then -298
  else if x.reward.value < 0 || !x.reward.native then -298
  else 0

def claim (x : Request) (r : Row) : Int :=
  if x.reward.value ≠ r.reward then 177
  else match r.minimum with
  | none => 186
  | some limit =>
    if x.amount.value < limit then 180
    else if r.account = x.src then 184
    else match side x.spec r.account with
    | none => 144
    | some lock =>
      if !xrp (issue x.spec lock) then 170
      else if !xrp (issue x.spec (!lock)) then 175
      else 0

def next (r : Row) : Row := {r with createCount := (r.createCount + 1) % 2^64}
def debit (x : Request) := x.amount.value + x.reward.value

def pay (e : Env) (s : Accounts) (before : Int) (x : Request) (r : Row) :=
  BridgeTransfer.commit e s x.src r.account (debit x) before true

def apply (e : Env) (s : Accounts) (before : Int) (x : Request) (r : Row) :
    Except Int (Row × Accounts) :=
  let out := pay e s before x r
  if out.code ≠ 0 then .error out.code else .ok (next r,out.accounts)

def commit (e : Env) (s : Accounts) (before : Int) (store : Store) (x : Request) :
    Except Int (Row × Accounts) :=
  if flight x ≠ 0 then .error (flight x)
  else match read store x.spec with
  | none => .error 140
  | some r =>
    if claim x r ≠ 0 then .error (claim x r)
    else apply e s before x r

def Ready (x : Request) (r : Row) :=
  x.amount.native = true ∧ 0 < x.amount.value ∧
  x.reward.native = true ∧ 0 ≤ x.reward.value ∧ x.reward.value = r.reward ∧
  (∃ limit, r.minimum = some limit ∧ limit ≤ x.amount.value) ∧ r.account ≠ x.src ∧
  (r.account = x.spec.locking ∨ r.account = x.spec.issuing) ∧
  x.spec.lockIssue.currency = 0 ∧ x.spec.issueIssue.currency = 0

variable {e : Env} {s u : Accounts} {before : Int} {store : Store} {x : Request}
  {r v : Row} {a : Account} {ks : List Nat} {root : Nat}

theorem flight_iff : flight x = 0 ↔ x.amount.native = true ∧ 0 < x.amount.value ∧
    x.reward.native = true ∧ 0 ≤ x.reward.value := by
  simp only [flight,test_zero (by decide : (-298 : Int) ≠ 0)]
  simp [and_comm,and_assoc,and_left_comm]

theorem gates_iff : flight x = 0 ∧ claim x r = 0 ↔ Ready x r := by
  rw [flight_iff]
  cases min : r.minimum <;> simp only [claim,min,Ready,
    test_zero (by decide : (177 : Int) ≠ 0),test_zero (by decide : (180 : Int) ≠ 0),
    test_zero (by decide : (184 : Int) ≠ 0),test_zero (by decide : (170 : Int) ≠ 0),
    test_zero (by decide : (175 : Int) ≠ 0)]
  · simp
  by_cases l : r.account = x.spec.locking
  · by_cases lx : x.spec.lockIssue.currency = 0 <;> by_cases ix : x.spec.issueIssue.currency = 0 <;>
      simp [side,l,xrp,issue,and_assoc,lx,ix]
  by_cases i : r.account = x.spec.issuing
  · have sep : x.spec.issuing ≠ x.spec.locking := by rw [← i]; exact l
    by_cases lx : x.spec.lockIssue.currency = 0 <;> by_cases ix : x.spec.issueIssue.currency = 0 <;>
      simp [side,sep,i,xrp,issue,and_assoc,lx,ix]
  simp [side,l,i]

theorem commit_iff : commit e s before store x = .ok (v,u) ↔
    ∃ r, read store x.spec = some r ∧ Ready x r ∧ (pay e s before x r).code = 0 ∧
      v = next r ∧ u = (pay e s before x r).accounts := by
  unfold commit
  cases found : read store x.spec with
  | none => simp [check_ok]
  | some row =>
    simp only [apply,check_ok]
    simp [← gates_iff,and_assoc]
    intros
    exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem paid (found : read store x.spec = some r)
    (ok : commit e s before store x = .ok (v,u)) :
    Ready x r ∧ (pay e s before x r).code = 0 ∧ v = next r ∧ u = (pay e s before x r).accounts := by
  obtain ⟨_,read,all⟩ := commit_iff.mp ok
  cases Option.some.inj (found.symm.trans read)
  exact all

theorem accepted (found : read store x.spec = some r) (hit : s x.src = some a) :
    (∃ v u, commit e s before store x = .ok (v,u)) ↔ Ready x r ∧
      BridgeTransfer.destination e s (BridgeTransfer.lock x.src r.account (debit x)
        before a.balance true) = 0 ∧
      debit x + e.reserve x.src a ≤ before ∧ (s r.account = none → e.base ≤ debit x) := by
  constructor
  · rintro ⟨_,_,ok⟩
    obtain ⟨ready,code,_⟩ := paid found ok
    exact ⟨ready,(BridgeTransfer.commit_iff ready.2.2.2.2.2.2.1 hit).mp code⟩
  rintro ⟨ready,rest⟩
  exact ⟨_,_,commit_iff.mpr ⟨r,found,ready,
    (BridgeTransfer.commit_iff ready.2.2.2.2.2.2.1 hit).mpr rest,rfl,rfl⟩⟩

theorem effect (found : read store x.spec = some r) (hit : s x.src = some a)
    (ok : commit e s before store x = .ok (v,u)) :
    v = next r ∧ u x.src = some {a with balance := a.balance - debit x} ∧
      drops u r.account = drops s r.account + debit x ∧ 0 < debit x := by
  obtain ⟨ready,code,nextRow,rfl⟩ := paid found ok
  have post := BridgeTransfer.commit_post ready.2.2.2.2.2.2.1 hit code
  have pos := ready.2.1
  have nonneg := ready.2.2.2.1
  exact ⟨nextRow,post.1,post.2,by unfold debit; omega⟩

theorem conserved (found : read store x.spec = some r)
    (ok : commit e s before store x = .ok (v,u)) (nd : ks.Nodup)
    (src : x.src ∈ ks) (dst : r.account ∈ ks) :
    total u ks = total s ks := by
  obtain ⟨_,_,_,rfl⟩ := paid found ok
  exact BridgeTransfer.commit_conserved _ _ _ _ _ nd src dst

theorem preserved (old : Sound root r) : Sound root (next r) := by
  obtain ⟨g,h,i,j,k,l,m,_,q⟩ := old
  exact ⟨g,h,i,j,k,l,m,Nat.mod_lt _ (by decide),q⟩

theorem overflow (bound : r.createCount < 2^64) :
    (next r).createCount = 0 ↔ r.createCount = 2^64-1 := by
  simp only [next]
  omega

theorem increment (room : r.createCount + 1 < 2^64) :
    (next r).createCount = r.createCount + 1 := Nat.mod_eq_of_lt room

theorem disabled (found : read store x.spec = some r) (flightOK : flight x = 0)
    (fee : x.reward.value = r.reward) (off : r.minimum = none) :
    commit e s before store x = .error 186 := by
  simp [commit,flightOK,found,claim,fee,off]

end XRPL.BridgeCommit
