import BridgeAllocate
import BridgeFinalize

/-! Manual redemption of an ordinary claim. The amount in this projection
    is native XRP. The bridge and claim are read at the same specification. -/
namespace XRPL.BridgeManual
open BridgeIDs (Claim State)
open BridgeSetup (Row Spec Store side issue read xrp)
open BridgeTransfer (Accounts)
open BridgeWitness (Env Quorum selected manual clean claim)

structure Context where
  bridge : Spec
  rows : Store
  signers : Nat → Except Int Env
  transfer : BridgeTransfer.Env
  divide : Int → Nat → Int
  remove : Nat → Nat → Nat → Bool

structure Request where
  id : Nat
  account : Nat
  destination : Nat
  amount : Int
  tag : Bool
  deriving DecidableEq, Repr

structure Ready where
  row : Claim
  door : Nat
  locking : Bool
  rewards : List Nat
  deriving DecidableEq, Repr

def flight (spec : Spec) (x : Request) : Int :=
  if x.amount ≤ 0 ∨ (xrp spec.lockIssue = false ∧ xrp spec.issueIssue = false)
  then -298 else 0

def localChecks (b : Spec) (lock : Bool) (x : Request) (s : State) : Except Int Claim :=
  if !xrp (issue b lock) then .error 170
  else if xrp b.lockIssue ≠ xrp b.issueIssue then .error 144
  else match s.slots x.id with
  | none => .error 171
  | some a => if a.owner ≠ x.account then .error 172 else .ok a

def authorize (c : Context) (s : State) (accounts : Accounts) (x : Request) :
    Except Int Ready :=
  if flight c.bridge x ≠ 0 then .error (flight c.bridge x) else
  match read c.rows c.bridge with
  | none => .error 140
  | some r =>
    if (accounts x.destination).isNone then .error 124 else
    match side c.bridge r.account with
    | none => .error 144
    | some lock => localChecks c.bridge lock x s >>= fun a =>
      if (accounts x.account).isNone then .error 144 else
      c.signers r.account >>= fun e =>
        match claim e a.votes x.amount (!lock) 0 with
        | none => .error 173
        | some rs => .ok ⟨a,r.account,!lock,rs⟩

def input (c : Context) (x : Request) (v : Ready) : BridgeFinalize.Input :=
  { door := v.door, dst := x.destination, owner := v.row.owner, amount := x.amount,
    pool := v.row.reward, rewards := v.rewards, share := c.divide v.row.reward v.rewards.length,
    tag := x.tag, bypass := true, dirOK := c.remove v.row.owner v.row.page x.id }

variable {c : Context} {s : State} {accounts : Accounts} {x : Request}
  {b : Spec} {a : Claim} {lock : Bool} {v : Ready}

theorem flight_iff : flight b x = 0 ↔
    0 < x.amount ∧ (xrp b.lockIssue = true ∨ xrp b.issueIssue = true) := by
  cases hl : xrp b.lockIssue <;> cases hi : xrp b.issueIssue <;>
    simp [flight,hl,hi,Int.not_le]

theorem native_pair :
    xrp (issue b lock) = true ∧ xrp b.lockIssue = xrp b.issueIssue ↔
    xrp b.lockIssue = true ∧ xrp b.issueIssue = true := by
  cases lock <;> cases hl : xrp b.lockIssue <;> cases hi : xrp b.issueIssue <;>
    simp [issue,hl,hi]

theorem local_iff : localChecks b lock x s = .ok a ↔
    xrp b.lockIssue = true ∧ xrp b.issueIssue = true ∧ s.slots x.id = some a ∧
    a.owner = x.account := by
  rw [← and_assoc,← native_pair (lock := lock)]
  unfold localChecks
  split
  · rename_i h; simp at h; simp [h]
  rename_i h; simp at h
  split
  · rename_i bad; simp [bad]
  rename_i same
  cases hit : s.slots x.id with
  | none => simp
  | some row =>
    have eq := Decidable.of_not_not same
    by_cases own : row.owner = x.account
    · simp [own,eq,h]
      exact fun he => he ▸ own
    simp [own,eq,h]
    rintro rfl; exact own

def Allowed (c : Context) (s : State) (accounts : Accounts) (x : Request) (v : Ready) :=
  0 < x.amount ∧ xrp c.bridge.lockIssue = true ∧ xrp c.bridge.issueIssue = true ∧
  ∃ r lock e, read c.rows c.bridge = some r ∧ (accounts x.destination) ≠ none ∧
    side c.bridge r.account = some lock ∧ s.slots x.id = some v.row ∧
    v.row.owner = x.account ∧ (accounts x.account) ≠ none ∧
    c.signers r.account = .ok e ∧ v.door = r.account ∧ v.locking = !lock ∧
    Quorum e (selected false (manual x.amount (!lock) 0) (clean e v.row.votes)) v.rewards

theorem bind_ok {α β : Type} {m : Except Int α} {f : α → Except Int β} {b : β} :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m <;> simp [Bind.bind,Except.bind]

theorem allowed (h : authorize c s accounts x = .ok v) : Allowed c s accounts x v := by
  unfold authorize at h
  split at h
  · contradiction
  rename_i pass
  have pos := (flight_iff.mp (Decidable.of_not_not pass)).1
  split at h
  · contradiction
  rename_i r found
  split at h
  · contradiction
  rename_i dst
  split at h
  · contradiction
  rename_i lock direction
  obtain ⟨a,ok,h⟩ := bind_ok.mp h
  obtain ⟨l,i,seen,owner⟩ := local_iff.mp ok
  split at h
  · contradiction
  rename_i acc
  obtain ⟨e,auth,h⟩ := bind_ok.mp h
  split at h
  · contradiction
  rename_i rs paid
  cases h
  exact ⟨pos,l,i,r,lock,e,found,by simpa using dst,direction,seen,owner,
    by simpa using acc,auth,rfl,rfl,BridgeWitness.claim_iff.mp paid⟩

theorem authorize_iff : authorize c s accounts x = .ok v ↔ Allowed c s accounts x v := by
  refine ⟨allowed,?_⟩
  rintro ⟨pos,l,i,r,lock,e,found,dst,direction,seen,owner,acc,auth,door,sideEq,quorum⟩
  have pass := flight_iff.mpr ⟨pos,Or.inl l⟩
  have ok := (local_iff (b := c.bridge) (lock := lock) (s := s) (x := x)).mpr
    ⟨l,i,seen,owner⟩
  have paid := BridgeWitness.claim_iff.mpr quorum
  simp only [authorize,pass,ne_eq,not_true,if_false,found,Option.isNone_iff_eq_none,dst,direction]
  refine bind_ok.mpr ⟨_,ok,?_⟩
  simp only [Option.isNone_iff_eq_none,acc,if_false]
  refine bind_ok.mpr ⟨_,auth,?_⟩
  rw [paid]
  cases v
  simp_all only


theorem origin (ok : authorize c s accounts x = .ok v) :
    s.slots x.id = some v.row ∧ v.row.owner = x.account ∧
    v.door = BridgeSetup.door c.bridge (!v.locking) ∧ 0 < x.amount := by
  obtain ⟨pos,_,_,r,lock,_,_,_,direction,seen,owner,_,_,door,eq,_⟩ := allowed ok
  refine ⟨seen,owner,?_,pos⟩
  rw [door,eq,Bool.not_not,BridgeSetup.side_door direction]

theorem authorization (ok : authorize c s accounts x = .ok v) :
    ∃ e, c.signers v.door = .ok e ∧
      Quorum e (selected false (manual x.amount v.locking 0) (clean e v.row.votes)) v.rewards := by
  obtain ⟨_,_,_,_,_,e,_,_,_,_,_,_,auth,door,eq,q⟩ := allowed ok
  rw [door,eq]; exact ⟨e,auth,q⟩

end XRPL.BridgeManual
