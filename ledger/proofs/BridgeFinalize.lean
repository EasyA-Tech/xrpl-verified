import BridgeReward

/-! Native claim finalization. The helper mutates an outer sandbox.
    Its callers decide separately whether that sandbox reaches the ledger. -/
namespace XRPL.BridgeFinalize
open BridgeTransfer

structure Input where
  door : Nat
  dst : Nat
  owner : Nat
  amount : Int
  pool : Int
  rewards : List Nat
  share : Int
  tag : Bool := false
  keep : Bool := true
  bypass : Bool := false
  claimPresent : Bool := true
  dirOK : Bool := true

structure Result where
  main : Int
  reward : Option Int
  removal : Option Int
  removed : Bool
  accounts : Accounts
  events : List BridgeReward.Event
  applied : Bool

def tef (c : Int) := decide (-199 ≤ c ∧ c < -99)
def severe (c : Int) := tef c || c == 144

def ter (r : Result) : Int :=
  let a := r.main
  let b := r.reward.getD 0
  let d := r.removal.getD 0
  if severe a then a else if severe b then b else if severe d then d
  else if a ≠ 0 then a else if b ≠ 0 then b else d

def creation (r : Result) : Int :=
  let c := ter r
  if severe c || c == 104 then c else 0

def auto (r : Result) (changed : Bool) : Int :=
  let c := ter r
  if !changed || c == 144 || c == -195 then c else 0

def mainRequest (i : Input) : Request :=
  {src := i.door,dst := i.dst,amount := i.amount,owner := some i.owner,
    create := true,tag := i.tag,bypass := i.bypass}

def unlink (s : Accounts) (a : Nat) : Accounts :=
  fun j => if j = a then (s j).map (fun x => {x with owners := x.owners - 1}) else s j

def complete (i : Input) (a : Int) (b : BridgeReward.Result) (state : Accounts)
    (applied : Bool) : Result :=
  if i.claimPresent then
    if i.dirOK then ⟨a,some b.code,none,true,unlink state i.owner,b.events,applied⟩
    else ⟨a,some b.code,some (-195),false,state,b.events,applied⟩
  else ⟨a,some b.code,none,false,state,b.events,applied⟩

def afterReward (s : Accounts) (i : Input) (a : Int) (b : BridgeReward.Result) : Result :=
  if b.code ≠ 0 ∧ (i.keep = true ∨ b.code = 144) then
    ⟨a,some b.code,none,false,s,b.events,false⟩
  else if a ≠ 0 ∨ b.code = 0 then complete i a b b.accounts true
  else complete i a b s false

def rewards (e : Env) (i : Input) (m : Outcome) :=
  BridgeReward.pay e m.accounts i.owner i.pool i.share i.rewards

def finish (e : Env) (s : Accounts) (i : Input) (m : Outcome) : Result :=
  if m.code ≠ 0 ∧ i.keep = true then ⟨m.code,none,none,false,s,[],false⟩
  else afterReward s i m.code (rewards e i m)

def run (e : Env) (s : Accounts) (i : Input) : Result :=
  finish e s i (transfer e s (mainRequest i))

def publish (s : Accounts) (r : Result) (code : Int) : Accounts :=
  if code = 0 then r.accounts else s

variable {e : Env} {s : Accounts} {i : Input} {r : Result} {a : Int} {b : BridgeReward.Result}
  {m : Outcome} {xs : List Nat}

theorem severe_iff (a : Int) :
    severe a = true ↔ a = 144 ∨ (-199 ≤ a ∧ a < -99) := by
  simp [severe,tef,or_comm]

theorem serious (h : severe a = true) : a ≠ 0 := by
  rw [severe_iff] at h
  omega

theorem ter_iff (r : Result) :
    ter r = 0 ↔ r.main = 0 ∧ r.reward.getD 0 = 0 ∧ r.removal.getD 0 = 0 := by
  unfold ter
  dsimp only
  split
  · rename_i h; simp [serious h]
  split
  · rename_i h; simp [serious h]
  split
  · rename_i h; simp [serious h]
  split <;> simp_all <;> split <;> simp_all

theorem creation_iff (r : Result) :
    creation r = 0 ↔ ter r ≠ 144 ∧ ter r ≠ 104 ∧ ¬ (-199 ≤ ter r ∧ ter r < -99) := by
  simp only [creation,Bool.or_eq_true,severe_iff,beq_iff_eq]
  split <;> omega

theorem auto_iff (r : Result) (changed : Bool) :
    auto r changed = 0 ↔ ter r = 0 ∨ (changed = true ∧ ter r ≠ 144 ∧ ter r ≠ -195) := by
  cases changed <;> simp [auto] <;> omega

theorem complete_removed (i : Input) (a : Int) (b : BridgeReward.Result)
    (s : Accounts) (flag : Bool) :
    (complete i a b s flag).removed = true ↔ i.claimPresent = true ∧ i.dirOK = true := by
  cases p : i.claimPresent <;> cases q : i.dirOK <;> simp [complete,p,q]

theorem removed_iff (e : Env) (s : Accounts) (i : Input) :
    let m := transfer e s (mainRequest i)
    let b := rewards e i m
    (run e s i).removed = true ↔
      (m.code = 0 ∨ i.keep = false) ∧
      (b.code = 0 ∨ (i.keep = false ∧ b.code ≠ 144)) ∧
      i.claimPresent = true ∧ i.dirOK = true := by
  simp only [run,finish]
  split
  · rename_i h
    simp [h.1,h.2]
  rename_i nonfatal
  rw [afterReward]
  split
  · rename_i h
    rcases h with ⟨bad,keep|internal⟩
    · simp [bad,keep]
    simp [internal]
  rename_i ok
  split <;> rw [complete_removed] <;> cases h : i.keep <;> simp_all <;> omega

theorem creation_removed (e : Env) (s : Accounts) (keep : i.keep = false) :
    (run e s i).removed = true ↔
      (rewards e i (transfer e s (mainRequest i))).code ≠ 144 ∧
      i.claimPresent = true ∧ i.dirOK = true := by
  have reduce (a : Int) : (a = 0 ∨ a ≠ 144) ↔ a ≠ 144 := by omega
  simp [removed_iff,keep,reduce]

theorem complete_success (i : Input) (a : Int) (b : BridgeReward.Result)
    (s : Accounts) (flag : Bool) :
    ter (complete i a b s flag) = 0 ↔
      a = 0 ∧ b.code = 0 ∧ (i.claimPresent = true → i.dirOK = true) := by
  rw [ter_iff]
  cases p : i.claimPresent <;> cases q : i.dirOK <;> simp [complete,p,q]

theorem success_iff (e : Env) (s : Accounts) (i : Input) :
    let m := transfer e s (mainRequest i)
    ter (run e s i) = 0 ↔ m.code = 0 ∧ (rewards e i m).code = 0 ∧
      (i.claimPresent = true → i.dirOK = true) := by
  simp only [run,finish]
  split
  · rename_i h; simp [ter_iff,h.1]
  unfold afterReward
  split
  · rename_i h; simp [ter_iff,h.1]
  split <;> exact complete_success ..

theorem complete_balance (i : Input) (a : Int) (b : BridgeReward.Result)
    (s : Accounts) (flag : Bool) :
    drops (complete i a b s flag).accounts = drops s := by
  funext k
  simp only [complete]
  split
  · split
    · by_cases same : k = i.owner
      · cases h : s k <;> simp [drops,unlink,same,h] <;> cases s i.owner <;> rfl
      simp [drops,unlink,same]
    rfl
  rfl

theorem applied (e : Env) (s : Accounts) (i : Input) :
    let m := transfer e s (mainRequest i)
    let b := rewards e i m
    (run e s i).applied = true ↔ b.code = 0 ∧ (m.code = 0 ∨ i.keep = false) ∨
        (b.code ≠ 144 ∧ i.keep = false ∧ m.code ≠ 0) := by
  simp only [run,finish,afterReward]
  split
  · rename_i h; simp [h.1,h.2]
  split
  · rename_i h; rcases h with ⟨bad,keep|internal⟩
    · simp [bad,keep]
    simp [internal]
  have keepFlag (a : Int) (b : BridgeReward.Result) (s : Accounts) (flag : Bool) :
      (complete i a b s flag).applied = flag := by
    unfold complete
    split <;> first | rfl | split <;> rfl
  split <;> rw [keepFlag] <;> cases q : i.keep <;> simp_all <;> omega

theorem publication (e : Env) (s : Accounts) (i : Input) :
    let m := transfer e s (mainRequest i)
    let b := rewards e i m
    let r := run e s i
    drops r.accounts = if r.applied then drops b.accounts else drops s := by
  have eq (a : Int) (b : BridgeReward.Result) (s : Accounts) (flag : Bool) :
      (complete i a b s flag).applied = flag := by
    unfold complete
    split <;> first | rfl | split <;> rfl
  simp only [run,finish,afterReward]
  split
  · rfl
  split
  · rfl
  split <;> rw [complete_balance,eq] <;> rfl

theorem kept_failure (keep : i.keep = true) (failed : ter (run e s i) ≠ 0) :
    publish s (run e s i) (ter (run e s i)) = s ∧
    (run e s i).removed = false := by
  refine ⟨if_neg failed,?_⟩
  rw [Bool.eq_false_iff]
  intro removed
  have h := (removed_iff e s i).mp removed
  simp [keep] at h
  exact failed ((success_iff ..).mpr ⟨h.1,h.2.1,fun _ => h.2.2.2⟩)

theorem success (ok : ter (run e s i) = 0) :
    let m := transfer e s (mainRequest i)
    let b := rewards e i m
    let r := run e s i
    r.applied = true ∧ r.removed = i.claimPresent ∧ r.events = b.events ∧
      r.accounts = if i.claimPresent then unlink b.accounts i.owner else b.accounts := by
  obtain ⟨main,reward,dir⟩ := (success_iff ..).mp ok
  cases p : i.claimPresent
  · simp [run,finish,afterReward,main,reward,complete,p]
  simp [run,finish,afterReward,main,reward,complete,p,dir p]

theorem kept_unfunded (e : Env) (s : Accounts) (i : Input)
    (keep : i.keep = true)
    (main : (transfer e s (mainRequest i)).code = 0)
    (short : (rewards e i (transfer e s (mainRequest i))).code = 104) :
    ter (run e s i) = 104 ∧ (run e s i).accounts = s ∧ (run e s i).removed = false ∧
      (run e s i).applied = false := by
  simp [run,finish,main,afterReward,short,keep,ter,severe,tef]

theorem creation_partial (e : Env) (s : Accounts) (i : Input)
    (remove : i.keep = false)
    (main : (transfer e s (mainRequest i)).code ≠ 0)
    (short : (rewards e i (transfer e s (mainRequest i))).code = 104) :
    (run e s i).applied = true ∧
    drops (run e s i).accounts =
      drops (rewards e i (transfer e s (mainRequest i))).accounts := by
  have yes := (applied e s i).mpr (.inr ⟨by omega,remove,main⟩)
  exact ⟨yes,by rw [publication,if_pos yes]⟩

theorem creation_rollback (e : Env) (s : Accounts) (i : Input)
    (remove : i.keep = false)
    (main : (transfer e s (mainRequest i)).code = 0)
    (short : (rewards e i (transfer e s (mainRequest i))).code = 104) :
    (run e s i).applied = false ∧ drops (run e s i).accounts = drops s := by
  have no : (run e s i).applied = false := by simp [applied,remove,main,short,Bool.eq_false_iff]
  exact ⟨no,by rw [publication,if_neg (by simp [no])]⟩

def Covers (xs : List Nat) (i : Input) :=
  i.door ∈ xs ∧ i.dst ∈ xs ∧ i.owner ∈ xs ∧ ∀ a ∈ i.rewards, a ∈ xs

theorem funds (e : Env) (s : Accounts) (nd : xs.Nodup) (cover : Covers xs i) :
    total (run e s i).accounts xs = total s xs := by
  have main := BridgeTransfer.conserved (r := mainRequest i) e s nd cover.1 cover.2.1
  have paid := BridgeReward.conserved e (transfer e s (mainRequest i)).accounts
    i.pool i.share nd cover.2.2.1 cover.2.2.2
  unfold total
  rw [publication]
  split
  · exact paid.trans main
  rfl

theorem conserved (e : Env) (s : Accounts) (nd : xs.Nodup) (cover : Covers xs i) (code : Int) :
    total (publish s (run e s i) code) xs = total s xs := by
  unfold publish
  split
  · exact funds e s nd cover
  rfl

theorem settled (ok : ter (run e s i) = 0) (k : Nat) :
    drops (run e s i).accounts k =
      drops s k + ((if k = i.dst then i.amount else 0) - (if k = i.door then i.amount else 0))
        + BridgeReward.net i.owner i.share k (run e s i).events := by
  obtain ⟨yes,_,events,_⟩ := success ok
  have sent := (success_iff ..).mp ok
  rw [publication,if_pos yes,events,rewards,BridgeReward.amount,change,if_pos sent.1]
  rfl

theorem bounded (ok : ter (run e s i) = 0) (lo : 0 ≤ i.pool) :
    BridgeReward.distributed i.share (run e s i).events ≤ i.pool := by
  rw [(success ok).2.2.1]
  exact BridgeReward.within ((success_iff ..).mp ok).2.1 lo

theorem internal (e : Env) (s : Accounts) (i : Input)
    (started : (transfer e s (mainRequest i)).code = 0 ∨ i.keep = false)
    (fault : (rewards e i (transfer e s (mainRequest i))).code = 144) :
    (run e s i).accounts = s ∧ (run e s i).removed = false ∧ (run e s i).applied = false := by
  have yes : ¬ ((transfer e s (mainRequest i)).code ≠ 0 ∧ i.keep = true) := by
    rintro ⟨no,keep⟩
    exact no (started.resolve_right (by simp [keep]))
  simp [run,finish,yes,afterReward,fault]

end XRPL.BridgeFinalize
