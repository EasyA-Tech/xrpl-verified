import EscrowTrace

/-! Native branch of transferHelper. The map is the sandbox at the call
    boundary. A missing destination may be created at the ledger sequence. -/
namespace XRPL.BridgeTransfer

structure Account where
  balance : Int
  sequence : Nat := 0
  owners : Nat := 0
  tag : Bool := false
  restricted : Bool := false
  deriving DecidableEq

abbrev Accounts := Nat → Option Account

structure Env where
  base : Int
  height : Nat
  reserve : Nat → Account → Int
  preauth : Nat → Nat → Bool

structure Submit where
  account : Nat
  before : Int
  after : Int

structure Request where
  src : Nat
  dst : Nat
  amount : Int
  tag : Bool := false
  owner : Option Nat := none
  create : Bool := false
  bypass : Bool := false
  submit : Option Submit := none

structure Outcome where
  code : Int
  accounts : Accounts

def drops (s : Accounts) (a : Nat) := ((s a).map Account.balance).getD 0
def total (s : Accounts) (xs : List Nat) := (xs.map (drops s)).sum

def put (s : Accounts) (a : Nat) (x : Account) : Accounts :=
  fun j => if j = a then some x else s j

def available (r : Request) (x : Account) : Int :=
  match r.submit with
  | some i => if i.account = r.src ∧ i.after = x.balance then i.before else x.balance
  | none => x.balance

def destination (e : Env) (s : Accounts) (r : Request) : Int :=
  match s r.dst with
  | some y =>
    if y.tag && !r.tag then 143
    else if !(r.owner == some r.dst && r.bypass) && y.restricted &&
         !e.preauth r.dst r.src then 139
    else 0
  | none => if r.create then 0 else 124

def check (e : Env) (s : Accounts) (r : Request) : Int :=
  if r.dst = r.src then 0 else
  let code := destination e s r
  if code ≠ 0 then code else
  match s r.src with
  | none => 144
  | some x =>
    if available r x < r.amount + e.reserve r.src x then 104
    else if (s r.dst).isNone && decide (r.amount < e.base) then 125
    else 0

def newAccount (e : Env) : Account := {balance := 0,sequence := e.height}

def move (e : Env) (s : Accounts) (r : Request) (x : Account) : Accounts :=
  let y := (s r.dst).getD (newAccount e)
  put (put s r.src {x with balance := x.balance - r.amount}) r.dst
    {y with balance := y.balance + r.amount}

def transfer (e : Env) (s : Accounts) (r : Request) : Outcome :=
  let code := check e s r
  if code ≠ 0 ∨ r.dst = r.src then ⟨code,s⟩ else
  match s r.src with
  | none => ⟨144,s⟩
  | some x => ⟨0,move e s r x⟩

def lock (src door : Nat) (amount preFee postFee : Int) (create : Bool) : Request :=
  {src,dst := door,amount,create,submit := some ⟨src,preFee,postFee⟩}

def commit (e : Env) (s : Accounts) (src door : Nat) (amount preFee : Int)
    (create : Bool) : Outcome :=
  if (s src).isNone then ⟨144,s⟩ else
  transfer e s (lock src door amount preFee (drops s src) create)

def charge (s : Accounts) (src : Nat) (fee : Int) : Accounts :=
  match s src with
  | none => s
  | some x => put s src {x with balance := x.balance - fee}

variable {e : Env} {s : Accounts} {r : Request} {a d : Nat} {x y : Account}
  {xs : List Nat} {amount preFee : Int} {create : Bool}

theorem same (s : Accounts) (a : Nat) (x : Account) : put s a x a = some x :=
  if_pos rfl

theorem other (s : Accounts) (x : Account) (ne : d ≠ a) : put s a x d = s d :=
  if_neg ne

theorem self (e : Env) (s : Accounts) (eq : r.dst = r.src) : transfer e s r = ⟨0,s⟩ := by
  simp [transfer,check,eq]

theorem missing (ne : r.dst ≠ r.src) (hit : s r.src = none) (e : Env) :
    check e s r ≠ 0 := by
  rw [check,if_neg ne]
  dsimp only
  split
  · assumption
  rw [hit]
  exact (by decide : (144 : Int) ≠ 0)

theorem code (e : Env) (s : Accounts) (r : Request) :
    (transfer e s r).code = check e s r := by
  rw [transfer]
  split
  · rfl
  rename_i h
  obtain ⟨ok,ne⟩ := not_or.mp h
  cases hit : s r.src with
  | none => exact False.elim (ok (missing ne hit e))
  | some x => exact (Classical.byContradiction ok).symm

theorem accepted (e : Env) (s : Accounts) (r : Request) :
    (transfer e s r).code = 0 ↔ r.dst = r.src ∨
      destination e s r = 0 ∧ ∃ x, s r.src = some x ∧
      r.amount + e.reserve r.src x ≤ available r x ∧
      (s r.dst = none → e.base ≤ r.amount) := by
  rw [code,check]
  by_cases sameID : r.dst = r.src
  · simp [sameID]
  by_cases allow : destination e s r = 0
  · cases hs : s r.src <;> cases hd : s r.dst <;>
      simp [sameID,allow,hs,hd] <;> split <;> simp_all <;> omega
  simp [sameID,allow]

theorem failure (bad : (transfer e s r).code ≠ 0) : (transfer e s r).accounts = s := by
  rw [code] at bad
  simp [transfer,bad]

theorem success (ok : (transfer e s r).code = 0) (ne : r.dst ≠ r.src) (hit : s r.src = some x) :
    (transfer e s r).accounts = move e s r x := by
  rw [code] at ok
  simp [transfer,ok,ne,hit]

theorem source (e : Env) (s : Accounts) (x : Account) (ne : r.dst ≠ r.src) :
    move e s r x r.src = some {x with balance := x.balance - r.amount} := by
  rw [move,other _ _ (Ne.symm ne),same]

theorem credit (e : Env) (s : Accounts) (r : Request) (x : Account) :
    drops (move e s r x) r.dst = drops s r.dst + r.amount := by
  unfold drops move
  cases s r.dst <;> simp [same,newAccount]

theorem fresh (ok : (transfer e s r).code = 0) (ne : r.dst ≠ r.src) (empty : s r.dst = none) :
    r.create = true ∧ e.base ≤ r.amount ∧
    (transfer e s r).accounts r.dst = some {balance := r.amount,sequence := e.height} := by
  obtain ⟨allow,x,hit,_,enough⟩ := ((accepted ..).mp ok).resolve_left ne
  simp [destination,empty] at allow
  rw [success ok ne hit]
  exact ⟨allow,enough empty,by simp [move,same,empty,newAccount]⟩

theorem frame (outside : a ≠ r.src) (away : a ≠ r.dst) (e : Env) (s : Accounts) :
    (transfer e s r).accounts a = s a := by
  by_cases ok : (transfer e s r).code = 0
  · rcases (accepted ..).mp ok with eq|⟨_,x,hit,_⟩
    · rw [self _ _ eq]
    by_cases sameID : r.dst = r.src
    · rw [self _ _ sameID]
    rw [success ok sameID hit,move,other _ _ away,other _ _ outside]
  rw [failure ok]

theorem change (e : Env) (s : Accounts) (r : Request) (j : Nat) :
    drops (transfer e s r).accounts j =
      drops s j + if (transfer e s r).code = 0 then
        (if j = r.dst then r.amount else 0) - (if j = r.src then r.amount else 0)
      else 0 := by
  by_cases ok : (transfer e s r).code = 0
  · rw [if_pos ok]
    by_cases ne : r.dst = r.src
    · rw [self _ _ ne]
      simp [ne]
    obtain ⟨_,x,hit,_⟩ := ((accepted ..).mp ok).resolve_left ne
    by_cases a : j = r.dst
    · rw [a,success ok ne hit,credit]
      simp [ne]
    by_cases b : j = r.src
    · rw [if_neg a,b,success ok ne hit,drops,source _ _ _ ne,drops,hit]
      simp [Int.sub_eq_add_neg]
    simp [drops,frame b a,a,b]
  rw [if_neg ok,failure ok,Int.add_zero]

theorem conserved (e : Env) (s : Accounts) (nd : xs.Nodup)
    (src : r.src ∈ xs) (dst : r.dst ∈ xs) :
    total (transfer e s r).accounts xs = total s xs := by
  by_cases ok : (transfer e s r).code = 0
  · by_cases ne : r.dst = r.src
    · rw [self _ _ ne]
    obtain ⟨_,x,hit,_⟩ := ((accepted ..).mp ok).resolve_left ne
    let u := put s r.src {x with balance := x.balance - r.amount}
    have debit : total u xs = total s xs + (-r.amount) :=
      EscrowTrace.sum_edit _ _ r.src _ (by simp [u,drops,same,hit,Int.sub_eq_add_neg])
        (by intro j nj; simp [u,drops,other _ _ nj]) xs nd src
    have paid : total (move e s r x) xs = total u xs + r.amount :=
      EscrowTrace.sum_edit _ _ r.dst _ (by rw [credit]; simp [u,drops,other _ _ ne])
        (by intro j nj; simp [move,u,drops,other _ _ nj]) xs nd dst
    rw [success ok ne hit,paid,debit]
    omega
  rw [failure ok]

theorem fee_total (fee : Int) (hit : s a = some x) (nd : xs.Nodup) (mem : a ∈ xs) :
    total (charge s a fee) xs + fee = total s xs := by
  have dec : total (charge s a fee) xs = total s xs + (-fee) :=
    EscrowTrace.sum_edit _ _ a _ (by simp [charge,hit,drops,same,Int.sub_eq_add_neg])
      (by intro j ne; simp [charge,hit,drops,other _ _ ne]) xs nd mem
  omega

theorem commit_eq (e : Env) (d : Nat) (amount preFee : Int) (create : Bool) (hit : s a = some x) :
    commit e s a d amount preFee create =
      transfer e s (lock a d amount preFee x.balance create) := by
  simp [commit,hit,drops]

theorem commit_iff (ne : d ≠ a) (hit : s a = some x) :
    (commit e s a d amount preFee create).code = 0 ↔
      destination e s (lock a d amount preFee x.balance create) = 0 ∧
      amount + e.reserve a x ≤ preFee ∧ (s d = none → e.base ≤ amount) := by
  rw [commit_eq _ _ _ _ _ hit,accepted]
  simp [lock,ne,hit,available]

theorem commit_conserved (e : Env) (s : Accounts) (amount preFee : Int) (create : Bool)
    (nd : xs.Nodup) (src : a ∈ xs) (dst : d ∈ xs) :
    total (commit e s a d amount preFee create).accounts xs = total s xs := by
  cases hit : s a with
  | none => simp [commit,hit]
  | some x =>
    rw [commit_eq _ _ _ _ _ hit]
    exact conserved e s nd src dst

theorem commit_post (ne : d ≠ a) (hit : s a = some x)
    (ok : (commit e s a d amount preFee create).code = 0) :
    let t := (commit e s a d amount preFee create).accounts
    t a = some {x with balance := x.balance - amount} ∧ drops t d = drops s d + amount := by
  rw [commit_eq _ _ _ _ _ hit] at ok ⊢
  rw [success ok ne hit]
  exact ⟨source _ _ _ (r := lock a d amount preFee x.balance create) ne,credit ..⟩

theorem commit_failure (bad : (commit e s a d amount preFee create).code ≠ 0) :
    (commit e s a d amount preFee create).accounts = s := by
  cases hit : s a with
  | none => simp [commit,hit]
  | some x =>
    rw [commit_eq _ _ _ _ _ hit] at bad ⊢
    exact failure bad

end XRPL.BridgeTransfer
