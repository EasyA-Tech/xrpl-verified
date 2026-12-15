import Activation

/-! Decisions on decoded fields for XChainCreateBridge and XChainModifyBridge.
    A key is the pair of local door and currency before the namespace hash.
    Currency zero is XRP. The canonical root account is a parameter. -/
namespace XRPL.BridgeSetup

structure Issue where
  currency : Nat
  issuer : Nat
  deriving DecidableEq, Repr

structure Spec where
  locking : Nat
  issuing : Nat
  lockIssue : Issue
  issueIssue : Issue
  deriving DecidableEq, Repr

structure Row where
  spec : Spec
  account : Nat
  page : Nat
  reward : Int
  minimum : Option Int
  claim : Nat := 0
  createCount : Nat := 0
  claimCount : Nat := 0
  deriving DecidableEq, Repr

/-- Value is in drops for a native amount. Otherwise only its sign is used. -/
structure Amount where
  value : Int
  native : Bool := true
  deriving DecidableEq, Repr

abbrev Key := Nat × Nat
abbrev Store := Key → Option Row

def issue (b : Spec) (lock : Bool) := if lock then b.lockIssue else b.issueIssue
def door (b : Spec) (lock : Bool) := if lock then b.locking else b.issuing
def side (b : Spec) (a : Nat) : Option Bool :=
  if a = b.locking then some true else if a = b.issuing then some false else none
def other (b : Spec) (a : Nat) : Option Bool := (side b a).map Bool.not
def key (b : Spec) (lock : Bool) : Key := (door b lock, (issue b lock).currency)
def localKey (b : Spec) (a : Nat) : Key := key b (a == b.locking)

def write (s : Store) (k : Key) (r : Row) : Store := fun p => if p = k then some r else s p

def readAt (s : Store) (b : Spec) (lock : Bool) : Option Row :=
  (s (key b lock)).filter (fun r => decide (r.spec = b))

/-- Unlike modification, the shared readBridge helper checks the full spec. -/
def read (s : Store) (b : Spec) : Option Row := readAt s b true <|> readAt s b false

def isDoor (b : Spec) (a : Nat) := a == b.locking || a == b.issuing
def xrp (a : Issue) := a.currency == 0
def payOK (a : Amount) := a.native && decide (0 ≤ a.value)
def minOK (b : Spec) (a : Amount) :=
  (a.native && decide (0 < a.value)) && (xrp b.lockIssue && xrp b.issueIssue)
def proper (root : Nat) (b : Spec) :=
  b.issuing == (if xrp b.issueIssue then root else b.issueIssue.issuer) &&
    b.locking != b.lockIssue.issuer

structure Create where
  spec : Spec
  account : Nat
  reward : Amount
  minimum : Option Amount

structure Site where
  root : Nat
  clawback : Nat → Option Bool
  balance : Option Int
  reserve : Int
  accountFound : Bool
  ownerPage : Option Nat

def createFlight (root : Nat) (x : Create) : Int :=
  let b := x.spec
  if b.locking = b.issuing then -260
  else if !isDoor b x.account then -257
  else if xrp b.lockIssue != xrp b.issueIssue then -258
  else if !payOK x.reward then -255
  else if !(x.minimum.all (minOK b)) then -256
  else if !proper root b then -258
  else 0

def issuerCode (f : Nat → Option Bool) (i : Issue) : Int :=
  if xrp i then 0 else
    match f i.issuer with
    | none => 133
    | some true => 139
    | some false => 0

def reserveCode (balance : Option Int) (reserve missing : Int) : Int :=
  match balance with
  | none => missing
  | some v => if v < reserve then 141 else 0

def createClaim (e : Site) (s : Store) (x : Create) : Int :=
  let b := x.spec
  if (s (key b false)).isSome || (s (key b true)).isSome then 149
  else
    let code := issuerCode e.clawback (issue b (x.account == b.locking))
    if code != 0 then code else reserveCode e.balance e.reserve (-96)

def initial (x : Create) (page : Nat) : Row :=
  {spec := x.spec, account := x.account, page, reward := x.reward.value,
   minimum := x.minimum.map Amount.value}

def create (e : Site) (s : Store) (x : Create) : Except Int Row :=
  let flight := createFlight e.root x
  let claim := createClaim e s x
  if flight != 0 then .error flight
  else if claim != 0 then .error claim
  else if !e.accountFound then .error 144
  else match e.ownerPage with
       | none => .error 121
       | some p => .ok (initial x p)

structure Modify where
  spec : Spec
  account : Nat
  reward : Option Amount
  minimum : Option Amount
  flags : Nat

def clear (x : Modify) := x.flags &&& 0x10000 != 0

def modifyFlight (x : Modify) : Int :=
  if x.reward.isNone && x.minimum.isNone && !clear x then -299
  else if x.minimum.isSome && clear x then -299
  else if !isDoor x.spec x.account then -257
  else if !(x.reward.all payOK) then -255
  else if !(x.minimum.all (minOK x.spec)) then -256
  else 0

def modified (x : Modify) (r : Row) : Row :=
  {r with
   reward := (x.reward.map Amount.value).getD r.reward
   minimum := if clear x then none else (x.minimum.map Amount.value <|> r.minimum)}

def modify (s : Store) (accountFound : Bool) (peek : Store) (x : Modify) : Except Int Row :=
  let code := modifyFlight x
  let k := localKey x.spec x.account
  if code != 0 then .error code
  else if (s k).isNone then .error 140
  else if !accountFound then .error 144
  else match peek k with
       | none => .error 144
       | some r => .ok (modified x r)

variable {s peek : Store} {b : Spec} {r u : Row} {a : Nat} {v : Bool}
  {e : Site} {x : Create} {y : Modify} {root : Nat}

theorem gates (rules : Activation.Rules) {kind : Nat}
    (known : kind ∈ [44,46,47,48]) :
    Activation.typeGate rules kind =
      some (Activation.enabled rules AmendmentTable.featureXChainBridge.id) := by
  have id : Activation.gate kind = some AmendmentTable.featureXChainBridge.id := by
    simp at known
    rcases known with rfl|rfl|rfl|rfl <;> decide
  rw [Activation.typeGate,id]
  rfl

theorem side_iff : side b a = some v ↔
    (v = true ∧ a = b.locking) ∨ (v = false ∧ a ≠ b.locking ∧ a = b.issuing) := by
  unfold side
  split <;> simp_all
  exact and_comm

theorem side_door (h : side b a = some v) : door b v = a := by
  rcases side_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,_,rfl⟩ <;> rfl

theorem read_at_iff : readAt s b v = some r ↔ s (key b v) = some r ∧ r.spec = b := by
  simp [readAt]

theorem read_iff : read s b = some r ↔
    r.spec = b ∧ (s (key b true) = some r ∨
      (readAt s b true = none ∧ s (key b false) = some r)) := by
  cases h : readAt s b true with
  | none =>
    simp [read,h,read_at_iff,and_comm]
    intro same here
    rw [read_at_iff.mpr ⟨here,same⟩] at h
    contradiction
  | some z =>
    have m := read_at_iff.mp h
    simp [read,h,m.1]
    exact fun eq => eq ▸ m.2

theorem write_here (s : Store) (k : Key) (r : Row) : write s k r k = some r :=
  if_pos rfl

theorem write_else {j k : Key} (ne : j ≠ k) : write s k r j = s j := if_neg ne

def AcceptsMin (b : Spec) (m : Option Amount) : Prop :=
  ∀ z, m = some z → z.native = true ∧ 0 < z.value ∧
    b.lockIssue.currency = 0 ∧ b.issueIssue.currency = 0

def AcceptsReward (m : Option Amount) : Prop :=
  ∀ z, m = some z → z.native = true ∧ 0 ≤ z.value

theorem min_iff {m : Option Amount} : m.all (minOK b) = true ↔ AcceptsMin b m := by
  cases m <;> simp [AcceptsMin,minOK,xrp,and_assoc]

theorem pay_iff {m : Option Amount} : m.all payOK = true ↔ AcceptsReward m := by
  cases m <;> simp [AcceptsReward,payOK]

def Creation (root : Nat) (x : Create) : Prop :=
  x.spec.locking ≠ x.spec.issuing ∧
  (x.account = x.spec.locking ∨ x.account = x.spec.issuing) ∧
  xrp x.spec.lockIssue = xrp x.spec.issueIssue ∧
  (x.reward.native = true ∧ 0 ≤ x.reward.value) ∧
  AcceptsMin x.spec x.minimum ∧
  x.spec.issuing = (if xrp x.spec.issueIssue then root else x.spec.issueIssue.issuer) ∧
  x.spec.locking ≠ x.spec.lockIssue.issuer

theorem test_zero {n : Int} (ne : n ≠ 0) {p : Prop} [Decidable p] {z : Int} :
    (if p then n else z) = 0 ↔ ¬p ∧ z = 0 := by
  split <;> simp_all

theorem chain_zero {n z : Int} :
    (if n != 0 then n else z) = 0 ↔ n = 0 ∧ z = 0 := by
  by_cases h : n = 0 <;> simp [h]

theorem flight_iff : createFlight root x = 0 ↔ Creation root x := by
  simp only [createFlight,Creation,
    test_zero (by decide : (-260 : Int) ≠ 0),
    test_zero (by decide : (-257 : Int) ≠ 0),
    test_zero (by decide : (-258 : Int) ≠ 0),
    test_zero (by decide : (-255 : Int) ≠ 0),
    test_zero (by decide : (-256 : Int) ≠ 0),
    Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_true', and_true]
  simp [isDoor,min_iff,payOK,proper]

theorem issuer_iff {f : Nat → Option Bool} {i : Issue} :
    issuerCode f i = 0 ↔ i.currency = 0 ∨ f i.issuer = some false := by
  unfold issuerCode
  cases h : f i.issuer with
  | none => simp [xrp]
  | some flag => cases flag <;> simp [xrp]

theorem reserve_iff {balance : Option Int} {reserve missing : Int} (ne : missing ≠ 0) :
    reserveCode balance reserve missing = 0 ↔ ∃ y, balance = some y ∧ reserve ≤ y := by
  cases balance <;> simp [reserveCode,ne]

def CanOwn (e : Site) (s : Store) (x : Create) : Prop :=
  let i := issue x.spec (x.account == x.spec.locking)
  s (key x.spec false) = none ∧ s (key x.spec true) = none ∧
  (i.currency = 0 ∨ e.clawback i.issuer = some false) ∧
  ∃ y, e.balance = some y ∧ e.reserve ≤ y

theorem claim_iff : createClaim e s x = 0 ↔ CanOwn e s x := by
  simp only [createClaim,CanOwn,test_zero (by decide : (149 : Int) ≠ 0),chain_zero]
  simp [and_assoc,reserve_iff (by decide : (-96 : Int) ≠ 0),issuer_iff]

theorem check_ok {α : Type} {code : Int} {p : Prop} [Decidable p]
    {y : Except Int α} {row : α} :
    (if p then (.error code : Except Int α) else y) = .ok row ↔ ¬p ∧ y = .ok row := by
  split <;> simp_all

theorem create_iff : create e s x = .ok r ↔
    Creation e.root x ∧ CanOwn e s x ∧ e.accountFound = true ∧
      ∃ p, e.ownerPage = some p ∧ r = initial x p := by
  cases page : e.ownerPage <;>
    simp only [create,check_ok,page] <;> simp [flight_iff,claim_iff]
  intros
  exact eq_comm

def Modification (x : Modify) :=
  (x.reward.isSome = true ∨ x.minimum.isSome = true ∨ clear x = true) ∧
  (clear x = true → x.minimum = none) ∧
  (x.account = x.spec.locking ∨ x.account = x.spec.issuing) ∧
  AcceptsReward x.reward ∧ AcceptsMin x.spec x.minimum

theorem modify_flight_iff : modifyFlight y = 0 ↔ Modification y := by
  simp only [modifyFlight,Modification,
    test_zero (by decide : (-299 : Int) ≠ 0),
    test_zero (by decide : (-257 : Int) ≠ 0),
    test_zero (by decide : (-255 : Int) ≠ 0),
    test_zero (by decide : (-256 : Int) ≠ 0),
    Bool.not_eq_true, Bool.not_eq_false, and_true]
  simp [pay_iff,min_iff,isDoor]
  cases y.reward <;> cases y.minimum <;> cases clear y <;>
    by_cases door : y.account = y.spec.locking <;> simp [door]

theorem modify_iff (present : Bool) : modify s present peek y = .ok u ↔
    Modification y ∧ (s (localKey y.spec y.account)).isSome = true ∧
    present = true ∧ ∃ r, peek (localKey y.spec y.account) = some r ∧ u = modified y r := by
  cases h : peek (localKey y.spec y.account) <;>
    simp only [modify,check_ok,h] <;> simp [modify_flight_iff,Option.isSome_iff_ne_none]
  intros
  exact eq_comm

theorem unchanged (y : Modify) (r : Row) :
    (modified y r).spec = r.spec ∧ (modified y r).account = r.account ∧
    (modified y r).page = r.page ∧ (modified y r).claim = r.claim ∧
    (modified y r).createCount = r.createCount ∧ (modified y r).claimCount = r.claimCount :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem enabled_iff : (modified y r).minimum.isSome = true ↔
    clear y = false ∧ (y.minimum.isSome = true ∨ r.minimum.isSome = true) := by
  cases h : clear y <;> cases m : y.minimum <;> simp [modified,h,m]

def Sound (root : Nat) (r : Row) :=
  r.spec.locking ≠ r.spec.issuing ∧
  (r.account = r.spec.locking ∨ r.account = r.spec.issuing) ∧
  xrp r.spec.lockIssue = xrp r.spec.issueIssue ∧ proper root r.spec = true ∧
  0 ≤ r.reward ∧ (∀ z, r.minimum = some z → 0 < z ∧
    r.spec.lockIssue.currency = 0 ∧ r.spec.issueIssue.currency = 0) ∧
  r.claim < 2^64 ∧ r.createCount < 2^64 ∧ r.claimCount < 2^64

theorem initialized (h : create e s x = .ok r) :
    Sound e.root r ∧ r.claim = 0 ∧ r.createCount = 0 ∧ r.claimCount = 0 ∧
      r.spec = x.spec ∧ r.account = x.account ∧ r.reward = x.reward.value ∧
      r.minimum = x.minimum.map Amount.value := by
  obtain ⟨⟨doors,owner,currencies,rew,minimum,iss,lock⟩,_,_,p,_,rfl⟩ := create_iff.mp h
  refine ⟨⟨doors,owner,currencies,?_,rew.2,?_,by simp [initial],by simp [initial],by simp [initial]⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [initial,proper,iss,lock]
  intro z hit
  obtain ⟨a,found,rfl⟩ := Option.map_eq_some.mp hit
  exact (minimum a found).2

theorem safe_modify (old : Sound root r) (h : Modification y) (same : y.spec = r.spec) :
    Sound root (modified y r) := by
  obtain ⟨doors,owner,currencies,issued,rew,minimum,w⟩ := old
  obtain ⟨_,_,_,ok,valid⟩ := h
  refine ⟨doors,owner,currencies,issued,?_,?_,w⟩
  · cases a : y.reward with
    | none => simpa [modified,a] using rew
    | some x => simpa [modified,a] using (ok _ a).2
  intro z hit
  by_cases off : clear y = true
  · simp [modified,off] at hit
  cases m : y.minimum with
  | none =>
    apply minimum
    simpa [modified,off,m] using hit
  | some x =>
    simp [modified,off,m] at hit
    subst z
    simpa [modified,same] using (valid x m).2

theorem created_read (h : create e s x = .ok r) :
    read (write s (localKey x.spec x.account) r) x.spec = some r := by
  have cfg := (initialized h).2.2.2.2.1
  obtain ⟨⟨distinct,_⟩,⟨_,empty,_⟩,_⟩ := create_iff.mp h
  refine read_iff.mpr ⟨cfg,?_⟩
  unfold localKey
  cases x.account == x.spec.locking with
  | true => exact Or.inl (write_here ..)
  | false =>
    have ne : key x.spec true ≠ key x.spec false := by simp [key,door,issue,distinct]
    exact Or.inr ⟨by rw [readAt,write_else ne,empty]; rfl,write_here ..⟩

theorem already_created (h : create e s x = .ok r) :
    create e (write s (localKey x.spec x.account) r) x = .error 149 := by
  have ok := flight_iff.mpr (create_iff.mp h).1
  cases loc : x.account == x.spec.locking <;>
    simp [create,ok,localKey,loc,createClaim,write_here]

theorem modify_sound (h : modify s true s y = .ok u) (prior : s (localKey y.spec y.account) = some r)
    (same : y.spec = r.spec) (old : Sound root r) :
    Sound root u ∧ u.spec = r.spec ∧ u.account = r.account ∧
    u.page = r.page ∧ u.claim = r.claim ∧ u.createCount = r.createCount ∧ u.claimCount = r.claimCount := by
  obtain ⟨valid,_,_,z,seen,rfl⟩ := (modify_iff _).mp h
  cases Option.some.inj (prior.symm.trans seen)
  exact ⟨safe_modify old valid same,unchanged ..⟩

end XRPL.BridgeSetup
