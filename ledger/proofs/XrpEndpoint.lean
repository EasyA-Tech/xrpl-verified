import Std

/-! XRPEndpointStep.cpp on nonnegative drops. The two seen fields are
membership in seenDirectAssets[0] and [1] for xrpIssue(). -/
namespace XRPL.XrpEndpoint

structure Context where
  account : Nat
  first : Bool
  last : Bool
  crossing : Bool
  mpt : Bool
  line : Bool
  token : Bool
  accountExists : Bool
  freeze : Int
  seen0 : Bool
  seen1 : Bool
  deriving DecidableEq, Repr

structure Step where
  account : Nat
  last : Bool
  crossing : Bool
  adjustment : Int
  deriving DecidableEq, Repr

structure Result where
  code : Int
  step : Option Step
  seen0 : Bool
  seen1 : Bool
  deriving DecidableEq, Repr

structure Freeze where
  destination : Bool
  globalFlag : Bool
  line : Bool
  high : Bool
  low : Bool
  deepHigh : Bool
  deepLow : Bool
  fixLP : Bool
  hasAMM : Bool
  ammPresent : Bool
  lpFrozen : Bool
  deriving DecidableEq, Repr

def lineFrozen (src dst : Nat) (f : Freeze) : Bool :=
  f.line && ((if dst > src then f.high else f.low) || f.deepHigh || f.deepLow)

def checkFreeze (src dst : Nat) (f : Freeze) : Int :=
  if f.destination && f.globalFlag then -94
  else if lineFrozen src dst f then -94
  else if f.fixLP && f.destination && f.hasAMM then
    if !f.ammPresent then 144 else if f.lpFrozen then -94 else 0
  else 0

def existsAsset (c : Context) := if c.mpt then c.token else c.line

def build (c : Context) : Step :=
  ⟨c.account,c.last,c.crossing,if c.crossing && c.first && !existsAsset c then -1 else 0⟩

def accounts (s : Step) : Nat × Nat :=
  if s.last then (0,s.account) else (s.account,0)

def equal (a b : Step) : Bool :=
  a.crossing == b.crossing && a.account == b.account && a.last == b.last

def paymentEqual (a : Step) (account : Nat) : Bool :=
  !a.crossing && a.account == account

def duplicate (c : Context) := if c.last then c.seen0 else c.seen1

def code (c : Context) : Int :=
  if c.account = 0 then -291
  else if !c.accountExists then -96
  else if !c.first && !c.last then -291
  else if c.freeze ≠ 0 then c.freeze
  else if duplicate c then -290
  else 0

def make (c : Context) : Result :=
  let ter := code c
  if ter ≠ 0 then ⟨ter,none,c.seen0,c.seen1⟩
  else ⟨0,some (build c),c.seen0 || c.last,c.seen1 || !c.last⟩

def checked (c : Context) (f : Freeze) : Result :=
  let pair := accounts (build c)
  make { c with freeze := checkFreeze pair.1 pair.2 f }

def amount (s : Step) (balance request : Nat) : Nat :=
  if s.last then request else min balance request

/-- Both amount fields are the first component. The cache is shared. -/
def move (s : Step) (balance request : Nat) (sent : Bool) (cache : Option Nat) :
    Nat × Option Nat :=
  let n := amount s balance request
  if sent then (n,some n) else (0,cache)

def validate (s : Step) (balance request : Nat) (cache : Option Nat) : Bool × Nat :=
  if cache.isNone then (false,0)
  else if !s.last && decide (balance < request) then (false,balance)
  else (true,request)

variable {c : Context} {f : Freeze} {s : Step} {balance request : Nat} {cache : Option Nat}

theorem adjustment_iff : (build c).adjustment = -1 ↔
    c.crossing = true ∧ c.first = true ∧ existsAsset c = false := by
  simp [build,and_assoc]

theorem adjustment_cases (c : Context) :
    (build c).adjustment = -1 ∨ (build c).adjustment = 0 := by
  unfold build
  simp only
  split <;> simp

theorem freeze_ok {src dst : Nat} :
    checkFreeze src dst f = 0 ↔
    (f.destination = true → f.globalFlag = false) ∧ lineFrozen src dst f = false ∧
      (f.fixLP = true → f.destination = true → f.hasAMM = true →
        f.ammPresent = true ∧ f.lpFrozen = false) := by
  unfold checkFreeze
  (repeat' split) <;> simp_all

theorem code_ok : code c = 0 ↔
    c.account ≠ 0 ∧ c.accountExists = true ∧ (c.first = true ∨ c.last = true) ∧
      c.freeze = 0 ∧ duplicate c = false := by
  unfold code
  (repeat' split) <;> simp_all
  cases e : c.first <;> simp_all

theorem made : (make c).step = some s ↔
    c.account ≠ 0 ∧ c.accountExists = true ∧ (c.first = true ∨ c.last = true) ∧
      c.freeze = 0 ∧ duplicate c = false ∧ build c = s := by
  have aux : (make c).step = some s ↔ code c = 0 ∧ build c = s := by
    by_cases h : code c = 0 <;> simp [make,h]
  rw [aux,code_ok]
  simp [and_assoc]

theorem success : (make c).code = 0 ↔ code c = 0 := by
  simp [make]
  split <;> simp_all

theorem rejected (fail : code c ≠ 0) : make c = ⟨code c,none,c.seen0,c.seen1⟩ := by
  simp [make,fail]

theorem accepted (ok : code c = 0) :
    make c = ⟨0,some (build c),c.seen0 || c.last,c.seen1 || !c.last⟩ := by
  simp [make,ok]

theorem zero : c.account = 0 → code c = -291 := by intro h; simp [code,h]

theorem missing (nz : c.account ≠ 0) (off : c.accountExists = false) : code c = -96 := by
  simp [code,nz,off]

theorem loop (ok : code c = 0) :
    code {c with seen0 := (make c).seen0,seen1 := (make c).seen1} = -290 := by
  rw [accepted ok]
  obtain ⟨a,b,p,d,_⟩ := code_ok.mp ok
  cases e : c.last <;> simp [code,a,b,d,duplicate,e] at p ⊢
  simp [p]

theorem amount_le (s : Step) (balance request : Nat) : amount s balance request ≤ request := by
  unfold amount
  split <;> omega

theorem insufficient (src : s.last = false) (small : balance < request) (n : Nat) :
    validate s balance request (some n) = (false,balance) := by simp [validate,src,small]

theorem valid_iff :
    (validate s balance request cache).1 = true ↔
    cache.isSome = true ∧ (s.last = true ∨ request ≤ balance) := by
  cases cache <;> cases h : s.last <;> simp [validate,h]
  split <;> simp <;> omega

theorem replay (s : Step) (balance request n : Nat) :
    validate s balance (amount s balance request) (some n) =
    (true,amount s balance request) := by
  cases h : s.last <;> simp [validate,amount,h]
  omega

end XRPL.XrpEndpoint
