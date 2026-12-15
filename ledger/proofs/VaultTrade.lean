import VaultTotals

/-! Asset and share changes for deposits, withdrawals and vault clawback. -/
namespace XRPL.VaultTrade
open VaultMath VaultData VaultJournal VaultDelta VaultTotals
open FreezeLines (ID)
open VaultBalance (empty)
open VaultPhase (phase)

def pseudo (c : Context) (s : Scan) (v : Vault) := deltaAssets c s v.asset v.pseudo

def deposits (c : Context) (s : Scan) (b : Vault) (p : Movement) :=
  issuer b.asset == some c.sender ||
  (party c s b.asset c.sender).any fun sender =>
    let k := localScale p.scale sender
    let n := round c.env.math b.asset sender.value k
    let v := round c.env.math b.asset p.rounded k
    decide (n < 0) && close c.env.math b.asset (fix34 c) k (-v) n

def deposit (c : Context) (s : Scan) (a b : Vault) :=
  VaultPhase.deposit (phase c.env.now b.dates) &&
  (pseudo c s b).any fun d =>
    let p := movement c a b d
    decide (p.rounded ≤ round c.env.math b.asset c.env.amount p.scale) &&
    decide (0 < used b p) && deposits c s b p &&
    (decide (b.maximum ≤ 0) || decide (b.total ≤ b.maximum)) &&
    matchShares c s b c.sender true && totals c a b p

def recipient (c : Context) := c.env.destination.getD c.sender
def distinct (c : Context) := c.env.destination.any fun id => id != c.sender
def adjustedFee (c : Context) (v : Vault) :=
  fix35 c && distinct c && !native v.asset &&
  issuer v.asset != some c.sender && c.env.rate v.asset != 1000000000

def tolerate (c : Context) (v : Vault) := fix32 c && !integral v.asset

def reduced (c : Context) (v : Vault) (p : Movement) (d : Delta) :=
  let z := -(round c.env.math v.asset p.rounded (localScale p.scale d))
  if adjustedFee c v then fee c.env.math v.asset z (c.env.rate v.asset) else z

def negligible (c : Context) (v : Vault) (p : Movement) (d : Delta) :=
  !adjustedFee c v && tolerate c v &&
  round c.env.math v.asset (c.env.math.sub (-p.exact) d.value) (d.scale.getD 80) .down == 0

def destination (c : Context) (v : Vault) (p : Movement) (d : Delta) :=
  let k := localScale p.scale d
  let n := round c.env.math v.asset d.value k
  (if tolerate c v then decide (0 ≤ n) else decide (0 < n)) &&
  (negligible c v p d || close c.env.math v.asset (fix34 c) k (reduced c v p d) n)

def receive (c : Context) (s : Scan) (v : Vault) (p : Movement) (zero : Bool) :=
  issuer v.asset == some (recipient c) ||
    ((!distinct c || (party c s v.asset c.sender).isNone) &&
      match party c s v.asset (recipient c) with
      | none => zero
      | some d => destination c v p d)

def withdraw (c : Context) (s : Scan) (a b : Vault) :=
  let delta := pseudo c s b
  let zero := fix34 c && delta.isNone && a.total == a.loss
  let p := movement c a b (delta.getD {})
  VaultPhase.withdraw (phase c.env.now b.dates) &&
    (delta.isSome || zero) && (zero || decide (used b p < 0)) &&
    receive c s b p zero && matchShares c s b c.sender false && totals c a b p

def allowed (c : Context) (a b : Vault) (q : Shares) :=
  issuer b.asset == some c.sender ||
    (decide (0 < q.total) && empty a && a.owner == c.sender)

def claw (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  allowed c a b q &&
  (match pseudo c s b with
    | none => empty a
    | some d =>
      let p := movement c a b d
      decide (used b p < 0) && totals c a b p) &&
  matchShares c s b c.env.holder false

variable {c : Context} {s : Scan} {a b : Vault} {p : Movement} {d : Delta} {q : Shares} {z : Bool}

def Deposit (c : Context) (s : Scan) (a b : Vault) :=
  (phase c.env.now b.dates = .noPhase ∨ phase c.env.now b.dates = .subscription) ∧
  ∃ d, pseudo c s b = some d ∧
    let p := movement c a b d
    p.rounded ≤ round c.env.math b.asset c.env.amount p.scale ∧
    0 < used b p ∧ deposits c s b p = true ∧ (0 < b.maximum → b.total ≤ b.maximum) ∧
    Paired c s b c.sender true ∧ totals c a b p = true

def Withdraw (c : Context) (s : Scan) (a b : Vault) :=
  phase c.env.now b.dates ≠ .investment ∧ Paired c s b c.sender false ∧
  match pseudo c s b with
    | none => fix34 c = true ∧ a.total = a.loss ∧
      receive c s b (movement c a b {}) true = true ∧ totals c a b (movement c a b {}) = true
    | some d => used b (movement c a b d) < 0 ∧
      receive c s b (movement c a b d) false = true ∧ totals c a b (movement c a b d) = true

def Claw (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  (issuer b.asset = some c.sender ∨ (0 < q.total ∧
    a.available = 0 ∧ a.total = 0 ∧ a.owner = c.sender)) ∧
  (match pseudo c s b with
   | none => a.available = 0 ∧ a.total = 0
   | some d => used b (movement c a b d) < 0 ∧ totals c a b (movement c a b d) = true) ∧
  Paired c s b c.env.holder false

theorem distinct_iff : distinct c = true ↔ recipient c ≠ c.sender := by
  cases h : c.env.destination <;> simp [distinct,recipient,h]

theorem fee_iff : adjustedFee c b = true ↔ fix35 c = true ∧ recipient c ≠ c.sender ∧
    native b.asset = false ∧ issuer b.asset ≠ some c.sender ∧ c.env.rate b.asset ≠ 1000000000 := by
  simp [adjustedFee,distinct_iff,and_assoc]

theorem strict (h : adjustedFee c b = true) :
    destination c b p d = true →
    let k := localScale p.scale d
    close c.env.math b.asset (fix34 c) k
      (fee c.env.math b.asset (-(round c.env.math b.asset p.rounded k)) (c.env.rate b.asset))
      (round c.env.math b.asset d.value k) = true := by
  simp [destination,negligible,h,reduced]

theorem one_party (h : receive c s b p z = true) (notIssuer : issuer b.asset ≠ some (recipient c))
    (other : recipient c ≠ c.sender) : party c s b.asset c.sender = none := by
  have ne := distinct_iff.mpr other
  simp [receive,notIssuer,ne] at h
  exact h.1

theorem deposit_iff : deposit c s a b = true ↔ Deposit c s a b := by
  have maxOK : (b.maximum ≤ 0 ∨ b.total ≤ b.maximum) ↔ (0 < b.maximum → b.total ≤ b.maximum) := by omega
  cases h : pseudo c s b <;>
    simp [deposit,Deposit,VaultPhase.deposit,h,paired,maxOK,and_assoc]

theorem withdraw_iff : withdraw c s a b = true ↔ Withdraw c s a b := by
  cases h : pseudo c s b with
  | some d => simp [withdraw,Withdraw,h,VaultPhase.withdraw,paired,and_assoc,and_left_comm,and_comm]
  | none =>
    cases fix : fix34 c <;> by_cases eq : a.total = a.loss <;>
      simp [withdraw,Withdraw,h,VaultPhase.withdraw,paired,fix,eq,and_assoc,and_left_comm,and_comm]

theorem claw_iff : claw c s a b q = true ↔ Claw c s a b q := by
  cases h : pseudo c s b <;> simp [claw,allowed,Claw,h,empty,paired,and_assoc]

end XRPL.VaultTrade
