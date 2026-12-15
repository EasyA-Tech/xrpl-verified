import VaultDelta

/-! Per-vault checks prior to the transaction-specific dispatch. -/
namespace XRPL.VaultBalance
open VaultMath VaultData VaultJournal
open MPTIndex (Issue)

def empty (v : Vault) := v.available == 0 && v.total == 0
def find (xs : List Shares) (id : Issue) := xs.find? fun s => s.issue == id

def lookup (c : Context) (s : Scan) (v : Vault) :=
  (find s.newS v.share).or
    ((c.env.issuance (c.hash (MPTIndex.issueInput v.share))).map shares)

def issuance (v : Vault) (s : Shares) :=
  if s.total == 0 then empty v && (!v.fixed || v.deployed == 0)
  else decide (s.total ≤ s.maximum)

def loss (c : Context) (v : Vault) :=
  if v.fixed then decide (v.loss ≤ v.deployed)
  else below c.env.math v.asset (fix34 c) (scale c.env.math v.asset v.total)
    v.loss (c.env.math.sub v.total v.available)

def cached (m : Math) (v : Vault) :=
  m.cast .down v.asset (m.add .down v.available v.deployed)

def strict (m : Math) (v : Vault) :=
  decide (0 ≤ v.deployed) && m.cast .ambient v.asset v.deployed == v.deployed &&
  v.total == cached m v && decide (0 ≤ v.accrued)

def balance (c : Context) (v : Vault) (s : Shares) :=
  issuance v s && decide (0 ≤ v.available) &&
  (if v.available > v.total then false else loss c v) &&
  (!v.fixed || strict c.env.math v) &&
  (!fix34 c || decide (0 ≤ v.loss)) && decide (0 ≤ v.total) && decide (0 ≤ v.maximum)

def lending (tx : Nat) := tx == 80 || tx == 84 || tx == 82
def manager (tx : Nat) := tx == 82 || tx == 84

def change (c : Context) (a b : Vault) :=
  (modern c || (a.asset == b.asset && a.pseudo == b.pseudo && a.share == b.share)) &&
  (!b.fixed || a.deployed == b.deployed || lending c.tx) &&
  (a.loss == b.loss || manager c.tx) &&
  (!b.fixed || a.accrued == b.accrued || lending c.tx)

def Issued (v : Vault) (s : Shares) :=
  s.total ≤ s.maximum ∧ (s.total = 0 → v.total = 0 ∧ v.available = 0 ∧
    (v.fixed = true → v.deployed = 0))

def Backed (m : Math) (v : Vault) :=
  v.loss ≤ v.deployed ∧ 0 ≤ v.deployed ∧ m.cast .ambient v.asset v.deployed = v.deployed ∧
  v.total = cached m v ∧ 0 ≤ v.accrued

def Gap (c : Context) (v : Vault) :=
  let m := c.env.math
  let diff := m.sub v.total v.available
  if fix34 c = true ∧ integral v.asset = false then
    v.loss ≤ m.add .ambient diff (unitAt m (scale m v.asset v.total))
  else v.loss ≤ diff

structure Sound (c : Context) (v : Vault) (s : Shares) : Prop where
  supply : Issued v s
  available : 0 ≤ v.available
  bounded : v.available ≤ v.total
  maximum : 0 ≤ v.maximum
  floor : fix34 c = true → 0 ≤ v.loss
  precise : v.fixed = true → Backed c.env.math v
  legacy : v.fixed = false → Gap c v

def Permitted (c : Context) (a b : Vault) :=
  (modern c = false → a.asset = b.asset ∧ a.pseudo = b.pseudo ∧ a.share = b.share) ∧
  (a.loss ≠ b.loss → c.tx = 82 ∨ c.tx = 84) ∧
  (b.fixed = true → a.deployed ≠ b.deployed ∨ a.accrued ≠ b.accrued →
    c.tx = 80 ∨ c.tx = 84 ∨ c.tx = 82)

variable {c : Context} {a b v : Vault} {s : Shares} {rs : List Shares} {j : Issue}

theorem found : find rs j = some s ↔ ∃ xs ys, rs = xs ++ s :: ys ∧
    s.issue = j ∧ ∀ z ∈ xs, z.issue ≠ j := by
  rw [find,List.find?_eq_some_iff_append]
  simp [and_assoc,and_left_comm,and_comm]

theorem missing : find rs j = none ↔ ∀ t ∈ rs, t.issue ≠ j := by
  simp [find,List.find?_eq_none]

theorem fallback (c : Context) (s : Scan) (v : Vault)
    (miss : ∀ t ∈ s.newS, t.issue ≠ v.share) :
    lookup c s v = (c.env.issuance (c.hash (MPTIndex.issueInput v.share))).map shares := by
  rw [lookup,missing.mpr miss]; rfl

theorem issued : issuance v s = true ↔ Issued v s := by
  by_cases z : s.total = 0#64
  · have lower : 0#64 ≤ s.maximum := by simp [BitVec.le_def]
    cases b : v.fixed <;> simp [issuance,Issued,empty,z,b,lower,and_comm,and_assoc,and_left_comm]
  simp [issuance,Issued,z]

theorem precise (m : Math) : strict m v = true ↔
    0 ≤ v.deployed ∧ m.cast .ambient v.asset v.deployed = v.deployed ∧
    v.total = cached m v ∧ 0 ≤ v.accrued := by simp [strict,and_assoc]

theorem prior_iff (old : v.fixed = false) : loss c v = true ↔ Gap c v := by
  cases z : fix34 c <;> cases t : integral v.asset <;> simp [Gap,loss,below,old,z,t]

theorem sound : balance c v s = true ↔ Sound c v s := by
  have bound : (if v.available > v.total then false else loss c v) = true ↔
      v.available ≤ v.total ∧ loss c v = true := by
    split <;> simp <;> omega
  simp only [balance,Bool.and_eq_true,issued,decide_eq_true_eq,bound,Bool.or_eq_true,
    Bool.not_eq_true',precise]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨iss,pos⟩,le,ok⟩,fix⟩,min⟩,_⟩,mx⟩
    refine ⟨iss,pos,le,mx,fun on => min.resolve_left (by simp [on]),?_,
      fun old => (prior_iff old).mp ok⟩
    intro h
    exact ⟨by simpa [loss,h] using ok,fix.resolve_left (by simp [h])⟩
  intro h
  refine ⟨⟨⟨⟨⟨⟨h.supply,h.available⟩,h.bounded,?_⟩,?_⟩,?_⟩,
    Int.le_trans h.available h.bounded⟩,h.maximum⟩
  · cases w : v.fixed with
    | false => exact (prior_iff w).mpr (h.legacy w)
    | true => simpa [loss,w] using (h.precise w).1
  · cases w : v.fixed
    · exact .inl rfl
    exact .inr (h.precise w).2
  cases w : fix34 c
  · exact .inl rfl
  exact .inr (h.floor w)

theorem change_iff : change c a b = true ↔ Permitted c a b := by
  simp only [change,Permitted,manager,lending,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',or_assoc,and_assoc]
  constructor
  · rintro ⟨ident,principal,lost,gain⟩
    refine ⟨fun m => ident.resolve_left (by simp [m]),fun ne => lost.resolve_left ne,?_⟩
    rintro fix (changed|changed)
    · exact (principal.resolve_left (by simp [fix])).resolve_left changed
    exact (gain.resolve_left (by simp [fix])).resolve_left changed
  rintro ⟨ident,lost,changeOK⟩
  refine ⟨?_,?_,?_,?_⟩
  · cases h : modern c
    · exact .inr (ident h)
    exact .inl rfl
  · cases h : b.fixed
    · exact .inl rfl
    exact .inr (if x : a.deployed = b.deployed then .inl x else .inr (changeOK h (.inl x)))
  · exact if x : a.loss = b.loss then .inl x else .inr (lost x)
  cases h : b.fixed
  · exact .inl rfl
  exact .inr (if x : a.accrued = b.accrued then .inl x else .inr (changeOK h (.inr x)))

theorem liquid (ok : balance c v s = true) : 0 ≤ v.total ∧ 0 ≤ v.available ∧ v.available ≤ v.total :=
  let p := sound.mp ok
  ⟨Int.le_trans p.available p.bounded,p.available,p.bounded⟩

theorem empty_supply (ok : balance c v s = true) (z : s.total = 0) :
    v.total = 0 ∧ v.available = 0 ∧ (v.fixed = true → v.deployed = 0) :=
  (sound.mp ok).supply.2 z

theorem accounting (ok : balance c v s = true) (prec : v.fixed = true)
    (sum : c.env.math.add .down v.available v.deployed = v.available + v.deployed)
    (stored : c.env.math.cast .down v.asset (v.available + v.deployed) = v.available + v.deployed) :
    v.total = v.available + v.deployed ∧ v.available + v.loss ≤ v.total := by
  obtain ⟨lo,_,_,eq,_⟩ := (sound.mp ok).precise prec
  rw [cached,sum,stored] at eq
  omega

theorem zero_loss (ok : balance c v s = true) (prec : v.fixed = true)
    (fix : fix34 c = true) (z : s.total = 0) : v.loss = 0 := by
  have low := (sound.mp ok).floor fix
  have high := ((sound.mp ok).precise prec).1
  rw [(empty_supply ok z).2.2 prec] at high
  omega

end XRPL.VaultBalance
