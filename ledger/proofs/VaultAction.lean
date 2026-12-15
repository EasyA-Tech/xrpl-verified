import VaultFlow

/-! Creation, metadata-only changes and the per-transaction switch. -/
namespace XRPL.VaultAction
open VaultMath VaultData VaultJournal VaultDelta VaultBalance VaultTrade
open TreeUpdate (sameKey sameKey_iff)
open VaultPhase (phase)

def issuerId (s : Shares) := s.issue.extractLsb' 0 160

def root (c : Context) (s : Shares) :=
  c.env.account (c.hash (SHAHalf.accountInput (issuerId s).toNat))

def create (c : Context) (v : Vault) (s : Shares) :=
  empty v && v.loss == 0 && s.total == 0 &&
  (!v.fixed || (v.deployed == 0 && v.accrued == 0)) &&
  v.pseudo == issuerId s &&
  (root c s).any (fun p => p.pseudo && p.vault.any (fun k => sameKey k v.key)) &&
  VaultPhase.window v.dates

def Created (c : Context) (v : Vault) (s : Shares) :=
  v.available = 0 ∧ v.total = 0 ∧ v.loss = 0 ∧ s.total = 0 ∧
  (v.fixed = true → v.deployed = 0 ∧ v.accrued = 0) ∧
  v.pseudo = issuerId s ∧
  (∃ p, root c s = some p ∧ p.pseudo = true ∧ p.vault = some v.key) ∧
  (v.dates.closed = true → ∃ sub red, v.dates.sub = some sub ∧ v.dates.red = some red ∧
    VaultPhase.Within sub red)

def setting (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  (pseudo c s b).isNone && a.total == b.total &&
  !(decide (0 < b.maximum) && decide (b.total > b.maximum) &&
    (!fix34 c || c.env.setsMaximum || a.maximum != b.maximum)) &&
  a.available == b.available &&
  (find s.oldS a.share).all (fun p => p.total == q.total)

def Setting (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  pseudo c s b = none ∧ a.total = b.total ∧
  (0 < b.maximum → b.maximum < b.total →
    fix34 c = true ∧ c.env.setsMaximum = false ∧ a.maximum = b.maximum) ∧
  a.available = b.available ∧
  (∀ p, find s.oldS a.share = some p → p.total = q.total)

def action (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  let prior := find s.oldS a.share
  match c.tx with
  | 66 => setting c s a b q
  | 68 => prior.isSome && deposit c s a b
  | 69 => prior.isSome && withdraw c s a b
  | 70 => prior.any (claw c s a b)
  | 80 => VaultPhase.loan (phase c.env.now b.dates)
  | 82 | 84 => true
  | _ => false

def Action (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  (c.tx = 66 ∧ Setting c s a b q) ∨
  (c.tx = 68 ∧ (find s.oldS a.share).isSome = true ∧ Deposit c s a b) ∨
  (c.tx = 69 ∧ (find s.oldS a.share).isSome = true ∧ Withdraw c s a b) ∨
  (c.tx = 70 ∧ ∃ p, find s.oldS a.share = some p ∧ Claw c s a b p) ∨
  (c.tx = 80 ∧ (phase c.env.now b.dates = .noPhase ∨ phase c.env.now b.dates = .investment)) ∨
  c.tx = 82 ∨ c.tx = 84

def live (c : Context) (s : Scan) (old : Option Vault) (b : Vault) :=
  (lookup c s b).any fun q =>
    balance c b q &&
    match old with
    | none => c.tx == 65 && create c b q
    | some a => change c a b && action c s a b q

def Live (c : Context) (s : Scan) (old : Option Vault) (b : Vault) :=
  ∃ q, lookup c s b = some q ∧ Sound c b q ∧
    match old with
    | none => c.tx = 65 ∧ Created c b q
    | some a => Permitted c a b ∧ Action c s a b q

variable {c : Context} {s : Scan} {a b : Vault} {q : Shares} {old : Option Vault}

theorem create_iff : create c b q = true ↔ Created c b q := by
  have account :
      (root c q).any (fun p => p.pseudo && p.vault.any (fun k => sameKey k b.key)) = true ↔
      ∃ p, root c q = some p ∧ p.pseudo = true ∧ p.vault = some b.key := by
    cases h : root c q with
    | none => simp
    | some p => cases r : p.vault <;> simp [r,sameKey_iff]
  unfold create Created empty
  rw [Bool.and_eq_true,VaultPhase.period,Bool.and_eq_true,account]
  cases h : b.fixed <;> simp [h,and_assoc]

theorem setting_iff : setting c s a b q = true ↔ Setting c s a b q := by
  have test : (!(decide (0 < b.maximum) && decide (b.total > b.maximum) &&
        (!fix34 c || c.env.setsMaximum || a.maximum != b.maximum))) = true ↔
        (0 < b.maximum → b.maximum < b.total →
          fix34 c = true ∧ c.env.setsMaximum = false ∧ a.maximum = b.maximum) := by
    by_cases x : 0 < b.maximum <;> by_cases y : b.maximum < b.total <;>
      simp [GT.gt,x,y,Int.not_le.mpr,and_assoc] <;> omega
  have shares : (find s.oldS a.share).all (fun p => p.total == q.total) = true ↔
      ∀ p, find s.oldS a.share = some p → p.total = q.total := by
    cases h : find s.oldS a.share <;> simp
  simp only [setting,Setting,Bool.and_eq_true,test,shares,beq_iff_eq,and_assoc,
    Option.isNone_iff_eq_none]

theorem action_iff : action c s a b q = true ↔ Action c s a b q := by
  have recover : (find s.oldS a.share).any (claw c s a b) = true ↔
      ∃ p, find s.oldS a.share = some p ∧ Claw c s a b p := by
    cases h : find s.oldS a.share <;> simp [claw_iff]
  unfold action Action
  split <;> simp_all only [true_and,false_and,or_false,false_or,or_true,true_or,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,deposit_iff,withdraw_iff,setting_iff,
    VaultPhase.loan] <;> simp_all

theorem live_iff : live c s old b = true ↔ Live c s old b := by
  cases v : lookup c s b <;> cases old <;>
    simp [live,Live,v,sound,create_iff,change_iff,action_iff]

theorem restricted (h : Action c s a b q) :
    c.tx = 66 ∨ c.tx = 68 ∨ c.tx = 69 ∨ c.tx = 70 ∨ c.tx = 80 ∨ c.tx = 82 ∨ c.tx = 84 := by
  rcases h with h|h|h|h|h|h|h <;> first | have := h.1; omega | omega

theorem no_withdraw (ok : Action c s a b q) (lock : phase c.env.now b.dates = .investment) :
    c.tx ≠ 69 := by
  intro eq
  simp [Action,eq] at ok
  exact ok.2.1 lock

theorem origin (ok : Action c s a b q) (orig : c.tx = 80) (closed : b.dates.closed = true)
    (window : VaultPhase.window b.dates = true) :
    ∃ sub red, b.dates.sub = some sub ∧ b.dates.red = some red ∧
      VaultPhase.Within sub red ∧ sub < c.env.now ∧ c.env.now < red := by
  apply VaultPhase.loan_window closed window
  simpa [Action,orig,VaultPhase.loan] using ok

end XRPL.VaultAction
