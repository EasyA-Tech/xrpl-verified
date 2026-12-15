import VaultAction

/-! Total normal-return model of ValidVault for the closed-ledger journal.
    Most failures use the feature gate. A matched deletion has an explicit
    ungated return for nonzero balances or supply. -/
namespace XRPL.InvariantVault
open VaultData VaultJournal VaultBalance VaultAction

def must (n : Nat) := [65,66,67,68,69,70,80,84].contains n
def modifies (n : Nat) := must n || n == 82

def deleted (c : Context) (s : Scan) (a : Vault) :=
  if c.tx != 67 then !enforce c else
    match find s.oldS a.share with
    | none => !enforce c
    | some q => q.total == 0 && empty a

def finalize (c : Context) (rc : Int) (s : Scan) :=
  if rc != 0 then true
  else if s.newV.isEmpty && s.oldV.isEmpty then !must c.tx || !enforce c
  else if !modifies c.tx then !enforce c
  else if decide (1 < s.oldV.length) || decide (1 < s.newV.length) then !enforce c
  else
    match s.newV with
    | [] => s.oldV.head?.elim (!enforce c) (deleted c s)
    | b :: _ => if c.tx == 67 then !enforce c else
        VaultAction.live c s s.oldV.head? b || !enforce c

def check (c : Context) (rc : Int) (rs : List Row) :=
  finalize c rc (scan c.env rs)

def Cleared (a : Vault) (q : Shares) := q.total = 0 ∧ a.available = 0 ∧ a.total = 0

def Deleted (c : Context) (s : Scan) (a : Vault) :=
  (enforce c = true → c.tx = 67 ∧ ∃ q, find s.oldS a.share = some q) ∧
  (c.tx = 67 → ∀ q, find s.oldS a.share = some q → Cleared a q)

def Good (c : Context) (s : Scan) :=
  match s.oldV, s.newV with
  | [], [] => enforce c = true → must c.tx = false
  | [a], [] => Deleted c s a
  | [], [b] => enforce c = true → Live c s none b
  | [a], [b] => enforce c = true → Live c s (some a) b
  | _, _ => enforce c = false

def Valid (c : Context) (rc : Int) (rs : List Row) := rc = 0 → Good c (scan c.env rs)

variable {c : Context} {rc : Int} {rs : List Row} {s : Scan} {a b : Vault}

theorem must_iff (n : Nat) :
    must n = true ↔ (65 ≤ n ∧ n ≤ 70) ∨ n = 80 ∨ n = 84 := by
  simp [must]; omega

theorem may_iff (n : Nat) :
    modifies n = true ↔ (65 ≤ n ∧ n ≤ 70) ∨ n = 80 ∨ n = 82 ∨ n = 84 := by
  simp [modifies,must]; omega

theorem permitted {old : Option Vault} (go : Live c s old b) :
    modifies c.tx = true ∧ c.tx ≠ 67 := by
  obtain ⟨_,_,_,branch⟩ := go
  rw [may_iff]
  cases old with
  | none => have eq := branch.1; omega
  | some v => have range := restricted branch.2; omega

theorem cleared_iff :
    deleted c s a = true ↔ Deleted c s a := by
  by_cases t : c.tx = 67
  · cases w : find s.oldS a.share <;> simp [deleted,Deleted,t,w,Cleared,empty]
  simp [deleted,Deleted,t]

theorem no_shares (x : Vault) (q : Shares) (issued : find s.oldS x.share = some q)
    (tx : c.tx = 67) : deleted c s x = true ↔ Cleared x q := by
  simp [deleted,tx,issued,Cleared,empty]

theorem can_remove (ok : Deleted c s a) (on : enforce c = true) :
    c.tx = 67 ∧ ∃ q, find s.oldS a.share = some q ∧ Cleared a q := by
  obtain ⟨tx,q,found⟩ := ok.1 on
  exact ⟨tx,q,found,ok.2 tx q found⟩

theorem nonprivileged (no : modifies c.tx = false) :
    Deleted c s a ↔ enforce c = false := by
  have t : c.tx ≠ 67 := fun h => by rw [h] at no; contradiction
  simp [Deleted,t]

theorem current (old : Option Vault) :
    (if !modifies c.tx then !enforce c else if c.tx == 67 then !enforce c else
      VaultAction.live c s old b || !enforce c) = true ↔
      (enforce c = true → Live c s old b) := by
  by_cases pass : Live c s old b
  · obtain ⟨may,tx⟩ := permitted pass
    simp [may,tx,live_iff,pass]
  cases en : enforce c <;> cases m : modifies c.tx <;> by_cases t : c.tx = 67 <;>
    simp [en,m,t,live_iff,pass]

theorem successful : finalize c 0 s = true ↔ Good c s := by
  cases old : s.oldV with
  | nil =>
    cases newV : s.newV with
    | nil => cases en : enforce c <;> simp [finalize,Good,old,newV,en]
    | cons v vs =>
      cases vs
      · simpa [finalize,Good,old,newV] using (current (s := s) (c := c) (b := v) none)
      cases m : modifies c.tx <;> simp [finalize,Good,old,newV,m]
  | cons v vs =>
    cases vs with
    | cons w ws =>
      cases m : modifies c.tx <;> cases h : s.newV <;> simp [finalize,Good,old,m,h]
    | nil =>
      cases newV : s.newV with
      | nil =>
        cases m : modifies c.tx
        · simp [finalize,Good,old,newV,m,nonprivileged m]
        simp [finalize,Good,old,newV,m,cleared_iff]
      | cons u us =>
        cases us
        · simpa [finalize,Good,old,newV] using (current (s := s) (c := c) (b := u) (some v))
        cases m : modifies c.tx <;> simp [finalize,Good,old,newV,m]

theorem check_iff : check c rc rs = true ↔ Valid c rc rs := by
  by_cases eq : rc = 0
  · simp [check,Valid,eq,successful]
  simp [check,Valid,finalize,eq]

theorem failed (h : rc ≠ 0) : check c rc rs = true :=
  check_iff.mpr fun eq => (h eq).elim

theorem sizes (go : Good c s) (on : enforce c = true) :
    s.oldV.length ≤ 1 ∧ s.newV.length ≤ 1 := by
  unfold Good at go
  split at go <;> simp_all

theorem required (go : Good c s) (on : enforce c = true)
    (force : must c.tx = true) : s.oldV ≠ [] ∨ s.newV ≠ [] := by
  by_cases no : s.oldV = []
  · right; intro nil
    simp [Good,no,nil,on,force] at go
  exact .inl no

theorem deletion (go : Good c s) (on : enforce c = true) (tx : c.tx = 67) :
    ∃ a q, s.oldV = [a] ∧ s.newV = [] ∧ find s.oldS a.share = some q ∧ Cleared a q := by
  unfold Good at go
  split at go
  · have no := go on; rw [tx] at no; contradiction
  · obtain ⟨_,q,m,zero⟩ := can_remove go on
    exact ⟨_,q,by assumption,by assumption,m,zero⟩
  · exact ((permitted (go on)).2 tx).elim
  · exact ((permitted (go on)).2 tx).elim
  simp [on] at go

theorem creation (go : Good c s) (on : enforce c = true) (tx : c.tx = 65) :
    ∃ v q, s.oldV = [] ∧ s.newV = [v] ∧ lookup c s v = some q ∧
      Sound c v q ∧ Created c v q := by
  unfold Good at go
  split at go
  · have no := go on; rw [tx] at no; contradiction
  · have no := (can_remove go on).1; omega
  · obtain ⟨q,hit,sound,_,init⟩ := go on
    exact ⟨_,q,by assumption,by assumption,hit,sound,init⟩
  · obtain ⟨_,_,_,_,act⟩ := go on
    have no := restricted act
    omega
  simp [on] at go

def Changed (c : Context) (s : Scan) (a b : Vault) (q : Shares) :=
  s.oldV = [a] ∧ s.newV = [b] ∧ lookup c s b = some q ∧
    Sound c b q ∧ Permitted c a b ∧ Action c s a b q

theorem modification (go : Good c s) (on : enforce c = true) (force : must c.tx = true)
    (notCreate : c.tx ≠ 65) (notDelete : c.tx ≠ 67) : ∃ a b q, Changed c s a b q := by
  unfold Good at go
  split at go
  · simp [force,on] at go
  · exact (notDelete (can_remove go on).1).elim
  · obtain ⟨_,_,_,tx,_⟩ := go on; contradiction
  · obtain ⟨q,hit,sound,perm,act⟩ := go on
    exact ⟨_,_,q,by assumption,by assumption,hit,sound,perm,act⟩
  simp [on] at go

theorem live_balance (go : Good c s) (on : enforce c = true) (mem : b ∈ s.newV) :
    ∃ q, lookup c s b = some q ∧ Sound c b q := by
  unfold Good at go
  split at go <;> simp_all
  all_goals obtain ⟨q,hit,p,_⟩ := go; exact ⟨q,hit,p⟩

theorem moved_only (go : Good c s) (on : enforce c = true)
    (nonempty : s.oldV ≠ [] ∨ s.newV ≠ []) : modifies c.tx = true := by
  unfold Good at go
  split at go
  · simp_all
  · rw [(can_remove go on).1]; decide
  · exact (permitted (go on)).1
  · exact (permitted (go on)).1
  simp [on] at go

end XRPL.InvariantVault
