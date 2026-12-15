import NFTPage

/-! NFTokenCountTracking. The four C++ totals are unsigned 32-bit words.
    The mathematical criteria first compare residues, then separately
    identify sufficient conditions for interpreting the unbounded sums. -/
namespace XRPL.NFTCounts
open NFTPage (Row Counters erased)
open InvariantCleanup (source target)

abbrev U32 := BitVec 32
abbrev modulus : Nat := 2^32

inductive Metric where
  | mint | burn
  deriving DecidableEq

inductive Stage where
  | prior | terminal
  deriving DecidableEq

def field (c : Counters) : Metric → U32
  | .mint => c.minted.getD 0
  | .burn => c.burned.getD 0

def cell (x : Row) : Stage → Metric → U32
  | .prior, m => if source x.2.1 == some 97 then field x.2.2.oldCounts m else 0
  | .terminal, m => if target x.2.1 == 97 then field x.2.2.newCounts m else 0

structure Totals where
  beforeMint : U32 := 0
  beforeBurn : U32 := 0
  afterMint : U32 := 0
  afterBurn : U32 := 0

def get (s : Totals) : Stage → Metric → U32
  | .prior, .mint => s.beforeMint
  | .prior, .burn => s.beforeBurn
  | .terminal, .mint => s.afterMint
  | .terminal, .burn => s.afterBurn

def visit (s : Totals) (x : Row) : Totals :=
  ⟨s.beforeMint + cell x .prior .mint, s.beforeBurn + cell x .prior .burn,
   s.afterMint + cell x .terminal .mint, s.afterBurn + cell x .terminal .burn⟩

def privileged (tx : Nat) := tx == 25 || tx == 26

def finalize (tx : Nat) (rc : Int) (s : Totals) : Bool :=
  if !privileged tx then
    if s.beforeMint != s.afterMint then false
    else if s.beforeBurn != s.afterBurn then false
    else true
  else if tx == 25 then
    if rc == 0 && decide (s.beforeMint ≥ s.afterMint) then false
    else if rc != 0 && s.beforeMint != s.afterMint then false
    else if s.beforeBurn != s.afterBurn then false
    else true
  else if tx == 26 then
    if rc == 0 && decide (s.beforeBurn ≥ s.afterBurn) then false
    else if rc != 0 && s.beforeBurn != s.afterBurn then false
    else if s.beforeMint != s.afterMint then false
    else true
  else true

def check (tx : Nat) (rc : Int) (rows : List Row) :=
  finalize tx rc (rows.foldl visit {})

def raw (d : Stage) (m : Metric) : List Row → Nat
  | [] => 0
  | x :: xs => (cell x d m).toNat + raw d m xs

def total (d : Stage) (m : Metric) (xs : List Row) := raw d m xs % modulus

def code : Metric → Nat | .mint => 25 | .burn => 26

def Rule (tx : Nat) (rc : Int) (m : Metric) (before after : Nat) : Prop :=
  if tx = code m ∧ rc = 0 then before < after else before = after

def Valid (tx : Nat) (rc : Int) (xs : List Row) : Prop :=
  ∀ m, Rule tx rc m (total .prior m xs) (total .terminal m xs)

def NoWrap (xs : List Row) : Prop := ∀ d m, raw d m xs < modulus

variable {tx : Nat} {rc : Int} {x : Row} {xs ys : List Row}
  {m : Metric} {d : Stage} {s : Totals}

theorem missing (m : Metric) : field {} m = 0 := by cases m <;> rfl

theorem read_before (h : source x.2.1 = some 97) :
    cell x .prior m = field x.2.2.oldCounts m := by simp [cell,h]

theorem read_terminal (h : target x.2.1 = 97) :
    cell x .terminal m = field x.2.2.newCounts m := by simp [cell,h]

theorem no_prior (h : source x.2.1 ≠ some 97) : cell x .prior m = 0 := by simp [cell,h]

theorem no_terminal (h : target x.2.1 ≠ 97) : cell x .terminal m = 0 := by simp [cell,h]

theorem increment (s : Totals) (x : Row) (d : Stage) (m : Metric) :
    get (visit s x) d m = get s d m + cell x d m := by
  cases d <;> cases m <;> rfl

theorem running (xs : List Row) (d : Stage) (m : Metric) (s : Totals) :
    (get (xs.foldl visit s) d m).toNat =
      ((get s d m).toNat + raw d m xs) % modulus := by
  induction xs generalizing s with
  | nil =>
    simp only [List.foldl_nil,raw,Nat.add_zero,Nat.mod_eq_of_lt (get s d m).isLt]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,increment,BitVec.toNat_add,raw,Nat.mod_add_mod,Nat.add_assoc]

theorem projection (xs : List Row) (d : Stage) (m : Metric) :
    (get (xs.foldl visit {}) d m).toNat = total d m xs := by
  have empty : (get {} d m).toNat = 0 := by cases d <;> cases m <;> rfl
  rw [running,empty,Nat.zero_add]
  rfl

theorem to_nat {u v : U32} : u = v ↔ u.toNat = v.toNat :=
  ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem privileged_iff : privileged tx = true ↔ tx = 25 ∨ tx = 26 := by
  simp [privileged]

theorem final_iff :
    finalize tx rc s = true ↔ ∀ j,
      Rule tx rc j (get s .prior j).toNat (get s .terminal j).toNat := by
  have each {P : Metric → Prop} : (∀ j, P j) ↔ P .mint ∧ P .burn := by
    exact ⟨fun h => ⟨h _,h _⟩,fun h j => by cases j; exact h.1; exact h.2⟩
  rw [each]
  by_cases mint : tx = 25
  · subst tx
    by_cases ok : rc = 0 <;>
      simp [finalize,privileged,Rule,code,ok,get,BitVec.le_def,to_nat]
  by_cases burn : tx = 26
  · subst tx
    by_cases ok : rc = 0 <;>
      simp [finalize,privileged,Rule,code,ok,get,BitVec.le_def,to_nat,and_comm]
  simp [finalize,privileged,Rule,code,mint,burn,get,to_nat]

theorem check_iff : check tx rc xs = true ↔ Valid tx rc xs := by
  simp only [check,final_iff,projection,Valid]

theorem no_wrap_iff (bound : NoWrap xs) :
    check tx rc xs = true ↔ ∀ j, Rule tx rc j (raw .prior j xs) (raw .terminal j xs) := by
  simp only [check_iff,Valid,total,Nat.mod_eq_of_lt (bound _ _)]

theorem raw_append (d : Stage) (m : Metric) (xs ys : List Row) :
    raw d m (xs ++ ys) = raw d m xs + raw d m ys := by
  induction xs with
  | nil => simp [raw]
  | cons x xs ih => simp [raw,ih,Nat.add_assoc]

theorem raw_permute (d : Stage) (m : Metric) (perm : xs.Perm ys) :
    raw d m xs = raw d m ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [raw,ih]
  | swap a b l => simp [raw,Nat.add_left_comm]
  | trans _ _ ij jk => exact ij.trans jk

theorem permute (perm : xs.Perm ys) : check tx rc xs = check tx rc ys := by
  rw [Bool.eq_iff_iff]
  simp only [check_iff,Valid,total,raw_permute _ _ perm]

theorem mint_iff :
    check 25 0 xs = true ↔ total .prior .mint xs < total .terminal .mint xs ∧
      total .prior .burn xs = total .terminal .burn xs := by
  rw [check_iff]
  constructor
  · intro h; exact ⟨h .mint,h .burn⟩
  · intro h j; cases j; exact h.1; exact h.2

theorem burn_iff :
    check 26 0 xs = true ↔ total .prior .mint xs = total .terminal .mint xs ∧
      total .prior .burn xs < total .terminal .burn xs := by
  rw [check_iff]
  constructor
  · intro h; exact ⟨h .mint,h .burn⟩
  · intro h j; cases j; exact h.1; exact h.2

theorem unchanged_iff (other : rc ≠ 0 ∨ (tx ≠ 25 ∧ tx ≠ 26)) :
    check tx rc xs = true ↔ ∀ j, total .prior j xs = total .terminal j xs := by
  rw [check_iff]
  unfold Valid
  apply forall_congr'
  intro j
  have no : ¬(tx = code j ∧ rc = 0) := by cases j <;> simp [code] <;> omega
  simp [Rule,no]

theorem raw_increase (h : check (code m) 0 xs = true) (fit : raw .prior m xs < modulus) :
    raw .prior m xs < raw .terminal m xs := by
  have lt := check_iff.mp h m
  rw [Rule,if_pos ⟨rfl,rfl⟩,total,total,Nat.mod_eq_of_lt fit] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.mod_le _ _)

theorem cell_increase (h : raw .prior m xs < raw .terminal m xs) :
    ∃ y ∈ xs, (cell y .prior m).toNat < (cell y .terminal m).toNat := by
  induction xs with
  | nil => simp [raw] at h
  | cons y ys ih =>
    rw [raw,raw] at h
    by_cases inc : (cell y .prior m).toNat < (cell y .terminal m).toNat
    · exact ⟨y,by simp,inc⟩
    obtain ⟨a,mem,lt⟩ := ih (by omega)
    exact ⟨a,List.mem_cons_of_mem _ mem,lt⟩

theorem increased_account (h : check (code m) 0 xs = true) (fit : raw .prior m xs < modulus) :
    ∃ y ∈ xs, target y.2.1 = 97 ∧
      (cell y .prior m).toNat < (field y.2.2.newCounts m).toNat := by
  obtain ⟨y,mem,lt⟩ := cell_increase (raw_increase h fit)
  by_cases tag : target y.2.1 = 97
  · rw [read_terminal tag] at lt; exact ⟨y,mem,tag,lt⟩
  · simp [no_terminal tag] at lt

theorem raw_equal (same : ∀ y ∈ xs, cell y .prior m = cell y .terminal m) :
    raw .prior m xs = raw .terminal m xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [raw,raw,same y (by simp),ih (by intro a ma; exact same a (by simp [ma]))]

theorem changed_even_modulo (h : check (code m) 0 xs = true) :
    ∃ y ∈ xs, cell y .prior m ≠ cell y .terminal m := by
  have lt := check_iff.mp h m
  rw [Rule,if_pos ⟨rfl,rfl⟩,total,total] at lt
  apply Classical.byContradiction
  intro no
  have same : ∀ y ∈ xs, cell y .prior m = cell y .terminal m := by
    intro y mem
    exact Classical.byContradiction fun diff => no ⟨y,mem,diff⟩
  rw [raw_equal same] at lt
  exact Nat.lt_irrefl _ lt

theorem positive_terminal (h : check (code m) 0 xs = true) :
    ∃ y ∈ xs, target y.2.1 = 97 ∧ 0 < (field y.2.2.newCounts m).toNat := by
  have lt := check_iff.mp h m
  rw [Rule,if_pos ⟨rfl,rfl⟩,total,total] at lt
  have pos : 0 < raw .terminal m xs :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le lt (Nat.mod_le _ _))
  clear lt h
  induction xs with
  | nil => simp [raw] at pos
  | cons y ys ih =>
    rw [raw] at pos
    by_cases hy : 0 < (cell y .terminal m).toNat
    · by_cases tag : target y.2.1 = 97
      · rw [read_terminal tag] at hy
        exact ⟨y,by simp,tag,hy⟩
      · simp [no_terminal tag] at hy
    obtain ⟨z,mz,hz⟩ := ih (by omega)
    exact ⟨z,List.mem_cons_of_mem _ mz,hz⟩

theorem neutral_same_word {u v : U32} {n : Nat}
    (eq : (n + u.toNat) % modulus = (n + v.toNat) % modulus) : u = v := by
  have := u.isLt
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  unfold modulus at eq
  omega

/-- If a metric has only one potentially changing row, a protected total
    forces equality of that row's two words even when the totals wrap. -/
theorem isolated_unchanged (h : check tx rc (xs ++ x :: ys) = true)
    (other : ¬(tx = code m ∧ rc = 0))
    (left : ∀ y ∈ xs, cell y .prior m = cell y .terminal m)
    (right : ∀ y ∈ ys, cell y .prior m = cell y .terminal m) :
    cell x .prior m = cell x .terminal m := by
  have eq := check_iff.mp h m
  rw [Rule,if_neg other,total,total,raw_append,raw_append,raw,raw,raw_equal left,raw_equal right,
    Nat.add_comm (cell x .prior m).toNat,Nat.add_comm (cell x .terminal m).toNat,
    ← Nat.add_assoc,← Nat.add_assoc] at eq
  exact neutral_same_word eq

theorem pointwise_unchanged (h : check tx rc xs = true) (other : ¬(tx = code m ∧ rc = 0))
    (fit : NoWrap xs)
    (mono : ∀ y ∈ xs, (cell y .prior m).toNat ≤ (cell y .terminal m).toNat) :
    ∀ y ∈ xs, cell y .prior m = cell y .terminal m := by
  have eq := (no_wrap_iff fit).mp h m
  rw [Rule,if_neg other] at eq
  clear fit h
  have nondec (zs : List Row)
      (le : ∀ y ∈ zs, (cell y .prior m).toNat ≤ (cell y .terminal m).toNat) :
      raw .prior m zs ≤ raw .terminal m zs := by
    induction zs with
    | nil => exact Nat.le_refl _
    | cons z zs ih =>
      rw [raw,raw]
      exact Nat.add_le_add (le _ (by simp)) (ih fun w mw => le w (List.mem_cons_of_mem _ mw))
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have first := mono z (by simp)
    have tail : ∀ y ∈ zs, (cell y .prior m).toNat ≤ (cell y .terminal m).toNat :=
      fun y my => mono y (List.mem_cons_of_mem _ my)
    have rest := nondec zs tail
    rw [raw,raw] at eq
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · exact BitVec.eq_of_toNat_eq (by omega)
    · exact ih tail (by omega) y mem

def discard (m : Metric) : List Row → Nat
  | [] => 0
  | x :: xs => (if erased x then (cell x .terminal m).toNat else 0) + discard m xs

def surviving (m : Metric) : List Row → Nat
  | [] => 0
  | x :: xs => (if erased x then 0 else (cell x .terminal m).toNat) + surviving m xs

theorem deletion_projection (xs : List Row) (m : Metric) :
    surviving m xs + discard m xs = raw .terminal m xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [surviving,discard,raw]
    split <;> omega

theorem retained_total (h : check tx rc xs = true) (fit : NoWrap xs)
    (other : ¬(tx = code m ∧ rc = 0)) :
    surviving m xs + discard m xs = raw .prior m xs := by
  have eq := (no_wrap_iff fit).mp h m
  rw [Rule,if_neg other] at eq
  exact (deletion_projection xs m).trans eq.symm

end XRPL.NFTCounts
