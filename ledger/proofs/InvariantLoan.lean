import LoanValues

/-! The protocol ValidLoan finalizer. Callback classification precedes rule
    selection. All per-entry observations are read from the same keyed pair. -/
namespace XRPL.InvariantLoan
open LoanSchedule
open LoanValues (Numbers Asset Sound Margin Reduced debt settled signs interestOK balanceStep)
open InvariantCleanup (Event source target)
open Activation (Rules)
open FieldPolicy (v11 defaulted)
open AmountWalk (Tree)
open FixedTable (sfLoanBrokerID sfVaultID)

structure Vault where
  tree : Tree := {}
  asset : Asset := .xrp

structure Fields where
  numbers : Numbers := {}
  broker : Index → Option Tree := fun _ => none
  vault : Index → Option Vault := fun _ => none

abbrev Row := SHAMap.Key × Event × (FieldPolicy.Fields × Fields)

def shared (x : Row) : FieldPolicy.Row := (x.1,x.2.1,x.2.2.1)
def before (x : Row) := x.2.2.1.old
def after (x : Row) := x.2.2.1.new
def extra (x : Row) := x.2.2.2
def numbers (x : Row) := (extra x).numbers
def prior (x : Row) := x.2.1.edit.before.isSome
def deleted (x : Row) := x.2.1.edit.deleted

def retained (x : Row) := !deleted x && target x.2.1 == 137
def removed (x : Row) := deleted x && source x.2.1 == some 137

def Retained (x : Row) := deleted x = false ∧ target x.2.1 = 137
def Removed (x : Row) := deleted x = true ∧ source x.2.1 = some 137
def Examined (r : Rules) (x : Row) := Retained x ∨ v11 r = false ∧ Removed x

def resolve (x : Row) : Option Vault := do
  let broker ← (extra x).broker (index (after x) sfLoanBrokerID)
  (extra x).vault (index broker sfVaultID)

def Resolved (x : Row) (v : Vault) : Prop :=
  ∃ broker, (extra x).broker (index (after x) sfLoanBrokerID) = some broker ∧
    (extra x).vault (index broker sfVaultID) = some v

def within (rc : Int) (x : Row) :=
  if !prior x && rc == 0 then
    match resolve x with
    | none => true
    | some v => if closed v.tree then inTime (after x) v.tree else true
  else true

def overOK (r : Rules) (x : Row) :=
  if !v11 r && prior x then overpayment (before x) == overpayment (after x) else true

def permitted (tx : Nat) (x : Row) :=
  if !prior x && tx != 80 then false
  else if remaining (after x) == 0 && due (after x) != 0 then false
  else if prior x then
    if impaired (before x) != impaired (after x) && tx != 82 && tx != 84 then false
    else if defaulted (before x) != defaulted (after x) && tx != 82 then false
    else true
  else true

def funded (x : Row) :=
  match resolve x with
  | none => false
  | some v => interestOK (numbers x) (after x) v.asset

def pay (tx : Nat) (rc : Int) (x : Row) :=
  if rc == 0 && tx == 84 && prior x && remaining (after x) != 0 then
    balanceStep (debt (numbers x) (before x)) (debt (numbers x) (after x)) &&
    decide (remaining (after x) < remaining (before x)) &&
    advances (due (before x)) (due (after x)) (interval (after x))
  else true

def entry (r : Rules) (tx : Nat) (rc : Int) (x : Row) :=
  within rc x && settled (numbers x) (after x) && overOK r x &&
  signs (numbers x) (after x) &&
  (if v11 r then permitted tx x && funded x && pay tx rc x else true)

structure Buckets where
  loans : List Row := []
  erased : List Row := []

def visit (s : Buckets) (x : Row) : Buckets :=
  if deleted x then
    if source x.2.1 == some 137 then {s with erased := s.erased ++ [x]} else s
  else if target x.2.1 == 137 then {s with loans := s.loans ++ [x]} else s

def selected (r : Rules) (s : Buckets) :=
  if v11 r then s.loans else s.loans ++ s.erased

def finalize (r : Rules) (tx : Nat) (rc : Int) (s : Buckets) :=
  (selected r s).all (entry r tx rc) &&
    !(v11 r && tx != 81 && !s.erased.isEmpty)

def check (r : Rules) (tx : Nat) (rc : Int) (rs : List Row) : Bool :=
  finalize r tx rc (rs.foldl visit {})

def Window (rc : Int) (x : Row) : Prop :=
  prior x = false → rc = 0 → ∀ v, Resolved x v → closed v.tree = true →
    maturity (after x) + 60 ≤ (redemption v.tree).toNat

structure Permission (tx : Nat) (x : Row) : Prop where
  creation : prior x = false → tx = 80
  finalDue : remaining (after x) = 0 → due (after x) = 0
  impairment : prior x = true → impaired (before x) ≠ impaired (after x) → tx = 82 ∨ tx = 84
  defaultChange : prior x = true → defaulted (before x) ≠ defaulted (after x) → tx = 82

structure Payment (x : Row) : Prop where
  money : Reduced (debt (numbers x) (before x)) (debt (numbers x) (after x))
  fewer : (remaining (after x)).toNat < (remaining (before x)).toNat
  schedule : Progress (due (before x)) (due (after x)) (interval (after x))

def NonFinal (tx : Nat) (rc : Int) (x : Row) : Prop :=
  rc = 0 ∧ tx = 84 ∧ prior x = true ∧ remaining (after x) ≠ 0

structure Strict (tx : Nat) (rc : Int) (x : Row) : Prop where
  rules : Permission tx x
  lender : ∃ v, Resolved x v ∧ Margin (numbers x) (after x) v.asset
  progress : NonFinal tx rc x → Payment x

structure EntryOK (r : Rules) (tx : Nat) (rc : Int) (x : Row) : Prop where
  window : Window rc x
  amounts : Sound (numbers x) (after x)
  legacy : v11 r = false → prior x = true → overpayment (before x) = overpayment (after x)
  strict : v11 r = true → Strict tx rc x

def Good (r : Rules) (tx : Nat) (rc : Int) (x : Row) : Prop :=
  (Examined r x → EntryOK r tx rc x) ∧ (v11 r = true → Removed x → tx = 81)

variable {r : Rules} {tx : Nat} {rc : Int} {x : Row} {rs ss : List Row} {v : Vault}

theorem prior_iff : prior x = true ↔ x.2.1.edit.before ≠ none := by
  unfold prior
  cases x.2.1.edit.before <;> simp

theorem retained_iff : retained x = true ↔ Retained x := by simp [retained,Retained]

theorem removed_iff : removed x = true ↔ Removed x := by simp [removed,Removed]

theorem prior_removed (h : Removed x) : prior x = true := by
  have present := h.2
  unfold source at present
  cases e : x.2.1.edit.before <;> simp [e,prior] at present ⊢

theorem disjoint (h : Removed x) : ¬Retained x := fun live => by
  have wrong := h.1.symm.trans live.1
  cases wrong

theorem resolve_iff : resolve x = some v ↔ Resolved x v := by
  unfold resolve Resolved
  cases h : (extra x).broker (index (after x) sfLoanBrokerID) <;> simp [h]

theorem unique_vault {w : Vault} (a : Resolved x v) (b : Resolved x w) : v = w :=
  Option.some.inj ((resolve_iff.mpr a).symm.trans (resolve_iff.mpr b))

theorem within_iff : within rc x = true ↔ Window rc x := by
  unfold within Window
  simp only [← resolve_iff]
  cases prior x <;> by_cases ok : rc = 0 <;> cases resolve x <;> simp [ok,timing]
  rename_i v
  cases closed v.tree <;> simp

theorem over_iff : overOK r x = true ↔
    (v11 r = false → prior x = true → overpayment (before x) = overpayment (after x)) := by
  cases h : v11 r <;> cases p : prior x <;> simp [overOK,h,p]

theorem permission_iff : permitted tx x = true ↔ Permission tx x := by
  have shape : Permission tx x ↔
      (prior x = false → tx = 80) ∧
      (remaining (after x) = 0 → due (after x) = 0) ∧
      (prior x = true → impaired (before x) ≠ impaired (after x) → tx = 82 ∨ tx = 84) ∧
      (prior x = true → defaulted (before x) ≠ defaulted (after x) → tx = 82) :=
    ⟨fun h => ⟨h.creation,h.finalDue,h.impairment,h.defaultChange⟩,
     fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩
  rw [shape]
  have comp (a b : Prop) : (a → b) ↔ ¬a ∨ b := by
    by_cases h : a <;> simp [h]
  cases p : prior x <;> simp [permitted,p,and_assoc,comp]

theorem funded_iff : funded x = true ↔
    ∃ v, Resolved x v ∧ Margin (numbers x) (after x) v.asset := by
  unfold funded
  simp only [← resolve_iff]
  cases resolve x <;> simp [LoanValues.interest_iff]

theorem pay_iff : pay tx rc x = true ↔ (NonFinal tx rc x → Payment x) := by
  have condition :
      (rc == 0 && tx == 84 && prior x && remaining (after x) != 0) = true ↔
        NonFinal tx rc x := by simp [NonFinal,and_assoc]
  unfold pay
  split
  · rename_i h
    rw [imp_iff_right (condition.mp h)]
    simp only [Bool.and_eq_true,LoanValues.balance_iff,decide_eq_true_eq,
      BitVec.lt_def,advances_iff]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun z => ⟨⟨z.money,z.fewer⟩,z.schedule⟩⟩
  · rename_i h
    simp [mt condition.mpr h]

theorem entry_iff : entry r tx rc x = true ↔ EntryOK r tx rc x := by
  have extraCheck :
      (if v11 r then permitted tx x && funded x && pay tx rc x else true) = true ↔
        (v11 r = true → Strict tx rc x) := by
    cases v11 r
    · simp
    · simp only [if_true,Bool.and_eq_true,permission_iff,funded_iff,pay_iff,true_implies]
      exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun h => ⟨⟨h.rules,h.lender⟩,h.progress⟩⟩
  rw [entry,Bool.and_eq_true,extraCheck]
  simp only [Bool.and_eq_true,within_iff,over_iff]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨a,LoanValues.sound_iff.mp ⟨b,d⟩,c,e⟩
  · intro h
    have signsOK := LoanValues.sound_iff.mpr h.amounts
    exact ⟨⟨⟨⟨h.window,signsOK.1⟩,h.legacy⟩,signsOK.2⟩,h.strict⟩

theorem classified (rows : List Row) (s : Buckets) :
    rows.foldl visit s =
      ⟨s.loans ++ rows.filter retained,s.erased ++ rows.filter removed⟩ := by
  induction rows generalizing s with
  | nil => simp
  | cons a rs ih =>
    rw [List.foldl_cons,ih]
    cases h : deleted a
    · by_cases t : target a.2.1 = 137
      · simp [retained,removed,visit,h,t]
      · have ne : (target a.2.1 == 137) = false := by simpa using t
        simp [retained,removed,visit,h,ne]
    · by_cases t : source a.2.1 = some 137
      · simp [retained,removed,visit,h,t]
      · have ne : (source a.2.1 == some 137) = false := by simpa using t
        simp [retained,removed,visit,h,ne]

theorem selection (r : Rules) (rows : List Row) :
    selected r (rows.foldl visit {}) =
      rows.filter retained ++ (if v11 r then [] else rows.filter removed) := by
  cases h : v11 r <;> simp [selected,h,classified]

theorem selected_iff :
    x ∈ selected r (rs.foldl visit {}) ↔ x ∈ rs ∧ Examined r x := by
  rw [selection]
  cases h : v11 r <;>
    simp [Examined,h,retained_iff,removed_iff,or_and_right,and_or_left]

theorem deletion_iff :
    (!(v11 r && tx != 81 && !(rs.foldl visit ({} : Buckets)).erased.isEmpty)) = true ↔
      ∀ y ∈ rs, v11 r = true → Removed y → tx = 81 := by
  have empty : rs.filter removed = [] ↔ ∀ y ∈ rs, ¬Removed y := by
    simp [List.filter_eq_nil_iff,removed_iff]
  cases en : v11 r <;> by_cases eq : tx = 81 <;> simp [classified,en,eq,empty]

theorem check_iff :
    check r tx rc rs = true ↔ ∀ y ∈ rs, Good r tx rc y := by
  rw [check,finalize,Bool.and_eq_true,deletion_iff,List.all_eq_true]
  constructor
  · rintro ⟨entries,del⟩ y mem
    exact ⟨fun tag => entry_iff.mp (entries y (selected_iff.mpr ⟨mem,tag⟩)),del y mem⟩
  · intro h
    refine ⟨?_,fun y mem => (h y mem).2⟩
    intro y m
    obtain ⟨mem,tag⟩ := selected_iff.mp m
    exact entry_iff.mpr ((h y mem).1 tag)

theorem append_iff :
    check r tx rc (rs ++ ss) = true ↔ check r tx rc rs = true ∧ check r tx rc ss = true := by
  simp only [check_iff,List.mem_append,or_imp,forall_and]

theorem permute (perm : rs.Perm ss) : check r tx rc rs = check r tx rc ss := by
  rw [Bool.eq_iff_iff]
  simp only [check_iff,perm.mem_iff]

theorem no_loan (skip : ∀ y ∈ rs, target y.2.1 ≠ 137 ∧ source y.2.1 ≠ some 137) :
    check r tx rc rs = true := by
  refine check_iff.mpr ?_
  intro y mem
  obtain ⟨a,b⟩ := skip y mem
  simp [Good,Examined,Retained,Removed,a,b]

theorem examined_entry (h : check r tx rc rs = true) (mem : x ∈ rs) (live : Retained x) :
    EntryOK r tx rc x :=
  (check_iff.mp h x mem).1 (Or.inl live)

theorem strict_entry (h : check r tx rc rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (live : Retained x) : Strict tx rc x :=
  (examined_entry h mem live).strict en

theorem erased_modern (en : v11 r = true) (del : Removed x) :
    Good r tx rc x ↔ tx = 81 := by
  have no := disjoint del
  simp [Good,Examined,en,no,del]

theorem erased_legacy (en : v11 r = false) (del : Removed x) :
    Good r tx rc x ↔ EntryOK r tx rc x := by
  simp [Good,Examined,en,del]

theorem delete_only (h : check r tx rc rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (del : Removed x) : tx = 81 :=
  (check_iff.mp h x mem).2 en del

theorem create_only (h : check r tx rc rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (live : Retained x) (fresh : prior x = false) : tx = 80 :=
  (strict_entry h en mem live).rules.creation fresh

theorem separate (h : check r tx rc rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (live : Retained x) (fresh : prior x = false) :
    ∀ y ∈ rs, ¬Removed y := by
  intro y my del
  have denied := (create_only h en mem live fresh).symm.trans (delete_only h en my del)
  cases denied

theorem origination (h : check r tx 0 rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (live : Retained x) (fresh : prior x = false) :
    tx = 80 ∧ ∃ v, Resolved x v ∧ Margin (numbers x) (after x) v.asset ∧
      (closed v.tree = true → maturity (after x) + 60 ≤ (redemption v.tree).toNat) := by
  obtain ⟨v,link,amount⟩ := (strict_entry h en mem live).lender
  exact ⟨create_only h en mem live fresh,v,link,amount,
    (examined_entry h mem live).window fresh rfl v link⟩

theorem paid_iff (h : check r tx rc rs = true) (mem : x ∈ rs) (live : Retained x) :
    remaining (after x) = 0 ↔ LoanValues.Clear (debt (numbers x) (after x)) :=
  (examined_entry h mem live).amounts.paid

theorem successful_pay (h : check r 84 0 rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (live : Retained x) :
    prior x = true ∧
      ((remaining (after x) = 0 ∧ due (after x) = 0 ∧
          LoanValues.Clear (debt (numbers x) (after x))) ∨
       (remaining (after x) ≠ 0 ∧ Payment x)) := by
  have strict := strict_entry h en mem live
  have hp : prior x = true := by
    cases q : prior x with
    | true => rfl
    | false => cases strict.rules.creation q
  refine ⟨hp,?_⟩
  by_cases done : remaining (after x) = 0
  · exact Or.inl ⟨done,strict.rules.finalDue done,(paid_iff h mem live).mp done⟩
  · exact Or.inr ⟨done,strict.progress ⟨rfl,rfl,hp,done⟩⟩

theorem fewer (h : check r 84 0 rs = true) (en : v11 r = true)
    (mem : x ∈ rs) (live : Retained x) (running : remaining (after x) ≠ 0) :
    Payment x := by
  rcases (successful_pay h en mem live).2 with done | ongoing
  · exact False.elim (running done.1)
  · exact ongoing.2

end XRPL.InvariantLoan
