import InvariantAmounts

/-! NoZeroEscrow over the ordered callbacks. A fixed rules snapshot
    governs every step. See InvariantAmounts.md for the field boundary. -/
namespace XRPL.InvariantEscrow
open Accounting (Entry cap)
open InvariantCleanup (source target)
open InvariantAmounts
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_1_3)

/-- A projected XRP escrow already carries its amount. For an escrow
    with no XRP contribution use the corresponding non-native field. -/
def amount (entry : Entry) (extra : Token) : Amount :=
  match entry with
  | .escrow (some n) => .xrp n
  | _ => .token extra

def oldAmount (v : Row) := amount (v.1.edit.before.getD .other) v.2.oldToken
def newAmount (v : Row) := amount v.1.edit.after v.2.newToken

def bad : Amount → Bool
  | .xrp n => decide (n ≤ 0) || decide (n ≥ cap)
  | .token (.iou c b m e) => decide (sign (.iou c b m e) ≤ 0) || (c == badCurrency)
  | .token (.mpt b m) =>
    if sign (.mpt b m) ≤ 0 then true else decide (mptValue b m > (maximum : Int))

def Positive : Amount → Prop
  | .xrp n => 0 < n ∧ n < cap
  | .token (.iou c b m _) => b = false ∧ 0 < m.toNat ∧ c ≠ badCurrency
  | .token (.mpt b m) => b = false ∧ 0 < m.toNat ∧ m.toNat ≤ maximum

def escrowVisit (prev : Bool) (v : Row) : Bool :=
  let pre := if source v.1 == some 117 then prev || bad (oldAmount v) else prev
  if target v.1 == 117 then pre || bad (newAmount v) else pre

def issuance (fixed prev : Bool) (f : Fields) : Bool :=
  let checked := prev || checkAmount f.outstanding
  match f.locked with
  | none => checked
  | some n =>
    let tested := checked || checkAmount n
    let below := decide (f.outstanding.toNat < n.toNat)
    if fixed then tested || below else below

def holding (prev : Bool) (f : Fields) : Bool :=
  let checked := prev || checkAmount (f.mptAmount.getD 0)
  match f.locked with
  | none => checked
  | some n => checked || checkAmount n

def visit (fixed prev : Bool) (v : Row) : Bool :=
  let escrow := escrowVisit prev v
  let issued := if target v.1 == 126 then issuance fixed escrow v.2 else escrow
  if target v.1 == 127 then holding issued v.2 else issued

def run (fixed : Bool) (rs : List Row) : Bool :=
  !(rs.foldl (visit fixed) false)

def check (r : Rules) (rs : List Row) : Bool :=
  run (enabled r fixCleanup3_1_3.id) rs

def current (r : Option Rules) (rs : List Row) : Bool :=
  match r with
  | none => run true rs
  | some rules => check rules rs

def Escrows (v : Row) : Prop :=
  (source v.1 = some 117 → Positive (oldAmount v)) ∧
  (target v.1 = 117 → Positive (newAmount v))

def Issuance (f : Fields) : Prop :=
  f.outstanding.toNat ≤ maximum ∧
  ∀ n ∈ f.locked, n.toNat ≤ maximum ∧ n.toNat ≤ f.outstanding.toNat

def Holding (f : Fields) : Prop :=
  (∀ n ∈ f.mptAmount, n.toNat ≤ maximum) ∧
  (∀ n ∈ f.locked, n.toNat ≤ maximum)

def Good (v : Row) : Prop :=
  Escrows v ∧ (target v.1 = 126 → Issuance v.2) ∧ (target v.1 = 127 → Holding v.2)

/-- The only branch that uses assignment in pre-fix mode. -/
def assignment (v : Row) : Option Word :=
  if target v.1 == 126 then v.2.locked else none

def Stable (rs : List Row) : Prop := ∀ v ∈ rs, assignment v = none

def Legacy (rs : List Row) : Prop :=
  (Stable rs ∧ ∀ v ∈ rs, Good v) ∨
  ∃ pre v tail n, rs = pre ++ v :: tail ∧ assignment v = some n ∧
    n.toNat ≤ v.2.outstanding.toNat ∧ Stable tail ∧ ∀ w ∈ tail, Good w

variable {rs xs ys : List Row} {r : Rules} {v : Row} {n : Word}

theorem positive_iff (a : Amount) : bad a = false ↔ Positive a := by
  cases a with
  | xrp n =>
    simp [bad,Positive]
  | token t =>
    have eq := (sign_iff t).2
    have pos := InvariantAmounts.positive_iff t
    cases t with
    | iou c b m e =>
      simp only [bad,Positive,Bool.or_eq_false_iff,decide_eq_false_iff_not,Int.not_le,eq,pos,
        beq_eq_false_iff_ne,and_assoc]
    | mpt b m =>
      have bound := (mpt_in_range b m).2
      have room := mpt_bound m
      simp [bad,Positive,room,Int.not_le,eq,pos]
      exact fun _ _ => bound

theorem escrow_qualified (a : Amount) (positive : Positive a) : 0 < signed a := by
  cases a with
  | xrp n => exact positive.1
  | token t =>
    apply (InvariantAmounts.positive_iff t).mpr
    cases t <;> exact ⟨positive.1,positive.2.1⟩

theorem mpt_qualified (b : Bool) (m : BitVec 63) :
    Positive (.token (.mpt b m)) ↔
      CommonFlight.amountOK (.mpt b 0 m.toNat) = true ∧ 0 < m.toNat := by
  rw [CommonFlight.amount_iff]
  have := m.isLt
  simp only [Positive, mpt_bound, this]
  simp

theorem xrp_qualified {z : Int} (positive : Positive (.xrp z)) :
    CommonFlight.amountOK (.xrp z) = true ∧ NativeWire.fitsXRP z := by
  rw [CommonFlight.amount_iff]
  unfold Positive cap at positive
  unfold NativeWire.fitsXRP
  omega

theorem escrow_step (prev : Bool) (v : Row) :
    escrowVisit prev v = false ↔ prev = false ∧ Escrows v := by
  by_cases old : source v.1 = some 117 <;> by_cases new : target v.1 = 117 <;>
    simp [escrowVisit,Escrows,old,new,positive_iff,and_assoc]

theorem issuance_step (prev : Bool) (f : Fields) :
    issuance true prev f = false ↔ prev = false ∧ Issuance f := by
  cases locked : f.locked <;> simp [issuance,locked,Issuance,checked_iff,and_assoc]

theorem issuance_order (f : Fields) :
    Issuance f ↔ f.outstanding.toNat ≤ maximum ∧
      ∀ n ∈ f.locked, n.toNat ≤ f.outstanding.toNat := by
  constructor
  · exact fun h => ⟨h.1,fun n hn => (h.2 n hn).2⟩
  · exact fun h => ⟨h.1,fun n hn => ⟨Nat.le_trans (h.2 n hn) h.1,h.2 n hn⟩⟩

theorem holding_step (prev : Bool) (f : Fields) :
    holding prev f = false ↔ prev = false ∧ Holding f := by
  cases locked : f.locked <;> cases m : f.mptAmount <;>
    simp [holding,locked,m,Holding,checked_iff,and_assoc]

theorem default_holding (prev : Bool) (f : Fields) :
    holding prev {f with mptAmount := none} = holding prev {f with mptAmount := some 0} := rfl

theorem visit_fixed (prev : Bool) (v : Row) :
    visit true prev v = false ↔ prev = false ∧ Good v := by
  by_cases issue : target v.1 = 126 <;> by_cases token : target v.1 = 127 <;>
    simp [visit,Good,issue,token,holding_step,issuance_step,escrow_step,and_assoc] <;> omega

theorem fold_fixed (prev : Bool) (rs : List Row) :
    rs.foldl (visit true) prev = false ↔ prev = false ∧ ∀ x ∈ rs, Good x := by
  induction rs generalizing prev with
  | nil => simp
  | cons v vs ih => simp [ih,visit_fixed,and_assoc]

theorem run_fixed {rs : List Row} : run true rs = true ↔ ∀ x ∈ rs, Good x := by
  simp [run,fold_fixed]

theorem fixed_iff (on : enabled r fixCleanup3_1_3.id = true) :
    check r rs = true ↔ ∀ x ∈ rs, Good x := by rw [check,on,run_fixed]

theorem no_rules {rs : List Row} : current none rs = true ↔ ∀ x ∈ rs, Good x := run_fixed

theorem assignment_iff : assignment v = some n ↔ target v.1 = 126 ∧ v.2.locked = some n := by
  by_cases old : target v.1 = 126 <;> simp [assignment,old]

theorem assign_visit (hit : assignment v = some n) (prev : Bool) :
    visit false prev v = decide (v.2.outstanding.toNat < n.toNat) := by
  have h := assignment_iff.mp hit
  simp [visit,issuance,h.1,h.2]

theorem no_assignment (hold : assignment v = none) (prev : Bool) :
    visit false prev v = visit true prev v := by
  by_cases tag : target v.1 = 126
  · simp only [assignment,tag,beq_self_eq_true,if_true] at hold
    simp [visit,issuance,tag,hold]
  · simp [visit,tag]

theorem stable_fold (h : Stable rs) (prev : Bool) :
    rs.foldl (visit false) prev = rs.foldl (visit true) prev := by
  induction rs generalizing prev with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldl_cons,no_assignment (h v List.mem_cons_self)]
    exact ih (fun w hw => h w (List.mem_cons_of_mem v hw)) _

theorem stable_iff (h : Stable rs) (fixed : Bool) :
    run fixed rs = true ↔ ∀ x ∈ rs, Good x := by
  cases fixed
  · simp [run,stable_fold h,fold_fixed]
  · exact run_fixed

theorem last_assignment (rs : List Row) :
    Stable rs ∨
    ∃ pre v tail n, rs = pre ++ v :: tail ∧ assignment v = some n ∧ Stable tail := by
  induction rs with
  | nil => exact .inl (by simp [Stable])
  | cons v vs ih =>
    rcases ih with no | ⟨pre,w,tail,n,eq,hit,rest⟩
    · cases a : assignment v with
      | none => exact .inl (by simpa only [Stable,List.forall_mem_cons] using And.intro a no)
      | some n => exact .inr ⟨[],v,vs,n,rfl,a,no⟩
    · exact .inr ⟨v::pre,w,tail,n,by rw [eq,List.cons_append],hit,rest⟩

theorem after_assignment (pre : List Row) (hit : assignment v = some n) (tail : Stable ys)
    (prev : Bool) :
    (pre ++ v :: ys).foldl (visit false) prev = false ↔
      n.toNat ≤ v.2.outstanding.toNat ∧ ∀ x ∈ ys, Good x := by
  rw [List.foldl_append,List.foldl_cons,assign_visit hit,stable_fold tail,fold_fixed,
    decide_eq_false_iff_not,Nat.not_lt]

theorem run_legacy : run false rs = true ↔ Legacy rs := by
  constructor
  · intro pass
    rcases last_assignment rs with stable | ⟨pre,w,tail,m,eq,hit,rest⟩
    · exact .inl ⟨stable,(stable_iff stable false).mp pass⟩
    · rw [eq,run,Bool.not_eq_true',after_assignment pre hit rest] at pass
      exact .inr ⟨pre,w,tail,m,eq,hit,pass.1,rest,pass.2⟩
  · rintro (⟨stable,all⟩ | ⟨pre,w,tail,m,eq,hit,order,rest,all⟩)
    · exact (stable_iff stable false).mpr all
    · rw [eq,run,Bool.not_eq_true',after_assignment pre hit rest]
      exact ⟨order,all⟩

theorem legacy_iff (off : enabled r fixCleanup3_1_3.id = false) :
    check r rs = true ↔ Legacy rs := by rw [check,off,run_legacy]

theorem check_iff (r : Rules) (rs : List Row) :
    check r rs = true ↔
      if enabled r fixCleanup3_1_3.id then ∀ x ∈ rs, Good x else Legacy rs := by
  cases e : enabled r fixCleanup3_1_3.id
  · simpa using (legacy_iff (rs := rs) e)
  · simpa using (fixed_iff (rs := rs) e)

theorem fixed_append (xs ys : List Row) : run true (xs ++ ys) = (run true xs && run true ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [run_fixed,List.forall_mem_append,Bool.and_eq_true]

theorem fixed_perm (p : xs.Perm ys) : run true xs = run true ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [run_fixed,p.mem_iff]

theorem fixed_implies_legacy (pass : run true rs = true) : run false rs = true := by
  have all := run_fixed.mp pass
  rcases last_assignment rs with stable | ⟨pre,w,tail,m,eq,hit,rest⟩
  · exact (stable_iff stable false).mpr all
  subst rs
  rw [run,Bool.not_eq_true',after_assignment pre hit rest]
  have good := all w (List.mem_append_right _ List.mem_cons_self)
  have fields := assignment_iff.mp hit
  exact ⟨((good.2.1 fields.1).2 m fields.2).2,
    fun x mem => all x (List.mem_append_right pre (List.mem_cons_of_mem w mem))⟩

theorem sufficient (all : ∀ x ∈ rs, Good x) (r : Option Rules) : current r rs = true := by
  have active := run_fixed.mpr all
  cases r with
  | none => exact active
  | some rules =>
    simp only [current,check]
    cases enabled rules fixCleanup3_1_3.id
    · exact fixed_implies_legacy active
    · exact active

theorem no_locked_issuance (h : ∀ x ∈ rs, target x.1 = 126 → x.2.locked = none)
    (r : Rules) : check r rs = true ↔ ∀ x ∈ rs, Good x := by
  apply stable_iff
  intro x hx
  by_cases tag : target x.1 = 126 <;> simp [assignment,tag,h x hx]

theorem xrp_before {z : Int} (checked : Good v)
    (entry : v.1.edit.before = some (.escrow (some z))) : 0 < z ∧ z < cap := by
  have test := checked.1.1 (by simp [source,entry,InvariantCleanup.tag])
  simpa [oldAmount,entry,amount,Positive] using test

theorem xrp_after {z : Int} (checked : Good v)
    (entry : v.1.edit.after = .escrow (some z)) : 0 < z ∧ z < cap := by
  have test := checked.1.2 (by simp [target,entry,InvariantCleanup.tag])
  simpa [newAmount,entry,amount,Positive] using test

theorem token_before (checked : Good v)
    (entry : v.1.edit.before = some (.escrow none)) : Positive (.token v.2.oldToken) := by
  have test := checked.1.1 (by simp [source,entry,InvariantCleanup.tag])
  simpa [oldAmount,entry,amount] using test

theorem token_after (checked : Good v)
    (entry : v.1.edit.after = .escrow none) : Positive (.token v.2.newToken) := by
  have test := checked.1.2 (by simp [target,entry,InvariantCleanup.tag])
  simpa [newAmount,entry,amount] using test

theorem signed_exact {w : Word} (good : w.toNat ≤ maximum) :
    w.toInt = w.toNat ∧ 0 ≤ w.toInt ∧ w.toInt ≤ maximum :=
  checked_exact ((checked_iff _).mpr good)

theorem issued_signed (checked : Good v) (kind : target v.1 = 126) :
    v.2.outstanding.toInt = v.2.outstanding.toNat ∧
    0 ≤ v.2.outstanding.toInt ∧ v.2.outstanding.toInt ≤ maximum ∧
    ∀ m ∈ v.2.locked, m.toInt = m.toNat ∧ 0 ≤ m.toInt ∧ m.toInt ≤ v.2.outstanding.toInt := by
  have issues := checked.2.1 kind
  obtain ⟨value,lo,hi⟩ := signed_exact issues.1
  refine ⟨value,lo,hi,?_⟩
  intro m mem
  have valid := issues.2 m mem
  obtain ⟨eq,nz,_⟩ := signed_exact valid.1
  exact ⟨eq,nz,by rw [eq,value]; exact Int.ofNat_le.mpr valid.2⟩

theorem holding_signed (checked : Good v) (kind : target v.1 = 127) :
    let bal := v.2.mptAmount.getD 0
    bal.toInt = bal.toNat ∧ 0 ≤ bal.toInt ∧ bal.toInt ≤ maximum ∧
    ∀ m ∈ v.2.locked, m.toInt = m.toNat ∧ 0 ≤ m.toInt ∧ m.toInt ≤ maximum := by
  have holdingOK := checked.2.2 kind
  have range : (v.2.mptAmount.getD 0).toNat ≤ maximum := by
    cases eq : v.2.mptAmount with
    | none => decide
    | some m => exact holdingOK.1 _ eq
  obtain ⟨value,lo,hi⟩ := signed_exact range
  exact ⟨value,lo,hi,fun m mem => signed_exact (holdingOK.2 m mem)⟩

theorem no_overwrite (ok : Stable rs) (r s : Rules) : check r rs = check s rs := by
  apply Bool.eq_iff_iff.mpr
  rw [check,check,stable_iff ok,stable_iff ok]

theorem prefix_fixed (h : run true (xs ++ ys) = true) : run true xs = true :=
  (run_fixed.mpr fun v hx => run_fixed.mp h v (List.mem_append_left _ hx))

theorem suffix_qualifies (fixed : Bool) (h : run fixed (xs ++ ys) = true) (tail : Stable ys) :
    ∀ v ∈ ys, Good v := by
  rw [run,List.foldl_append,Bool.not_eq_true'] at h
  cases fixed
  · rw [stable_fold tail] at h
    exact ((fold_fixed _ _).mp h).2
  · exact ((fold_fixed _ _).mp h).2

theorem qualification_when_checked (h : check r rs = true)
    (guard : ∀ pre w tail n, rs = pre ++ w :: tail → assignment w = some n →
      Stable tail → (∀ v ∈ pre, Good v) ∧ Good w) :
    ∀ v ∈ rs, Good v := by
  rcases last_assignment rs with stable|⟨pre,w,tail,n,eq,hit,rest⟩
  · exact (stable_iff stable _).mp h
  have checked := guard pre w tail n eq hit rest
  subst rs
  change check r (pre ++ ([w] ++ tail)) = true at h
  rw [← List.append_assoc,check] at h
  simp only [List.forall_mem_append,List.forall_mem_cons]
  exact ⟨checked.1,checked.2,suffix_qualifies _ h rest⟩

end XRPL.InvariantEscrow
