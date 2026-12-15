import InvariantView

/-! ValidMPTBalanceChanges on the terminal-state callbacks. The arithmetic
    semantics are integer-valued. MPTArithmetic gives conditions for the
    ordered intermediate results to fit signed machine fields. -/
namespace XRPL.InvariantMPTBalance
open SHAMap (Key)
open InvariantCleanup (Event source target)
open Activation (Rules enabled Active)
open AmendmentTable (fixCleanup3_4_0 featureMPTokensV2)

abbrev Word := BitVec 64
abbrev ID := BitVec 192
abbrev cap : Nat := 2^63-1
abbrev top : Word := 0x7fffffffffffffff

structure Side where
  sequence : BitVec 32 := 0
  issuer : BitVec 160 := 0
  issuanceID : ID := 0
  outstanding : Word := 0
  amount : Word := 0
  maximum : Option Word := none
  locked : Option Word := none
  deriving Repr, DecidableEq

structure Fields where
  previous : Side := {}
  terminal : Side := {}
  deriving Repr, DecidableEq

abbrev Row := Key × Event × Fields

def rows (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,extra kc.1)

theorem aligned (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    (rows x t extra).map (fun v => v.2.1) = InvariantView.records x t := by
  rw [rows,List.map_map]; rfl

theorem keys_nodup (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    ((rows x t extra).map Prod.fst).Nodup := by
  rw [rows,List.map_map]
  exact StateTable.event_unique ..

def makeID (v : Side) : ID := v.sequence ++ v.issuer

structure Item where
  id : ID
  terminal : Bool
  issuance : Bool
  side : Side
  deriving Repr, DecidableEq

def part (kind : Option Nat) (t : Bool) (v : Side) : List Item :=
  if kind == some 126 then [⟨makeID v,t,true,v⟩]
  else if kind == some 127 then [⟨v.issuanceID,t,false,v⟩]
  else []

def observe (x : Row) : List Item :=
  part (source x.2.1) false x.2.2.previous ++ part (some (target x.2.1)) true x.2.2.terminal

def items (rs : List Row) := rs.flatMap observe

def ceiling (v : Side) := v.maximum.getD top
def amount (v : Side) : Nat := v.amount.toNat + (v.locked.getD 0).toNat

def guardAmount (v : Side) : Bool :=
  let l := v.locked.getD 0
  !(decide (top < v.amount) || decide (top < l) || decide (top - v.amount < l))

def valid (i : Item) : Bool :=
  if i.issuance then
    !(i.terminal && decide (ceiling i.side < i.side.outstanding)) &&
      !decide (top < i.side.outstanding)
  else guardAmount i.side

def Legal (i : Item) : Prop :=
  if i.issuance then
    i.side.outstanding.toNat ≤ cap ∧
      (i.terminal = true → i.side.outstanding.toNat ≤ (ceiling i.side).toNat)
  else amount i.side ≤ cap

theorem top_nat : top.toNat = cap := by decide

theorem guard_iff (v : Side) : guardAmount v = true ↔ amount v ≤ cap := by
  simp only [guardAmount,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
    BitVec.lt_def,top_nat,amount]
  by_cases h : v.amount.toNat ≤ cap
  · have le : v.amount ≤ top := by rw [BitVec.le_def,top_nat]; exact h
    rw [BitVec.toNat_sub_of_le le,top_nat]
    omega
  · omega

theorem valid_iff (i : Item) : valid i = true ↔ Legal i := by
  cases a : i.issuance <;> cases b : i.terminal <;>
    simp [valid,Legal,a,b,guard_iff,BitVec.lt_def,top_nat,and_comm]

def assignment (id : ID) (t : Bool) (i : Item) :=
  i.id == id && i.issuance && i.terminal == t

def contribution (id : ID) (t : Bool) (i : Item) : Int :=
  if i.id == id && !i.issuance && i.terminal == t then amount i.side else 0

def total (id : ID) (t : Bool) (xs : List Item) : Int := (xs.map (contribution id t)).sum

def net (id : ID) (xs : List Item) := total id true xs - total id false xs

/-- Last assignment wins for duplicate issuance records. -/
def read (id : ID) (t : Bool) (xs : List Item) (initial : Int := 0) : Int :=
  xs.foldl (fun n i => if assignment id t i then i.side.outstanding.toNat else n) initial

structure Data where
  prior : Int := 0
  final : Int := 0
  change : Int := 0
  deriving Repr, DecidableEq

structure Cursor where
  touched : List ID := []
  atID : ID → Data := fun _ => {}

def update (d : Data) (i : Item) : Data :=
  if i.issuance then
    if i.terminal then {d with final := i.side.outstanding.toNat}
    else {d with prior := i.side.outstanding.toNat}
  else
    if i.terminal then {d with change := d.change + amount i.side}
    else {d with change := d.change - amount i.side}

def record (s : Cursor) (i : Item) : Cursor :=
  ⟨i.id :: s.touched,fun id => if i.id == id then update (s.atID id) i else s.atID id⟩

def collect (xs : List Item) (s : Cursor := {}) := xs.foldl record s

/-- Failure represents a sticky overflow flag. Further writes to the
    accumulator have no observable effect on that path. -/
def step (s : Option Cursor) (i : Item) : Option Cursor := do
  let c ← s
  if valid i then some (record c i) else none

def scan (xs : List Item) := xs.foldl step (some {})

def addOverflows (d : Data) : Bool :=
  (decide (0 < d.change) && decide ((cap : Int) - d.change < d.prior)) ||
    (decide (d.change < 0) && decide (d.prior < -(cap : Int) - d.change))

def allows (rc : Int) (d : Data) : Bool :=
  !addOverflows d && d.final == d.prior + d.change && !(rc != 0 && d.change != 0)

def audit (rc : Int) (xs : List Item) : Bool :=
  match scan xs with
  | none => false
  | some s => s.touched.all (fun id => allows rc (s.atID id))

def confidential : List Nat := [88,85,87,86,89,92,93]

def check (r : Rules) (tx : Nat) (rc : Int) (rs : List Row) : Bool :=
  let fix := enabled r fixCleanup3_4_0.id
  if rc == 0 || fix then
    if confidential.contains tx then true
    else
      let passes := !(enabled r featureMPTokensV2.id || fix)
      if audit rc (items rs) then true else passes
  else true

def Required (r : Rules) (tx : Nat) (rc : Int) : Prop :=
  tx ∉ confidential ∧
  (Active r fixCleanup3_4_0.id ∨ (rc = 0 ∧ Active r featureMPTokensV2.id))

def Balanced (rc : Int) (xs : List Item) (id : ID) : Prop :=
  read id true xs = read id false xs + net id xs ∧ (rc ≠ 0 → net id xs = 0)

def Good (rc : Int) (rs : List Row) : Prop :=
  (∀ i ∈ items rs, Legal i) ∧ ∀ id, Balanced rc (items rs) id

variable {xs ys : List Item} {r : Rules} {tx : Nat} {rc : Int} {rs : List Row} {id : ID}

theorem total_cons (k : ID) (t : Bool) (i : Item) (xs : List Item) :
    total k t (i :: xs) = contribution k t i + total k t xs := by simp [total]

theorem net_cons (k : ID) (i : Item) (xs : List Item) :
    net k (i :: xs) = contribution k true i - contribution k false i + net k xs := by
  simp only [net,total_cons]
  omega

theorem read_cons (k : ID) (t : Bool) (i : Item) (xs : List Item) (v : Int) :
    read k t (i :: xs) v =
      read k t xs (if assignment k t i then (i.side.outstanding.toNat : Int) else v) := rfl

theorem read_range {v : Int} (init : 0 ≤ v ∧ v ≤ (cap : Int)) (k : ID) (t : Bool)
    (legal : ∀ i ∈ xs, Legal i) : 0 ≤ read k t xs v ∧ read k t xs v ≤ (cap : Int) := by
  induction xs generalizing v with
  | nil => exact init
  | cons i xs ih =>
    rw [read_cons]
    apply ih _ (fun j h => legal j (List.mem_cons_of_mem i h))
    split
    · next yes =>
      have h := legal i List.mem_cons_self
      simp only [assignment,Bool.and_eq_true] at yes
      simp only [Legal,yes.1.2,if_true] at h
      omega
    · exact init

theorem stored (s : Cursor) (i : Item) (k : ID) :
    (record s i).atID k =
      ⟨if assignment k false i then i.side.outstanding.toNat else (s.atID k).prior,
       if assignment k true i then i.side.outstanding.toNat else (s.atID k).final,
       (s.atID k).change + (contribution k true i - contribution k false i)⟩ := by
  by_cases h : i.id = k
  · cases u : i.issuance <;> cases t : i.terminal <;>
      simp [record,assignment,update,contribution,h,u,t,Int.sub_eq_add_neg]
  · simp [record,assignment,contribution,h]

theorem collected (s : Cursor) (k : ID) (xs : List Item) :
    (collect xs s).atID k =
    ⟨read k false xs (s.atID k).prior,read k true xs (s.atID k).final,
      (s.atID k).change + net k xs⟩ := by
  induction xs generalizing s with
  | nil => simp [collect,read,net,total]
  | cons i xs ih =>
    change (collect xs (record s i)).atID k = _
    rw [ih,stored,read_cons,read_cons,net_cons]
    simp [Int.add_assoc]

theorem collected_zero (k : ID) (xs : List Item) :
    (collect xs).atID k = ⟨read k false xs,read k true xs,net k xs⟩ := by
  rw [collected]; simp

theorem untouched (s : Cursor) (missing : id ∉ (collect xs s).touched) :
    id ∉ s.touched ∧ (collect xs s).atID id = s.atID id := by
  induction xs generalizing s with
  | nil => exact ⟨missing,rfl⟩
  | cons i xs ih =>
    obtain ⟨no,eq⟩ := ih (record s i) missing
    simp only [record,List.mem_cons,not_or] at no
    refine ⟨no.2,eq.trans ?_⟩
    simp [record,Ne.symm no.1]

theorem none_sticky (xs : List Item) : xs.foldl step none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem scanned (s : Cursor) (xs : List Item) :
    xs.foldl step (some s) =
    (if xs.all valid then some (collect xs s) else none) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    have eq : step (some s) i = if valid i then some (record s i) else none := rfl
    rw [List.foldl_cons,eq,List.all_cons]
    cases h : valid i
    · simp [none_sticky]
    · simp only [if_true,Bool.true_and]
      exact ih _

theorem addition (d : Data) (prior : 0 ≤ d.prior ∧ d.prior ≤ (cap : Int)) :
    addOverflows d = false ↔ -(cap : Int) ≤ d.prior + d.change ∧
      d.prior + d.change ≤ (cap : Int) := by
  simp [addOverflows,cap] at *; omega

theorem allows_iff (d : Data) (prior : 0 ≤ d.prior ∧ d.prior ≤ (cap : Int))
    (final : 0 ≤ d.final ∧ d.final ≤ (cap : Int)) :
    allows rc d = true ↔ d.final = d.prior + d.change ∧ (rc ≠ 0 → d.change = 0) := by
  simp [allows,addition d prior,cap] at *
  omega

theorem relevant (s : Cursor) (missing : ∀ k ∉ s.touched, s.atID k = {}) :
    s.touched.all (fun k => allows rc (s.atID k)) = true ↔
    ∀ k, allows rc (s.atID k) = true := by
  rw [List.all_eq_true]
  refine ⟨fun h k => ?_,fun h k _ => h k⟩
  by_cases mem : k ∈ s.touched
  · exact h k mem
  · rw [missing k mem]; simp [allows,addOverflows]

theorem audit_iff :
    audit rc xs = true ↔ (∀ i ∈ xs, Legal i) ∧ ∀ k, Balanced rc xs k := by
  have ok : xs.all valid = true ↔ ∀ i ∈ xs, Legal i := by simp [valid_iff]
  have missing : ∀ k ∉ (collect xs).touched, (collect xs).atID k = {} :=
    fun _ absent => (untouched _ absent).2
  rw [audit,scan,scanned]
  by_cases all : xs.all valid = true
  · rw [if_pos all]
    have legal := ok.mp all
    simp only [relevant _ missing]
    rw [and_iff_right legal]
    apply forall_congr'
    intro k
    rw [collected_zero]
    exact allows_iff _ (read_range (by simp) k false legal) (read_range (by simp) k true legal)
  · rw [if_neg all,← ok]; simp only [all,false_and,Bool.false_eq_true,iff_self]

theorem check_iff : check r tx rc rs = true ↔ (Required r tx rc → Good rc rs) := by
  have exactAudit : audit rc (items rs) = true ↔ Good rc rs := audit_iff
  simp only [Required,← Activation.enabled_iff,← exactAudit,check,← List.contains_iff_mem]
  cases enabled r fixCleanup3_4_0.id <;> cases enabled r featureMPTokensV2.id <;>
    cases confidential.contains tx <;> cases audit rc (items rs) <;>
    by_cases h : rc = 0 <;> simp [h]

end XRPL.InvariantMPTBalance
