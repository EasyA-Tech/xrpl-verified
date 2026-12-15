import FieldMask

/-! Typed immutable-field check on decoded edits. A field's value must
    identify its typed value under the equality used by the release. -/
namespace XRPL.FieldPolicy
open FixedTable
open FieldMask (bits changed)
open InvariantCleanup (Event target)
open Activation (Rules enabled)
open AmountWalk (Tree)
open SHAMap (Key)
open Template (Field)

structure Fields where
  old : Tree := {}
  new : Tree := {}

abbrev Row := Key × Event × Fields
def old (v : Row) := v.2.2.old
def new (v : Row) := v.2.2.new
def tag (v : Row) := target v.2.1

def read (t : Tree) (k : Nat) :=
  ((Template.rows (t.fields.map Nested.top) k).head?).map Field.value

def flags (t : Tree) : BitVec 32 := BitVec.ofNat 32 ((read t sfFlags).getD 0)
def over (t : Tree) := flags t &&& 262144#32
def defaulted (t : Tree) := (flags t &&& 65536#32) != 0#32

def active (r : Rules) := enabled r AmendmentTable.featureLendingProtocol.id
def v11 (r : Rules) := enabled r AmendmentTable.featureLendingProtocolV1_1.id
def v12 (r : Rules) := enabled r AmendmentTable.featureLendingProtocolV1_2.id

def includeRow (v : Row) := !v.2.1.edit.deleted && !v.2.1.edit.before.isNone

def delta (v : Row) (k : Nat) := changed (read (old v) k) (read (new v) k)
def altered (v : Row) :=
  over (old v) != over (new v) ||
  (defaulted (old v) && (flags (new v) &&& 65536#32) == 0#32)

def bad (r : Rules) (v : Row) :=
  common.any (delta v) ||
  (tag v == 136 && (broker.any (delta v) || (v12 r && later.any (delta v)))) ||
  (tag v == 137 && (loan.any (delta v) || (v11 r && altered v))) ||
  (tag v == 132 && v11 r && vault.any (delta v))

def required (r : Rules) (kind : Nat) :=
  common ++ (if kind = 136 then broker ++ (if v12 r then later else []) else []) ++
  (if kind = 137 then loan else []) ++ (if kind = 132 ∧ v11 r then vault else [])

def Stable (r : Rules) (kind : Nat) (a b : Tree) :=
  (∀ k ∈ required r kind, read a k = read b k) ∧
  (kind = 137 → v11 r = true → over a = over b ∧
    (defaulted a = true → defaulted b = true))

def Protect (r : Rules) (v : Row) := includeRow v = true → Stable r (tag v) (old v) (new v)

def check (r : Rules) (rows : List Row) :=
  !active r || !((rows.filter includeRow).any (bad r))

def invoke (r : Rules) (v : Row) :=
  FieldTerms.fixed_entry v.2.1.edit.deleted v.2.1.edit.before.isNone (active r) (v11 r) (v12 r)
    (GuardLines.encode (tag v)) (flags (old v)) (flags (new v)) (bits (delta v)) == 1

theorem flag_bits (t : Tree) :
    defaulted t = (flags t).getLsbD 16 ∧
    (over t != 0) = (flags t).getLsbD 18 := by
  exact ⟨FreezeLines.masked_bit (flags t) 16 (by decide),
    FreezeLines.masked_bit (flags t) 18 (by decide)⟩

theorem word (r : Rules) (v : Row) :
    invoke r v = (!active r || !includeRow v || !bad r v) := by
  obtain ⟨a,b,c,d,e⟩ := FieldMask.sets (delta v)
  have brokerTag : (GuardLines.encode (tag v) == 136#16) = (tag v == 136) :=
    GuardLines.tag _ _ (by decide)
  have loanTag : (GuardLines.encode (tag v) == 137#16) = (tag v == 137) :=
    GuardLines.tag _ _ (by decide)
  have vaultTag : (GuardLines.encode (tag v) == 132#16) = (tag v == 132) :=
    GuardLines.tag _ _ (by decide)
  have bit (z : Bool) : ((if z then 1#64 else 0#64) == 1) = z := by cases z <;> decide
  simp only [invoke,FieldTerms.fixed_entry,bit,a,b,c,d,e,brokerTag,loanTag,vaultTag]
  change (_ || _ || _ || !bad r v) = _
  unfold includeRow
  generalize v.2.1.edit.deleted = p
  generalize v.2.1.edit.before.isNone = q
  cases p <;> cases q <;> simp

theorem selected (r : Rules) (v : Row) :
    bad r v = ((required r (tag v)).any (delta v) ||
      (tag v == 137 && v11 r && altered v)) := by
  simp only [bad,required,List.any_append]
  by_cases h : tag v = 136
  · cases e : v12 r <;> simp [h,e]
  by_cases i : tag v = 137
  · simp [i,Bool.or_assoc]
  by_cases j : tag v = 132
  · cases e : v11 r <;> simp [j,e]
  have no (k : Nat) (z : tag v ≠ k) : (tag v == k) = false := by simp [z]
  simp [h,i,j,no _ h,no _ i,no _ j]

theorem fields_iff (v : Row) (ks : List Nat) :
    ks.any (delta v) = false ↔ ∀ k ∈ ks, read (old v) k = read (new v) k := by
  rw [List.any_eq_false]
  simp [delta,← Bool.not_eq_true,FieldMask.change_iff]

theorem altered_iff (v : Row) :
    altered v = false ↔ over (old v) = over (new v) ∧
      (defaulted (old v) = true → defaulted (new v) = true) := by
  simp [altered,defaulted]

theorem good (r : Rules) (v : Row) :
    bad r v = false ↔ Stable r (tag v) (old v) (new v) := by
  rw [selected,Bool.or_eq_false_iff,fields_iff,Stable]
  cases h : v11 r <;> by_cases k : tag v = 137 <;> simp [h,k,altered_iff]

theorem check_iff {r : Rules} {rs : List Row} :
    check r rs = true ↔ (active r = true → ∀ v ∈ rs, Protect r v) := by
  cases h : active r <;> simp [check,h,List.any_eq_false,good,Protect]

theorem all (r : Rules) (rs : List Row) : rs.all (invoke r) = check r rs := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff]
  have imp (p : Bool) (A : Prop) : (p = false ∨ A) ↔ (p = true → A) := by cases p <;> simp
  cases h : active r <;> simp [List.all_eq_true,word,h,good,Protect,imp]

theorem same_set {v w : List Row} (h : ∀ a, a ∈ v ↔ a ∈ w) (r : Rules) :
    check r v = check r w := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,h]

theorem stable_trans {r k a b c} (ab : Stable r k a b) (bc : Stable r k b c) :
    Stable r k a c := by
  refine ⟨fun j h => (ab.1 j h).trans (bc.1 j h),?_⟩
  intro loanTag on
  obtain ⟨x,y⟩ := ab.2 loanTag on
  obtain ⟨z,w⟩ := bc.2 loanTag on
  exact ⟨x.trans z,fun e => w (y e)⟩

inductive History (r : Rules) (k : Nat) : Tree → Tree → Prop
  | start (x) : History r k x x
  | step {x v rs} (prior : History r k x (old v))
      (entry : v ∈ rs) (go : check r rs = true) (tested : includeRow v = true)
      (kind : tag v = k) : History r k x (new v)

theorem history {r k x y} (on : active r = true) (h : History r k x y) : Stable r k x y := by
  induction h with
  | start => exact ⟨fun _ _ => rfl,fun _ _ => ⟨rfl,id⟩⟩
  | step _ entry go tested kind ih =>
    refine stable_trans ih ?_
    rw [← kind]
    exact check_iff.mp go on _ entry tested

theorem loan_flags {r x y} (on : active r = true) (fix : v11 r = true) (h : History r 137 x y) :
    (flags x).getLsbD 18 = (flags y).getLsbD 18 ∧
    ((flags x).getLsbD 16 = true → (flags y).getLsbD 16 = true) := by
  obtain ⟨a,b⟩ := (history on h).2 rfl fix
  rw [← (flag_bits x).2,← (flag_bits y).2,← (flag_bits x).1,← (flag_bits y).1,a]
  exact ⟨rfl,b⟩

set_option maxHeartbeats 1500000 in
theorem sequence {x : Tree} {out : List Template.Slot}
    (ok : FormatCheck.check false 137 (x.fields.map Nested.top) = some (.ok out)) :
    read x sfSequence = none := by
  obtain ⟨f,mem,h,accept,_⟩ := FormatCheck.accepts_iff.mp ok
  have no : (FormatCheck.select false 137).map
      (fun g => (g.fields.map Template.Spec.code).contains sfSequence) = some false := by decide
  rw [FormatCheck.select_iff.mpr ⟨mem,h⟩] at no
  have none : sfSequence ∉ f.fields.map Template.Spec.code := by simpa using no
  have n := accept.2 sfSequence (by decide)
  rw [if_neg none,Nat.le_zero,List.length_eq_zero_iff] at n
  rw [read,n]
  rfl

end XRPL.FieldPolicy
