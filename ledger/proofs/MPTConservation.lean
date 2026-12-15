import MPTArithmetic
import RootCodec

/-! Turn the assignment-based visitor into a per-issuance supply identity
    on live entries, explaining key uniqueness, erasures and the frame. -/
namespace XRPL.MPTConservation
open InvariantMPTBalance
open InvariantCleanup (source target)
open MPTArithmetic (Defined finite)
open SHAMap (Key Hash Blob)
open Activation (Rules)

def preimage (k : ID) : Blob := [0,0x7e] ++ (RootCodec.word 24 k.toNat).toList

theorem preimage_length (k : ID) : (preimage k).length = 26 := by simp [preimage]

theorem preimage_injective {a b : ID} (eq : preimage a = preimage b) : a = b := by
  simp only [preimage,List.append_cancel_left_eq] at eq
  apply BitVec.eq_of_toNat_eq
  apply RootCodec.word_injective (n := 24) a.isLt b.isLt
  exact Vector.toList_inj.mp eq

/-- Required only of the issuance records, on each side independently. -/
def Addressed (h : Hash) (rs : List Row) : Prop :=
  ∀ v ∈ rs, ∀ i ∈ observe v, i.issuance = true → v.1 = h (preimage i.id)

def writes (k : ID) (t : Bool) (xs : List Item) := xs.filter (assignment k t)
def Unique (xs : List Item) := ∀ k t, (writes k t xs).length ≤ 1
def supply (k : ID) (t : Bool) (xs : List Item) : Int :=
  ((writes k t xs).map (fun i => (i.side.outstanding.toNat : Int))).sum

variable {xs ys : List Item} {k : ID} {t : Bool} {v : Row} {rs : List Row} {h : Hash}

theorem writes_part (kind : Option Nat) (k : ID) (t : Bool) (s : Side) :
    (writes k t (part kind t s)).length ≤ 1 := by
  unfold part writes
  split
  · exact List.length_filter_le _ _
  · split
    · simp [assignment]
    · simp

theorem writes_other (kind : Option Nat) (k : ID) (t : Bool) (s : Side) :
    writes k t (part kind (!t) s) = [] := by
  unfold part writes
  split
  · cases t <;> simp [assignment]
  · split <;> simp [assignment]

theorem writes_append (k : ID) (t : Bool) (xs ys : List Item) :
    writes k t (xs ++ ys) = writes k t xs ++ writes k t ys := List.filter_append xs ys

theorem writes_observe (k : ID) (t : Bool) (v : Row) :
    (writes k t (observe v)).length ≤ 1 := by
  rw [observe,writes_append]
  cases t
  · erw [writes_other _ k false,List.append_nil]
    exact writes_part ..
  · erw [writes_other _ k true,List.nil_append]
    exact writes_part ..

theorem address_of_write (addr : Addressed h rs) (hit : writes k t (items rs) ≠ []) :
    h (preimage k) ∈ rs.map Prod.fst := by
  obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil _ hit
  obtain ⟨here,w⟩ := List.mem_filter.mp mem
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp here
  simp only [assignment,Bool.and_eq_true,beq_iff_eq] at w
  exact List.mem_map.mpr ⟨r,hr,by rw [addr r hr i m w.1.2,w.1.1]⟩

theorem unique (addr : Addressed h rs) (distinct : (rs.map Prod.fst).Nodup) :
    Unique (items rs) := by
  intro k t
  induction rs with
  | nil => simp [writes,items]
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    have tail : Addressed h rs :=
      fun v mem => addr v (List.mem_cons_of_mem _ mem)
    change (writes k t (observe r ++ items rs)).length ≤ 1
    rw [writes_append]
    by_cases hit : writes k t (observe r) = []
    · rw [hit,List.nil_append]; exact ih tail distinct.2
    · obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ hit
      obtain ⟨here,w⟩ := List.mem_filter.mp m
      simp only [assignment,Bool.and_eq_true,beq_iff_eq] at w
      have a := addr r List.mem_cons_self i here w.1.2
      rw [w.1.1] at a
      have rest : writes k t (items rs) = [] := by
        apply Classical.byContradiction
        intro other
        exact distinct.1 (a.symm ▸ address_of_write tail other)
      rw [rest,List.append_nil]
      exact writes_observe ..

theorem table_unique {x : InvariantView.Context} {attempt : InvariantView.Attempt}
    {extra : Key → Fields} (addr : Addressed h (rows x attempt extra)) :
    Unique (items (rows x attempt extra)) := unique addr (keys_nodup ..)

theorem filtered_read (k : ID) (t : Bool) (xs : List Item) (s : Int) :
    read k t xs s = (writes k t xs).foldl (fun _ i => (i.side.outstanding.toNat : Int)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [read_cons,ih]
    cases h : assignment k t i <;> simp [writes,h]

theorem read_eq (uniq : Unique xs) (k : ID) (t : Bool) :
    read k t xs = supply k t xs := by
  rw [filtered_read,supply]
  have n := uniq k t
  cases e : writes k t xs with
  | nil => rfl
  | cons i rest =>
    rw [e,List.length_cons] at n
    have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [empty]; simp

def prior (v : Row) := part (source v.2.1) false v.2.2.previous
def terminal (v : Row) := part (some (target v.2.1)) true v.2.2.terminal

def visible (v : Row) := if v.2.1.edit.deleted then prior v else observe v
def live (rs : List Row) := rs.flatMap visible

def Empty (xs : List Item) : Prop :=
  ∀ i ∈ xs, if i.issuance then i.side.outstanding = 0 else amount i.side = 0

def Erased (rs : List Row) : Prop :=
  ∀ v ∈ rs, v.2.1.edit.deleted = true → Empty (terminal v)

theorem erased_iff (v : Row) : Empty (terminal v) ↔
    (target v.2.1 = 126 → v.2.2.terminal.outstanding = 0) ∧
    (target v.2.1 = 127 → v.2.2.terminal.amount = 0 ∧ v.2.2.terminal.locked.getD 0 = 0) := by
  by_cases a : target v.2.1 = 126
  · simp [Empty,terminal,part,a]
  · by_cases b : target v.2.1 = 127
    · have z (w : Word) : w.toNat = 0 ↔ w = 0#64 := by
        exact ⟨fun e => BitVec.eq_of_toNat_eq (e.trans (by rfl)),fun e => by rw [e]; rfl⟩
      simp [Empty,terminal,part,b,amount,z]
    · simp [Empty,terminal,part,a,b]

theorem supply_cons (k : ID) (t : Bool) (i : Item) (xs : List Item) :
    supply k t (i::xs) =
      (if assignment k t i then (i.side.outstanding.toNat : Int) else 0) + supply k t xs := by
  cases b : assignment k t i <;> simp [supply,writes,b]

theorem supply_append (k : ID) (t : Bool) (xs ys : List Item) :
    supply k t (xs ++ ys) = supply k t xs + supply k t ys := by
  induction xs with
  | nil => simp [supply,writes]
  | cons i xs ih => rw [List.cons_append,supply_cons,supply_cons,ih,Int.add_assoc]

theorem zero (empty : Empty xs) (k : ID) (t : Bool) :
    total k t xs = 0 ∧ supply k t xs = 0 := by
  induction xs with
  | nil => simp [total,supply,writes]
  | cons i xs ih =>
    have head := empty i List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun j m => empty j (List.mem_cons_of_mem _ m))
    rw [total_cons,supply_cons,a,b]
    cases h : i.issuance <;> simp [h] at head <;>
      simp [contribution,assignment,h,head]

theorem observed (empty : v.2.1.edit.deleted = true → Empty (terminal v)) (k : ID) (t : Bool) :
    total k t (observe v) = total k t (visible v) ∧
      supply k t (observe v) = supply k t (visible v) := by
  unfold visible
  split
  · next h =>
    obtain ⟨a,b⟩ := zero (empty h) k t
    change total k t (prior v ++ terminal v) = _ ∧ supply k t (prior v ++ terminal v) = _
    rw [MPTArithmetic.total_append,supply_append,a,b,Int.add_zero,Int.add_zero]
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem retained (clean : Erased rs) (k : ID) (t : Bool) :
    total k t (items rs) = total k t (live rs) ∧
      supply k t (items rs) = supply k t (live rs) := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rs ih =>
    obtain ⟨a,b⟩ := observed (clean v List.mem_cons_self) k t
    obtain ⟨c,d⟩ := ih (fun j m => clean j (List.mem_cons_of_mem _ m))
    simp only [items,live,List.flatMap_cons,MPTArithmetic.total_append,supply_append,a,b]
    unfold items live at c d
    rw [c,d]; exact ⟨rfl,rfl⟩

structure State where
  holders : ID → Int
  outstanding : ID → Int

def combined (f : State) (rs : List Row) (t : Bool) : State :=
  ⟨fun k => f.holders k + total k t (live rs),
   fun k => f.outstanding k + supply k t (live rs)⟩

def gap (s : State) (k : ID) := s.outstanding k - s.holders k

def Conserves (rc : Int) (a b : State) : Prop :=
  (∀ k, gap b k = gap a k) ∧
  (rc ≠ 0 → ∀ k, b.holders k = a.holders k ∧ b.outstanding k = a.outstanding k)

variable {rc : Int} {r : Rules} {tx : Nat} {f : State}

theorem restored (clean : Erased rs) (uniq : Unique (items rs)) (f : State) (k : ID) (t : Bool) :
    (combined f rs t).holders k = f.holders k + total k t (items rs) ∧
    (combined f rs t).outstanding k = f.outstanding k + read k t (items rs) := by
  rw [read_eq uniq,(retained clean k t).1,(retained clean k t).2]
  exact ⟨rfl,rfl⟩

theorem conservation_iff (clean : Erased rs) (uniq : Unique (items rs)) (f : State) :
    (∀ k, Balanced rc (items rs) k) ↔
    Conserves rc (combined f rs false) (combined f rs true) := by
  constructor
  · intro balanced
    constructor
    · intro k
      unfold gap
      rw [(restored clean uniq f k true).2,(restored clean uniq f k true).1,
        (restored clean uniq f k false).2,(restored clean uniq f k false).1]
      have b := (balanced k).1
      unfold net at b
      omega
    · intro failed k
      rw [(restored clean uniq f k true).1,(restored clean uniq f k true).2,
        (restored clean uniq f k false).1,(restored clean uniq f k false).2]
      have a := (balanced k).1
      have b := (balanced k).2 failed
      unfold net at a b
      omega
  · rintro ⟨conserves,failure⟩ k
    specialize conserves k
    unfold gap at conserves
    rw [(restored clean uniq f k true).2,(restored clean uniq f k true).1,
      (restored clean uniq f k false).2,(restored clean uniq f k false).1] at conserves
    unfold Balanced net
    constructor
    · omega
    · intro failed
      have same := (failure failed k).1
      rw [(restored clean uniq f k true).1,(restored clean uniq f k false).1] at same
      omega

theorem exact_iff (must : Required r tx rc) (clean : Erased rs)
    (uniq : Unique (items rs)) (f : State) :
    check r tx rc rs = true ↔ (∀ i ∈ items rs, Legal i) ∧
      Conserves rc (combined f rs false) (combined f rs true) := by
  rw [check_iff,imp_iff_right must,Good,conservation_iff clean uniq f]

def Valid (s : State) : Prop :=
  ∀ k, 0 ≤ s.holders k ∧ s.holders k ≤ s.outstanding k ∧ s.outstanding k ≤ (cap : Int)

/-- The frame contains untouched entries only. A terminal issuance in
    the callback list therefore has no second issuer in the frame. -/
structure Frame (f : State) (rs : List Row) : Prop where
  nonnegative : ∀ k, 0 ≤ f.holders k
  separate : ∀ k, writes k true (items rs) ≠ [] → f.outstanding k = 0

theorem no_write (none : writes k t xs = []) : read k t xs = 0 := by
  rw [filtered_read,none]; rfl

theorem supply_bound (clean : Erased rs) (uniq : Unique (items rs)) (frame : Frame f rs)
    (initial : Valid (combined f rs false)) (legal : ∀ i ∈ items rs, Legal i) (k : ID) :
    (combined f rs true).outstanding k ≤ (cap : Int) := by
  rw [(restored clean uniq f k true).2]
  by_cases yes : writes k true (items rs) = []
  · rw [no_write yes,Int.add_zero]
    have le := (initial k).2.2
    rw [(restored clean uniq f k false).2] at le
    have prior := (read_range (v := 0) (by simp) k false legal).1
    omega
  · rw [frame.separate k yes,Int.zero_add]
    exact (read_range (by simp) k true legal).2

theorem preserves (clean : Erased rs) (uniq : Unique (items rs)) (frame : Frame f rs)
    (initial : Valid (combined f rs false)) (good : Good rc rs) :
    Valid (combined f rs true) := by
  intro k
  have nonneg := frame.nonnegative k
  have weight := MPTArithmetic.total_nonnegative k true (live rs)
  have hold : 0 ≤ (combined f rs true).holders k := Int.add_nonneg nonneg weight
  have eq := ((conservation_iff clean uniq f).mp good.2).1 k
  unfold gap at eq
  have emp := (initial k).2.1
  exact ⟨hold,by omega,supply_bound clean uniq frame initial good.1 k⟩

theorem bounded (clean : Erased rs) (uniq : Unique (items rs)) (frame : Frame f rs)
    (initial : Valid (combined f rs false)) (final : Valid (combined f rs true)) :
    Defined (items rs) := by
  apply MPTArithmetic.sufficient
  intro k t
  have room : Valid (combined f rs t) := by cases t <;> assumption
  have a := frame.nonnegative k
  have b := Int.le_trans (room k).2.1 (room k).2.2
  rw [(restored clean uniq f k t).1] at b
  omega

theorem verified (must : Required r tx rc) (clean : Erased rs) (uniq : Unique (items rs))
    (frame : Frame f rs) (initial : Valid (combined f rs false))
    (ok : check r tx rc rs = true) :
    Valid (combined f rs true) ∧ Defined (items rs) ∧ finite r tx rc rs = some true ∧
      Conserves rc (combined f rs false) (combined f rs true) := by
  have good := check_iff.mp ok must
  have valid := preserves clean uniq frame initial good
  have defined := bounded clean uniq frame initial valid
  exact ⟨valid,defined,(MPTArithmetic.equivalent defined).trans (congrArg some ok),
    (conservation_iff clean uniq f).mp good.2⟩

theorem table_verified {x : InvariantView.Context} {attempt : InvariantView.Attempt}
    {extra : Key → Fields} (must : Required x.rules x.tx rc)
    (clean : Erased (rows x attempt extra))
    (address : Addressed h (rows x attempt extra))
    (frame : Frame f (rows x attempt extra))
    (initial : Valid (combined f (rows x attempt extra) false))
    (ok : check x.rules x.tx rc (rows x attempt extra) = true) :
    Valid (combined f (rows x attempt extra) true) ∧
    Defined (items (rows x attempt extra)) ∧
    finite x.rules x.tx rc (rows x attempt extra) = some true ∧
    Conserves rc (combined f (rows x attempt extra) false) (combined f (rows x attempt extra) true) :=
  verified must clean (table_unique address) frame initial ok

structure Journal where
  rules : Rules
  tx : Nat
  rc : Int
  frame : State
  entries : List Row

def before (j : Journal) := combined j.frame j.entries false
def after (j : Journal) := combined j.frame j.entries true

structure Accepted (j : Journal) : Prop where
  enforces : Required j.rules j.tx j.rc
  clean : Erased j.entries
  uniq : Unique (items j.entries)
  separate : Frame j.frame j.entries
  pass : check j.rules j.tx j.rc j.entries = true

inductive Run : State → List Journal → State → Prop
  | nil (a : State) : Run a [] a
  | step {j : Journal} {tail : List Journal} {b : State}
    (pass : Accepted j) (next : Run (after j) tail b) : Run (before j) (j::tail) b

def Verified (j : Journal) : Prop :=
  Valid (before j) ∧ Valid (after j) ∧ Defined (items j.entries) ∧
    finite j.rules j.tx j.rc j.entries = some true ∧ Conserves j.rc (before j) (after j)

theorem trace {a b : State} {js : List Journal} (run : Run a js b) (initial : Valid a) :
    Valid b ∧ (∀ k, gap b k = gap a k) ∧ (∀ j ∈ js, Verified j) ∧
      ((∀ j ∈ js, j.rc ≠ 0) → b = a) := by
  induction run with
  | nil => simp [initial]
  | @step j tail b pass _ ih =>
    obtain ⟨post,defined,machine,conserves⟩ :=
      verified pass.enforces pass.clean pass.uniq pass.separate initial pass.pass
    obtain ⟨finish,gapEq,each,failed⟩ := ih post
    have checked : Verified j := ⟨initial,post,defined,machine,conserves⟩
    refine ⟨finish,fun k => (gapEq k).trans (conserves.1 k),?_,?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨checked,each⟩
    · intro all
      rw [List.forall_mem_cons] at all
      rw [failed all.2]
      have same := conserves.2 all.1
      have held := funext fun k => (same k).1
      have out := funext fun k => (same k).2
      have result := congr (congrArg State.mk held) out
      exact result

end XRPL.MPTConservation
