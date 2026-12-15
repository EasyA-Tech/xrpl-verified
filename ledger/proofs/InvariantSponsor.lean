import ProposalArrays
import InvariantView

/-! Projections shared by sponsorship and proposal invariants. Counts
    read from fields are UInt32. Signed accumulation is refined separately
    by SponsorArithmetic. -/
namespace XRPL.InvariantSponsor
open SHAMap (Key)
open InvariantCleanup (Event source target noSponsor)

abbrev Word := BitVec 32

structure Coordinates where
  account : ProposalArrays.Account := 0
  number : Word := 0
  deriving Repr, DecidableEq

structure Counts where
  sponsored : Word := 0
  sponsoring : Word := 0
  accounts : Word := 0
  deriving Repr, DecidableEq

structure Object where
  high : Bool := false
  low : Bool := false
  prices : Nat := 0
  flags : Word := 0
  signers : Nat := 0
  proposedType : Nat := 0
  bytecode : Option Word := none
  deriving Repr, DecidableEq

structure Fields where
  previous : Counts := {}
  terminal : Counts := {}
  oldSponsor : Bool := false
  oldObject : Object := {}
  newObject : Object := {}
  -- The former proposal's proposed transaction and terminal Ticket, respectively.
  oldTicket : Coordinates := {}
  finalTicket : Coordinates := {}
  signatures : ProposalArrays.Proposed := {}
  deriving Repr, DecidableEq

abbrev Row := Key × Event × Fields

def rows (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,extra kc.1)

theorem aligned (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    (rows x t extra).map (fun v => v.2.1) = InvariantView.records x t := by
  rw [rows,List.map_map]; rfl

theorem row_count (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    (rows x t extra).length = (InvariantView.changes x t).length := by
  rw [← InvariantView.records_count,← aligned x t extra,List.length_map]

theorem keys_nodup (x : InvariantView.Context) (t : InvariantView.Attempt) (extra : Key → Fields) :
    ((rows x t extra).map Prod.fst).Nodup := by
  rw [rows,List.map_map]
  exact StateTable.event_unique ..

/-- The helper's empty-bytecode fallback is one. Actual creation
    excludes a present empty bytecode. -/
def escrowReserve (code : Option Word) : Nat :=
  match code with
  | none => 1
  | some n => if n.toNat = 0 then 1 else (n.toNat + 499) / 500

def cost (kind : Nat) (o : Object) : Word :=
  if kind == 128 then (if o.prices > 5 then 2 else 1)
  else if kind == 132 then 2
  else if kind == 83 then
    (if (o.flags &&& 0x10000) != 0 then 1 else 2 + BitVec.ofNat 32 o.signers)
  else if kind == 145 then (if o.proposedType == 71 then 10 else 5)
  else if kind == 97 then 0
  else if kind == 117 then BitVec.ofNat 32 (escrowReserve o.bytecode)
  else 1

def weight (kind : Nat) (sponsor : Bool) (o : Object) : Word :=
  if kind == 97 then 0
  else if kind == 114 then BitVec.ofNat 32 (o.high.toNat + o.low.toNat)
  else if sponsor then cost kind o else 0

theorem reserve_bound (code : Option Word) :
    1 ≤ escrowReserve code ∧ escrowReserve code < 2^31 := by
  cases code with
  | none => decide
  | some n =>
    have := n.isLt
    simp only [escrowReserve]
    split <;> omega

theorem reserve_ceiling {n : Word} (pos : 0 < n.toNat) :
    let reserve := escrowReserve (some n)
    (reserve - 1) * 500 < n.toNat ∧ n.toNat ≤ reserve * 500 := by
  simp only [escrowReserve,if_neg (Nat.ne_of_gt pos)]
  omega

theorem escrow_exact (o : Object) :
    (weight 117 true o).toNat = escrowReserve o.bytecode := by
  have bound := (reserve_bound o.bytecode).2
  change (BitVec.ofNat 32 (escrowReserve o.bytecode)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem trust_exact (o : Object) (s : Bool) :
    (weight 114 s o).toNat = o.high.toNat + o.low.toNat ∧
    (weight 114 s o).toNat ≤ 2 := by
  cases h : o.high <;> cases l : o.low <;>
    simp [weight,h,l] <;> decide

theorem legacy_signers (o : Object) (old : o.flags &&& 0x10000 = 0)
    (fits : o.signers + 2 < 2^32) :
    (weight 83 true o).toNat = o.signers + 2 := by
  have lo : o.signers < 2^32 := by omega
  simp [weight,cost,Nat.mod_eq_of_lt lo]
  change o.flags &&& 65536#32 = 0#32 at old
  rw [if_pos old, BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
  change (2 + o.signers) % 2^32 = _
  omega

theorem modern_signers (o : Object) (modern : o.flags &&& 0x10000 ≠ 0) :
    weight 83 true o = 1 := by simp [weight,cost]; intro h; contradiction

theorem proposal_cost (o : Object) :
    weight 145 true o = if o.proposedType == 71 then 10 else 5 := rfl

theorem oracle_cost (o : Object) :
    weight 128 true o = if o.prices > 5 then 2 else 1 := rfl

theorem no_sponsor {kind : Nat} (o : Object) (regular : kind ≠ 114) :
    weight kind false o = 0 := by simp [weight,regular]

inductive Metric where
  | sponsored | sponsoring | objects | accounts | presence
  deriving Repr, DecidableEq

open Metric

def snapshot (kind : Option Nat) (counts : Counts) (sponsor : Bool) (o : Object)
    (deleted : Bool) : Metric → Word
  | .sponsored => if kind == some 97 then counts.sponsored else 0
  | .sponsoring => if kind == some 97 then counts.sponsoring else 0
  | .objects => if deleted then 0 else (kind.map fun k => weight k sponsor o).getD 0
  | .accounts => if kind == some 97 then counts.accounts else 0
  | .presence => if kind == some 97 && sponsor then 1 else 0

def counts (v : Row) : Counts :=
  let f := v.2.1.facts
  let c := v.2.2.terminal
  ⟨if f.sponsoredOwnerCount then c.sponsored else 0,
   if f.sponsoringOwnerCount then c.sponsoring else 0,
   if f.sponsoringAccountCount then c.accounts else 0⟩

def before (v : Row) : Metric → Word :=
  snapshot (source v.2.1) v.2.2.previous v.2.2.oldSponsor v.2.2.oldObject false

def after (v : Row) : Metric → Word :=
  snapshot (some (target v.2.1)) (counts v) v.2.1.facts.sponsor v.2.2.newObject v.2.1.edit.deleted

def ownerCount (v : Row) : Nat := if target v.2.1 == 97 then v.2.1.facts.owners else 0

def below (v : Row) := decide (ownerCount v < (after v .sponsored).toNat)

def delta (v : Row) (m : Metric) : Int := (after v m).toNat - (before v m).toNat

theorem absent {v : Row} (none : v.2.1.edit.before = none) (m : Metric) :
    before v m = 0 := by cases m <;> simp [before,snapshot,source,none]

theorem removed_object {v : Row} (erase : v.2.1.edit.deleted = true) : after v .objects = 0 := by
  simp [after,snapshot,erase]

theorem account_values {v : Row} (acct : target v.2.1 = 97) :
    after v .objects = 0 ∧ after v .sponsored = (counts v).sponsored ∧
    after v .sponsoring = (counts v).sponsoring ∧ after v .accounts = (counts v).accounts ∧
    after v .presence = (if v.2.1.facts.sponsor then 1 else 0) := by
  simp [after,snapshot,acct,weight]

theorem below_iff (v : Row) :
    below v = false ↔ (target v.2.1 = 97 → (counts v).sponsored.toNat ≤ v.2.1.facts.owners) := by
  by_cases acct : target v.2.1 = 97 <;> simp [below,after,snapshot,ownerCount,acct]

structure Cursor where
  sums : Metric → Int := fun _ => 0
  short : Nat := 0

def step (s : Cursor) (v : Row) : Cursor :=
  ⟨fun m => s.sums m + delta v m, s.short + (below v).toNat⟩

def scan (rs : List Row) := rs.foldl step {}

def owners (rs : List Row) : Bool :=
  let s := scan rs
  if s.sums .sponsored != s.sums .sponsoring then false
  else if s.short > 0 then false
  else if s.sums .objects != s.sums .sponsored then false
  else true

def accounts (rs : List Row) : Bool :=
  (scan rs).sums .accounts == (scan rs).sums .presence

def total (side : Row → Metric → Word) (rs : List Row) (m : Metric) : Int :=
  (rs.map fun v => (↑(side v m).toNat : Int)).sum

def movement (rs : List Row) (m : Metric) := total after rs m - total before rs m

def OwnerOK (rs : List Row) : Prop :=
  movement rs .sponsored = movement rs .sponsoring ∧
  (∀ v ∈ rs, target v.2.1 = 97 → (counts v).sponsored.toNat ≤ v.2.1.facts.owners) ∧
  movement rs .objects = movement rs .sponsored

def AccountOK (rs : List Row) : Prop := movement rs .accounts = movement rs .presence

variable {rs xs ys : List Row}

theorem movement_nil (m : Metric) : movement [] m = 0 := by simp [movement,total]

theorem movement_cons (v : Row) (rs : List Row) (m : Metric) :
    movement (v::rs) m = delta v m + movement rs m := by
  simp only [movement,total,List.map_cons,List.sum_cons,delta]
  omega

theorem movement_append (xs ys : List Row) (m : Metric) :
    movement (xs ++ ys) m = movement xs m + movement ys m := by
  induction xs with
  | nil => simp [movement_nil]
  | cons v vs ih => simp only [List.cons_append,movement_cons,ih,Int.add_assoc]

theorem movement_perm (h : xs.Perm ys) (m : Metric) : movement xs m = movement ys m := by
  induction h with
  | nil => rfl
  | cons v _ ih => simp only [movement_cons,ih]
  | swap => simp only [movement_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem finish (s : Cursor) (rs : List Row) :
    (∀ m, (rs.foldl step s).sums m = s.sums m + movement rs m) ∧
    (rs.foldl step s).short = s.short + (rs.filter below).length := by
  induction rs generalizing s with
  | nil => simp [movement_nil]
  | cons v vs ih =>
    obtain ⟨sums,short⟩ := ih (step s v)
    simp only [List.foldl_cons,sums,short,movement_cons]
    constructor
    · intro m
      simp only [step,Int.add_assoc]
    · cases lo : below v <;> simp [step,lo] <;> omega

theorem scanned (rs : List Row) (m : Metric) :
    (scan rs).sums m = movement rs m := by
  simpa [scan] using (finish {} rs).1 m

theorem counted (rs : List Row) : (scan rs).short = (rs.filter below).length := by
  simpa [scan] using (finish {} rs).2

theorem short_iff_zero (rs : List Row) :
    (scan rs).short = 0 ↔
    ∀ v ∈ rs, target v.2.1 = 97 → (counts v).sponsored.toNat ≤ v.2.1.facts.owners := by
  rw [counted,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp only [Bool.not_eq_true,below_iff]

theorem owners_iff : owners rs = true ↔ OwnerOK rs := by
  simp only [owners,OwnerOK,← short_iff_zero,scanned]
  simp [and_assoc]

theorem accounts_iff : accounts rs = true ↔ AccountOK rs := by
  simp [accounts,AccountOK,scanned]

theorem owners_perm (h : xs.Perm ys) : owners xs = owners ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [owners_iff,OwnerOK,movement_perm h,h.mem_iff]

theorem accounts_perm (h : xs.Perm ys) : accounts xs = accounts ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [accounts_iff,AccountOK,movement_perm h]

theorem owners_append (hx : owners xs = true) : owners (xs ++ ys) = owners ys := by
  apply Bool.eq_iff_iff.mpr
  obtain ⟨a,b,c⟩ := owners_iff.mp hx
  simp only [owners_iff,OwnerOK,movement_append,List.forall_mem_append,a,b,c,true_and,
    Int.add_right_inj]
  exact ⟨fun h => ⟨h.1,h.2.1.2,h.2.2⟩,fun h => ⟨h.1,⟨b,h.2.1⟩,h.2.2⟩⟩

theorem accounts_append (hx : accounts xs = true) : accounts (xs ++ ys) = accounts ys := by
  apply Bool.eq_iff_iff.mpr
  have d := accounts_iff.mp hx
  unfold AccountOK at d
  simp only [accounts_iff,AccountOK,movement_append,d,Int.add_right_inj]

theorem owner_limit (ok : owners rs = true) {v : Row} (mem : v ∈ rs)
    (acct : target v.2.1 = 97) : (counts v).sponsored.toNat ≤ v.2.1.facts.owners :=
  (owners_iff.mp ok).2.1 v mem acct

/-- Live-state counts disregard deleted entries. The actual C++ callbacks
    keep the terminal account data and only discard the
    sponsored-object contribution on deletion. -/
def live (v : Row) (m : Metric) : Word :=
  if v.2.1.edit.deleted then 0 else after v m

def Cleared (v : Row) : Prop :=
  v.2.1.edit.deleted = true → target v.2.1 = 97 → noSponsor v.2.1.facts = true

theorem removal (v : Row) (clean : Cleared v) (m : Metric) :
    after v m = live v m := by
  unfold live
  split
  · rename_i deleted
    by_cases acct : target v.2.1 = 97
    · have h := clean deleted acct
      simp only [noSponsor,Bool.not_eq_true',Bool.or_eq_false_iff] at h
      obtain ⟨⟨⟨s,t⟩,u⟩,p⟩ := h
      cases m <;> simp [after,snapshot,counts,deleted,acct,s,t,u,p]
    · cases m <;> simp [after,snapshot,acct,deleted]
  · rfl

theorem live_totals (clean : ∀ v ∈ rs, Cleared v) (m : Metric) :
    total after rs m = total live rs m := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro v mem
  rw [removal v (clean v mem)]

def gap (side : Row → Metric → Word) (rs : List Row) (m n : Metric) :=
  total side rs m - total side rs n

theorem gap_iff (clean : ∀ v ∈ rs, Cleared v) (m n : Metric) :
    movement rs m = movement rs n ↔ gap live rs m n = gap before rs m n := by
  simp only [movement,live_totals clean,gap]
  omega

theorem preserved (clean : ∀ v ∈ rs, Cleared v) (own : owners rs = true)
    (rel : accounts rs = true) :
    gap live rs .sponsored .sponsoring = gap before rs .sponsored .sponsoring ∧
    gap live rs .objects .sponsored = gap before rs .objects .sponsored ∧
    gap live rs .accounts .presence = gap before rs .accounts .presence := by
  obtain ⟨lhs,_,rhs⟩ := owners_iff.mp own
  exact ⟨(gap_iff clean ..).mp lhs,(gap_iff clean ..).mp rhs,
    (gap_iff clean ..).mp (accounts_iff.mp rel)⟩

theorem cleanup_implies {r : Activation.Rules}
    (active : InvariantCleanup.enforce r = true)
    (ok : InvariantCleanup.cleanup r (rs.map fun v => v.2.1) = true)
    (typed : ∀ v ∈ rs, InvariantCleanup.typeOK v.2.1 = true)
    (previous : ∀ v ∈ rs, v.2.1.edit.deleted = true → v.2.1.edit.before.isSome = true) :
    ∀ v ∈ rs, Cleared v := by
  intro v mem deleted account
  have gone := (InvariantCleanup.removed_iff (previous v mem) (typed v mem)).mpr ⟨deleted,account⟩
  exact (InvariantCleanup.absent_objects active ok (List.mem_map_of_mem mem) gone).2.2.1

def Balanced (values : Metric → Int) : Prop :=
  values .sponsored = values .sponsoring ∧ values .objects = values .sponsored ∧
    values .accounts = values .presence

def full (frame : Metric → Int) (side : Row → Metric → Word) (rs : List Row) (m : Metric) :=
  frame m + total side rs m

theorem joint_iff (frame : Metric → Int) (clean : ∀ v ∈ rs, Cleared v)
    (initial : Balanced (full frame before rs)) :
    (owners rs = true ∧ accounts rs = true) ↔
      Balanced (full frame live rs) ∧
      ∀ v ∈ rs, target v.2.1 = 97 → (counts v).sponsored.toNat ≤ v.2.1.facts.owners := by
  simp only [owners_iff,accounts_iff,OwnerOK,AccountOK,gap_iff clean,gap]
  simp only [Balanced,full] at initial ⊢
  constructor
  · rintro ⟨⟨a,b,c⟩,d⟩
    exact ⟨by omega,b⟩
  · rintro ⟨h,b⟩
    exact ⟨⟨by omega,b,by omega⟩,by omega⟩

theorem defaults :
    owners [] = true ∧ accounts [] = true ∧
    escrowReserve none = 1 ∧ escrowReserve (some 500) = 1 ∧
    escrowReserve (some 501) = 2 ∧
    weight 128 true {prices := 5} = 1 ∧ weight 128 true {prices := 6} = 2 ∧
    weight 83 true {flags := 0, signers := 32} = 34 ∧
    weight 83 true {flags := 0x10000, signers := 32} = 1 ∧
    weight 145 true {proposedType := 71} = 10 ∧ weight 145 true {} = 5 ∧
    weight 114 false {high := true, low := true} = 2 := by decide

end XRPL.InvariantSponsor
