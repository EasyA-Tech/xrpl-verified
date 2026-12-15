import NativeSupply

/-! Derive the projected change list by comparing the same watched locations
    in the old and new state. Unchanged rows form an explicit shared frame. -/
namespace XRPL.JointJournal
open NativeMix (World)
open EscrowTrace (Roster)
open Accounting (Entry Change oldEntries newEntries clean held change erase insertEntry cap)
open SHAMap (Key)

inductive Slot where
  | account (n : Nat)
  | escrow (k : Key)
  | channel (k : Key)

def slots (r : Roster) := r.people.map Slot.account ++
  (r.keys.map Slot.escrow ++ r.keys.map Slot.channel)

def atSlot (s : World) : Slot → Option Entry
  | .account n => (s.core.accounts n).map fun a => .account a.balance
  | .escrow k => (s.core.escrows k).map fun a => .escrow (some a.amount)
  | .channel k => (s.lines k).map fun l => .channel l.funds l.paid

def list (r : Roster) (s : World) := (slots r).filterMap (atSlot s)

def finish : Entry → Entry
  | .account _ => .account 0
  | x => x

def edit : Option Entry → Option Entry → Option Change
  | none, none => none
  | none, some y => some (insertEntry y)
  | some x, none => some (erase x (finish x))
  | some x, some y => if x = y then none else some (change x y)

def keep : Option Entry → Option Entry → Option Entry
  | some x,some y => if x = y then some x else none
  | _,_ => none

def changes (s t : World) (xs : List Slot) :=
  xs.filterMap fun k => edit (atSlot s k) (atSlot t k)
def frame (s t : World) (xs : List Slot) :=
  xs.filterMap fun k => keep (atSlot s k) (atSlot t k)

variable {s t : World} {r : Roster} {xs : List Slot}
  {x y : Option Entry} {c : Change} {k : Slot}

theorem keys_unique (r : Roster) : (slots r).Nodup := by
  have d := r.distinct
  have u := r.unique
  unfold List.Nodup at *
  simp [slots,List.pairwise_append,List.pairwise_map,ne_eq,d,u]
  rintro _ _ _ (⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;> simp

theorem total_list {α : Type} (read : α → Option Entry) (xs : List α) :
    Accounting.total (xs.filterMap read) =
      (xs.map fun i => ((read i).map held).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases h : read k <;> simp [List.filterMap_cons,h,Accounting.total,ih]

theorem liquid (s : World) (r : Roster) :
    Accounting.total ((r.people.map Slot.account).filterMap (atSlot s)) =
      NativeMix.liquid r s := by
  rw [total_list,List.map_map]
  unfold NativeMix.liquid
  congr 1
  apply List.map_congr_left
  intro n _
  cases h : s.core.accounts n <;> simp [Function.comp,atSlot,NativeMix.drops,held,h]

theorem total (r : Roster) (s : World) :
    Accounting.total (list r s) = NativeMix.total r s := by
  simp only [list,slots,List.filterMap_append,Accounting.total_append,liquid,
    NativeMix.total,Int.add_assoc]
  congr 1
  congr 1
  · rw [total_list,List.map_map]
    unfold NativeMix.escrowed
    congr 1
    apply List.map_congr_left
    intro k _
    cases hit : s.core.escrows k <;>
      simp [Function.comp,atSlot,EscrowTrace.held,SharedLedger.escrowView,hit,held]
  · rw [total_list,List.map_map]
    unfold NativeMix.reserved
    congr 1
    apply List.map_congr_left
    intro k _
    cases hit : s.lines k <;> simp [Function.comp,atSlot,NativeMix.locked,hit,held,ChannelLedger.held]

theorem comparison (s t : World) (xs : List Slot) :
    (xs.filterMap (atSlot s)).Perm (oldEntries (changes s t xs) ++ frame s t xs) ∧
    (xs.filterMap (atSlot t)).Perm (newEntries (changes s t xs) ++ frame s t xs) := by
  induction xs with
  | nil => exact ⟨.nil,.nil⟩
  | cons k xs ih =>
    have pre : ∀ v, (k :: xs).filterMap (atSlot v) =
        (atSlot v k).toList ++ xs.filterMap (atSlot v) := by
      intro v
      cases h : atSlot v k <;> simp [List.filterMap_cons,h]
    have step : changes s t (k :: xs) =
        (edit (atSlot s k) (atSlot t k)).toList ++ changes s t xs := by
      unfold changes
      rw [List.filterMap_cons]
      cases edit (atSlot s k) (atSlot t k) <;> rfl
    have rest : frame s t (k :: xs) =
        (keep (atSlot s k) (atSlot t k)).toList ++ frame s t xs := by
      unfold frame
      rw [List.filterMap_cons]
      cases keep (atSlot s k) (atSlot t k) <;> rfl
    rw [pre,pre,step,rest]
    cases atSlot s k with
    | none =>
      cases atSlot t k with
      | none => exact ih
      | some b => exact ⟨ih.1,.cons _ ih.2⟩
    | some a =>
      cases atSlot t k with
      | none => exact ⟨.cons _ ih.1,ih.2⟩
      | some b =>
        by_cases eq : a = b
        · subst b
          simp only [edit,keep,if_true,Option.toList_none,Option.toList_some,List.nil_append,
            List.singleton_append]
          exact ⟨(List.Perm.cons _ ih.1).trans List.perm_middle.symm,
            (List.Perm.cons _ ih.2).trans List.perm_middle.symm⟩
        · simp only [edit,keep,if_neg eq,Option.toList_none,Option.toList_some,List.nil_append,
            List.singleton_append]
          exact ⟨.cons _ ih.1,.cons _ ih.2⟩


def inBounds (x : Option Entry) :=
  0 ≤ (x.map held).getD 0 ∧ (x.map held).getD 0 ≤ cap

def Valid (r : Roster) (s : World) :=
  ∀ k ∈ slots r, inBounds (atSlot s k)

theorem clean_edit (ok : edit x y = some c) :
    c.before = x ∧ Accounting.liveAfter c = y ∧ clean c = true ∧
    Accounting.credit c = (y.map held).getD 0 := by
  cases x with
  | none =>
    cases y with
    | none => contradiction
    | some b =>
      cases ok
      cases b <;> simp [clean,insertEntry,Accounting.liveAfter,Accounting.credit,held]
  | some a =>
    cases y with
    | none =>
      cases ok
      cases a <;> simp [finish,erase,clean,Accounting.liveAfter,Accounting.credit]
    | some b =>
      by_cases eq : a = b
      · simp [edit,eq] at ok
      rw [edit,if_neg eq] at ok
      cases ok
      cases b <;> simp [change,clean,Accounting.liveAfter,Accounting.credit,held]

theorem account (h : inBounds (some x')) : Accounting.accountOK x' = true := by
  cases x' <;> simp [Accounting.accountOK]
  simpa [inBounds,held] using h

theorem balances (a : inBounds x) (b : inBounds y) (ok : edit x y = some c) :
    Accounting.balancesOK c = true ∧ Accounting.bounded c := by
  obtain ⟨before,after,cleared,value⟩ := clean_edit ok
  have src : (c.before.map Accounting.accountOK).getD true = true := by
    rw [before]
    cases x with
    | none => rfl
    | some prev => exact account a
  have dst : Accounting.accountOK c.after = true := by
    rw [← after,Accounting.liveAfter] at b
    cases hd : c.deleted with
    | false =>
      simp only [hd,Bool.false_eq_true,if_false] at b
      exact account b
    | true =>
      rw [Accounting.clean,hd] at cleared
      cases e : c.after <;> simp [e,Accounting.accountOK] at cleared ⊢
      simp [cleared,cap]
  refine ⟨by simp [Accounting.balancesOK,src,dst],?_⟩
  rw [Accounting.bounded,Accounting.debit,before,value]
  unfold inBounds at a b
  unfold cap at *
  omega

theorem entries (before : Valid r s) (after : Valid r t)
    (mem : c ∈ changes s t (slots r)) :
    clean c = true ∧ Accounting.balancesOK c = true ∧ Accounting.bounded c := by
  obtain ⟨slot,here,ok⟩ := List.mem_filterMap.mp mem
  exact ⟨(clean_edit ok).2.2.1,balances (before slot here) (after slot here) ok⟩

theorem accumulation (before : Valid r s) (after : Valid r t)
    (room : (slots r).length < 2^64) :
    Accounting.intermediatesSafe 0 (changes s t (slots r)) := by
  apply Accounting.accumulator_safe
  · exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) room
  · exact fun _ h => (entries before after h).2.2

def state (r : Roster) (other : Int) (s : World) : Accounting.State :=
  ⟨list r s,NativeMix.total r s + other⟩

theorem valid_move {p : EscrowTrace.Scheme} {f a : Int} (h : NativeMoves.Move p r s f t)
    (before : Valid r s) (after : Valid r t) (small : f < cap) (budget : f ≤ a) :
    Accounting.accepts (changes s t (slots r)) f a = true := by
  obtain ⟨left,right⟩ := comparison s t (slots r)
  obtain ⟨pos,eq⟩ := NativeMoves.ledger h
  rw [← total,← total] at eq
  unfold list at eq
  rw [Accounting.total_perm left,Accounting.total_perm right,
      Accounting.total_append,Accounting.total_append] at eq
  exact (Accounting.accepts_iff ..).mpr ⟨pos,small,budget,by omega,
      List.all_eq_true.mpr (fun _ m => (entries before after m).2.1),
      List.all_eq_true.mpr (fun _ m => (entries before after m).1)⟩

theorem projected {p : EscrowTrace.Scheme} {f auth : Int}
    (move : NativeMoves.Move p r s f t) (before : Valid r s) (after : Valid r t)
    (small : f < cap) (budget : f ≤ auth) (other : Int) :
    Accounting.Commit (state r other s) (state r other t) f auth := by
  obtain ⟨left,right⟩ := comparison s t (slots r)
  have eq := (NativeMoves.ledger move).2
  refine .apply (changes s t (slots r)) (frame s t (slots r)) left right
    (valid_move move before after small budget) ?_
  simp only [state]
  omega


theorem deletion (n : Int) :
    edit (some (.account n)) none = some (erase (.account n) (.account 0)) := rfl

theorem deletion_handler (a : AccountDelete.Apply) :
    edit (some (.account a.srcAccount.balance)) none =
      some (erase (.account a.srcAccount.balance) (.account (AccountDelete.effect a).erased.balance)) := by
  simp [edit,finish,AccountDelete.effect]

/-- Group authorizations and actual fees in the same order as the moves. -/
inductive ValidPath (p : EscrowTrace.Scheme) (r : Roster) :
    World → List Int → List Int → World → Prop where
  | empty (s : World) (ok : Valid r s) : ValidPath p r s [] [] s
  | next {s t u : World} {f a : Int} {fs as : List Int}
    (move : NativeMoves.Move p r s f t)
    (fits : f < cap) (auth : f ≤ a) (before : Valid r s)
    (tail : ValidPath p r t fs as u) : ValidPath p r s (f::fs) (a::as) u

variable {p : EscrowTrace.Scheme} {fs auth : List Int}

theorem sides (path : ValidPath p r s fs auth t) :
    Valid r s ∧ Valid r t ∧ NativeMoves.Path p r s fs t ∧ fs.length = auth.length := by
  induction path with
  | empty _ ok => exact ⟨ok,ok,.nil _,rfl⟩
  | next h _ _ ok _ ih =>
    exact ⟨ok,ih.2.1,.cons h ih.2.2.1,by simp [ih.2.2.2]⟩

theorem trace (path : ValidPath p r s fs auth t) (other : Int) :
    Accounting.Trace (state r other s) (state r other t) fs.sum auth.sum := by
  induction path with
  | empty => exact .empty _
  | next move small budget ok tail ih =>
    exact .next (projected move ok (sides tail).1 small budget other) ih

theorem complete (path : ValidPath p r s fs auth t) (other : Int) :
    0 ≤ fs.sum ∧ fs.sum ≤ auth.sum ∧
    Accounting.total (list r t) + fs.sum = Accounting.total (list r s) ∧
    (state r other t).headerDrops + fs.sum = (state r other s).headerDrops :=
  let h := Accounting.trace_accounting (trace path other)
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩


open NativeExample (roster scheme start s1 s2 s3 s4 s5 s6 s7)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem example_states : Valid roster start ∧ Valid roster s1 ∧ Valid roster s2 ∧ Valid roster s3 ∧
    Valid roster s4 ∧ Valid roster s5 ∧ Valid roster s6 ∧ Valid roster s7 := by
  have nil : (Slot → True) ↔ True := iff_true_intro (fun _ => True.intro)
  simp only [nil,Valid,slots,roster,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,inBounds]
  repeat' apply And.intro
  all_goals decide

theorem example_path :
    ValidPath scheme roster start [0,0,2,0,0,0,0] [0,0,2,0,0,0,0] s7 := by
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := example_states
  have feeOK : NativeMoves.Move scheme roster s2 2 s3 :=
    .fee (a := NativeExample.sender 270 3) rfl (by decide) (by decide) (by decide) (by decide)
  exact .next (.localStep NativeExample.lock_ok) (by decide) (by decide) v0
    (.next (.localStep NativeExample.issue_ok) (by decide) (by decide) v1
    (.next feeOK (by decide) (by decide) v2
    (.next (.localStep NativeExample.redeem_ok) (by decide) (by decide) v3
    (.next (.channelStep NativeExample.pay_ok) (by decide) (by decide) v4
    (.next (.localStep NativeExample.finish_ok) (by decide) (by decide) v5
    (.next (.channelStep NativeExample.close_ok) (by decide) (by decide) v6 (.empty _ v7)))))))

theorem example_trace :
    Accounting.Trace (state roster 0 start) (state roster 0 s7) 2 2 :=
  trace example_path 0

end XRPL.JointJournal
