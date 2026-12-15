import FreezeLines

/-! Ordered trust-line balance observations and extraction of the per-Issue
    sender and receiver vectors consumed by TransfersNotFrozen. -/
namespace XRPL.FreezeGroups
open FreezeLines
open InvariantCleanup (source target)

structure Leg where
  line : Line
  endpoint : ID
  sender : Bool
  owes : Bool
  deriving DecidableEq

def pre (x : Row) : Int := if (source x.1).isSome then x.2.prior else 0
def post (x : Row) : Int := if x.1.edit.deleted then 0 else x.2.line.balance

def highLeg (x : Row) : Leg :=
  ⟨x.2.line,x.2.line.high,decide (post x < pre x),decide (0 < pre x ∨ 0 < post x)⟩

def lowLeg (x : Row) : Leg :=
  ⟨x.2.line,x.2.line.low,decide (pre x < post x),decide (pre x < 0 ∨ post x < 0)⟩

def emit (x : Row) : List Leg :=
  if target x.1 == 0x72 && (source x.1).all (· == 0x72) then
    if post x - pre x == 0 then [] else [highLeg x,lowLeg x]
  else []

def Changed (x : Row) : Prop :=
  target x.1 = 114 ∧ (source x.1 = none ∨ source x.1 = some 114) ∧ post x ≠ pre x

def legs (xs : List Row) := xs.flatMap emit

variable {xs : List Row} {x : Row} {ls : List Leg} {b c : Leg}

theorem fresh (h : source x.1 = none) : pre x = 0 := by simp [pre,h]
theorem erased (h : x.1.edit.deleted = true) : post x = 0 := by simp [post,h]

theorem emit_iff : emit x ≠ [] ↔ Changed x := by
  unfold emit Changed
  cases h : source x.1 <;> simp [Option.all] <;> omega

theorem emit_pair (chg : Changed x) : emit x = [highLeg x,lowLeg x] := by
  have ne : post x - pre x ≠ 0 := by have := chg.2.2; omega
  rcases chg with ⟨tag,h | h,_⟩ <;> simp [emit,tag,h,ne,Option.all]

theorem mem_legs :
    b ∈ legs xs ↔ ∃ x ∈ xs, Changed x ∧ (b = highLeg x ∨ b = lowLeg x) := by
  simp only [legs,List.mem_flatMap]
  constructor
  · rintro ⟨y,mem,h⟩
    have chg := emit_iff.mp (List.ne_nil_of_mem h)
    rw [emit_pair chg] at h
    exact ⟨y,mem,chg,by simpa using h⟩
  · rintro ⟨y,mem,chg,h⟩
    exact ⟨y,mem,by simpa [emit_pair chg] using h⟩

theorem append_legs (ys : List Row) : legs (xs ++ ys) = legs xs ++ legs ys := by
  simp [legs]

theorem changed_direction (h : Changed x) :
    (highLeg x).sender = !(lowLeg x).sender := by
  have ne := h.2.2
  by_cases hlt : post x < pre x
  · have hgt : ¬pre x < post x := by omega
    simp [highLeg,lowLeg,hlt,hgt]
  · have hgt : pre x < post x := by omega
    simp [highLeg,lowLeg,hlt,hgt]

theorem at_least_one_issuer (h : Changed x) :
    (highLeg x).owes = true ∨ (lowLeg x).owes = true := by
  have ne := h.2.2
  simp [highLeg,lowLeg]
  omega

theorem both_issuers_iff :
    ((highLeg x).owes = true ∧ (lowLeg x).owes = true) ↔
    (pre x < 0 ∧ 0 < post x) ∨ (post x < 0 ∧ 0 < pre x) := by
  simp [highLeg,lowLeg]
  omega

/-- The map compares XRP issues without looking at the account. Keep the
    original endpoint on the first record, even in this equivalence class. -/
abbrev Issue := Currency × ID
def key (l : Leg) : Issue :=
  (l.line.currency,if l.line.currency == 0 then 0 else l.endpoint)

theorem same_key :
    key b = key c ↔ b.line.currency = c.line.currency ∧
      (b.line.currency = 0 ∨ b.endpoint = c.endpoint) := by
  simp only [key,Prod.mk.injEq,beq_iff_eq]
  by_cases h : b.line.currency = c.line.currency
  · by_cases hz : c.line.currency = 0#160 <;> simp [h,hz]
  · simp [h]

def heads : List Leg → List Leg
  | [] => []
  | a :: tail => a :: (heads tail).filter (fun y => key y != key a)

def First (ls : List Leg) (b : Leg) : Prop :=
  ∃ us vs, ls = us ++ b :: vs ∧ ∀ z ∈ us, key z ≠ key b

theorem head_find :
    b ∈ heads ls ↔ ls.find? (fun z => key z == key b) = some b := by
  induction ls with
  | nil => simp [heads]
  | cons a ls ih =>
    rw [heads,List.mem_cons,List.mem_filter,ih,List.find?_cons]
    by_cases h : key a = key b
    · simp [h,eq_comm]
    · have ne : b ≠ a := by rintro rfl; exact h rfl
      have neq : (key a == key b) = false := by simpa using h
      simp [neq,Ne.symm h,ne]

theorem head_iff : b ∈ heads ls ↔ First ls b := by
  simp [head_find,List.find?_eq_some_iff_append,First]

theorem unique_head (hb : b ∈ heads ls) (hc : c ∈ heads ls) (h : key b = key c) : b = c := by
  have hf := head_find.mp hb
  rw [h,head_find.mp hc] at hf
  exact (Option.some.inj hf).symm

theorem head_exists (mem : b ∈ ls) : ∃ a ∈ heads ls, key a = key b := by
  have hh : (ls.find? (fun z => key z == key b)).isSome = true :=
    List.find?_isSome.mpr ⟨b,mem,by simp⟩
  cases hf : ls.find? (fun z => key z == key b) with
  | none => simp [hf] at hh
  | some a =>
    have h : key a = key b := by simpa using List.find?_some hf
    exact ⟨a,head_find.mpr (by rw [h]; exact hf),h⟩

theorem distinct_groups (ls : List Leg) : ((heads ls).map key).Nodup := by
  induction ls with
  | nil => simp [heads]
  | cons a ls ih =>
    rw [heads,List.map_cons,List.nodup_cons]
    constructor
    · simp only [List.mem_map,List.mem_filter,bne_iff_ne]
      rintro ⟨_,⟨_,h⟩,e⟩
      exact h e
    · exact ih.sublist ((List.filter_sublist).map key)

structure Changes where
  senders : List Leg := []
  receivers : List Leg := []
  hasIssuer : Bool := false

def record (g : Changes) (a : Leg) : Changes :=
  if a.sender then
    {g with senders := g.senders ++ [a], hasIssuer := g.hasIssuer || a.owes}
  else
    {g with receivers := g.receivers ++ [a], hasIssuer := g.hasIssuer || a.owes}

def members (ls : List Leg) (k : Issue) := ls.filter fun z => key z == k

def collect (ls : List Leg) (k : Issue) := (members ls k).foldl record ({} : Changes)

theorem fold_projection (ls : List Leg) (g : Changes) :
    ls.foldl record g =
      ⟨g.senders ++ ls.filter Leg.sender, g.receivers ++ ls.filter (!·.sender),
        g.hasIssuer || ls.any Leg.owes⟩ := by
  induction ls generalizing g with
  | nil => simp
  | cons a ls ih =>
    rw [List.foldl_cons,ih]
    cases h : a.sender <;> simp [record,h,Bool.or_assoc]

theorem projection (ls : List Leg) (k : Issue) :
    collect ls k =
      ⟨(members ls k).filter Leg.sender, (members ls k).filter (!·.sender),
        (members ls k).any Leg.owes⟩ := by
  simp [collect,fold_projection]

variable {k : Issue}

theorem mem_members : b ∈ members ls k ↔ b ∈ ls ∧ key b = k := by simp [members]

theorem mem_senders :
    b ∈ (collect ls k).senders ↔ b ∈ ls ∧ key b = k ∧ b.sender = true := by
  simp [projection,mem_members,and_assoc]

theorem mem_receivers :
    b ∈ (collect ls k).receivers ↔ b ∈ ls ∧ key b = k ∧ b.sender = false := by
  simp [projection,mem_members,and_assoc]

theorem mem_vectors :
    b ∈ (collect ls k).senders ++ (collect ls k).receivers ↔ b ∈ ls ∧ key b = k := by
  rw [List.mem_append,mem_senders,mem_receivers]
  cases b.sender <;> simp

theorem has_issuer :
    (collect ls k).hasIssuer = true ↔ ∃ z ∈ ls, key z = k ∧ z.owes = true := by
  simp [projection,mem_members,and_assoc]

/-- The sign observations after effective zero substitution and subtraction.
    This interface also admits direct observations of rounded arithmetic. -/
structure Signs where
  before : Int
  after : Int
  delta : Int

def signEmit (x : Row) (s : Signs) : List Leg :=
  if target x.1 == 0x72 && (source x.1).all (· == 0x72) then
    if s.delta == 0 then []
    else [⟨x.2.line,x.2.line.high,decide (s.delta < 0),decide (0 < s.before ∨ 0 < s.after)⟩,
          ⟨x.2.line,x.2.line.low,decide (-s.delta < 0),decide (s.before < 0 ∨ s.after < 0)⟩]
  else []

def Aligned (x : Row) (s : Signs) : Prop :=
  s.before = (pre x).sign ∧ s.after = (post x).sign ∧ s.delta = (post x - pre x).sign

theorem compare_sign (i : Int) :
    (i.sign = 0 ↔ i = 0) ∧ (i.sign < 0 ↔ i < 0) ∧ (0 < i.sign ↔ 0 < i) := by
  by_cases lt : i < 0
  · rw [Int.sign_eq_neg_one_of_neg lt]
    omega
  by_cases gt : 0 < i
  · rw [Int.sign_eq_one_of_pos gt]
    omega
  have z : i = 0 := by omega
  simp [z]

theorem emit_observed {s : Signs} (agree : Aligned x s) : signEmit x s = emit x := by
  obtain ⟨h0,h1,h2⟩ := agree
  have eq : ((post x - pre x).sign == 0) = ((post x - pre x) == 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,(compare_sign _).1]
  have neg : (post x - pre x).sign < 0 ↔ post x < pre x := by
    rw [(compare_sign _).2.1]
    omega
  have pos : -(post x - pre x).sign < 0 ↔ pre x < post x := by
    have h := (compare_sign (post x - pre x)).2.2
    omega
  simp only [signEmit,emit,lowLeg,highLeg,h0,h1,h2,eq,neg,pos,
    (compare_sign (pre x)).2.1,(compare_sign (post x)).2.1,
    (compare_sign (pre x)).2.2,(compare_sign (post x)).2.2]

def signLegs (log : List (Row × Signs)) : List Leg :=
  log.flatMap fun p => signEmit p.1 p.2

theorem observed_projection {log : List (Row × Signs)}
    (align : ∀ p ∈ log, Aligned p.1 p.2) : signLegs log = legs (log.map Prod.fst) := by
  induction log with
  | nil => rfl
  | cons p tail ih =>
    have h := emit_observed (align p (by simp))
    have t := ih (fun q m => align q (List.mem_cons_of_mem _ m))
    unfold signLegs legs at t ⊢
    simp only [List.flatMap_cons,List.map_cons,h,t]

end XRPL.FreezeGroups
