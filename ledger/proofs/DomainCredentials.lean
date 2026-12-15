import Std

/-! Decoded issuer and credential type. The set comparator compares the
    big-endian issuer first and the unsigned byte string lexicographically. -/
namespace XRPL.DomainCredentials

abbrev Credential := Fin (2^160) × List (Fin 256)
abbrev Rules := List Credential
def limit : Nat := 10

local instance : Std.Irrefl (fun a b : Fin 256 => a < b) := ⟨by intro x; omega⟩
local instance : Std.Asymm (fun a b : Fin 256 => a < b) := ⟨by intro a b; omega⟩
local instance : Std.Antisymm (fun a b : Fin 256 => ¬ a < b) := ⟨by intro a b; omega⟩
local instance : Std.Total (fun a b : Fin 256 => ¬ a < b) := ⟨by intro a b; omega⟩
local instance : Trans (fun a b : Fin 256 => ¬ a < b) (fun a b : Fin 256 => ¬ a < b)
    (fun a b : Fin 256 => ¬ a < b) := ⟨by intro a b c; omega⟩

def Earlier (a b : Credential) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
def le (a b : Credential) := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

def ordered (xs : Rules) := xs.mergeSort le

/-- The set may be represented in any order while inserting. A repeated
    pair aborts the scan before any more items are read. -/
def insertAll (seen : Rules) : Rules → Option Rules
  | [] => some seen
  | x :: xs => if x ∈ seen then none else insertAll (x :: seen) xs

def makeSorted (xs : Rules) := ((insertAll [] xs).map ordered).getD []

def Good (xs : Rules) : Prop := xs ≠ [] ∧ xs.length ≤ limit ∧ xs.Pairwise Earlier

structure Status where
  size : Nat
  unique : Bool
  sorted : Bool
  deleted : Bool

def inspect (xs : Rules) (deleted : Bool) : Status :=
  let s := makeSorted xs
  ⟨xs.length,!s.isEmpty,!s.isEmpty && s == xs,deleted⟩

def pass (s : Status) :=
  if s.size = 0 then false
  else if s.size > limit then false
  else if !s.unique then false
  else if !s.sorted then false
  else true

variable {a b : Credential} {xs ys : Rules}

theorem lex_iff : le a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  simp [le]

theorem non_strict : le a b = true ↔ Earlier a b ∨ a = b := by
  rw [lex_iff,Earlier]
  constructor
  · rintro (lt|⟨eq,ord⟩)
    · exact .inl (.inl lt)
    by_cases back : b.2 ≤ a.2
    · exact .inr (Prod.ext eq (List.le_antisymm ord back))
    exact .inl (.inr ⟨eq,List.not_le.mp back⟩)
  rintro ((lt|⟨eq,lt⟩)|rfl)
  · exact .inl lt
  · exact .inr ⟨eq,List.le_of_lt lt⟩
  exact .inr ⟨rfl,(List.le_total _ _).elim id id⟩

theorem le_trans (x y z : Credential) (p : le x y = true) (q : le y z = true) :
    le x z = true := by
  rw [lex_iff] at *
  rcases p with p|⟨h,p⟩ <;> rcases q with q|⟨i,q⟩
  · left; omega
  · left; omega
  · left; omega
  exact .inr ⟨h.trans i,List.le_trans p q⟩

theorem total (x y : Credential) : (le x y || le y x) = true := by
  rw [Bool.or_eq_true,lex_iff,lex_iff]
  by_cases d : x.1 = y.1
  · simp [d]; exact List.le_total _ _
  rcases show x.1 < y.1 ∨ y.1 < x.1 by omega with h|h
  · exact .inl (.inl h)
  exact .inr (.inl h)

theorem antisymm (x y : Credential) (p : le x y = true) (q : le y x = true) : x = y := by
  rw [lex_iff] at *
  rcases p with p|⟨h,p⟩ <;> rcases q with q|⟨i,q⟩
  · omega
  · omega
  · omega
  exact Prod.ext h (List.le_antisymm p q)

theorem perm (xs : Rules) : (ordered xs).Perm xs := List.mergeSort_perm _ _

theorem sorted (xs : Rules) :
    (ordered xs).Pairwise (fun x y => le x y = true) :=
  List.sorted_mergeSort le_trans total xs

theorem canonical (sortedXs : xs.Pairwise (fun x y => le x y = true)) (p : xs.Perm ys) :
    ordered ys = xs :=
  List.Perm.eq_of_sorted (fun x y _ _ => antisymm x y) (sorted _) sortedXs
    ((perm ys).trans p.symm)

theorem invariant (p : xs.Perm ys) : ordered xs = ordered ys :=
  (canonical (sorted xs) ((perm xs).trans p)).symm

theorem inserted (seen : Rules) (xs : Rules) :
    insertAll seen xs =
      if xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen then some (xs.reverse ++ seen) else none := by
  induction xs generalizing seen with
  | nil => simp [insertAll]
  | cons a as ih =>
    simp only [insertAll,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nodup_cons,List.forall_mem_cons,List.mem_cons,not_or]
    by_cases hit : a ∈ seen
    · simp [hit]
    simp [hit]
    congr 1
    apply propext
    rw [List.nodup_cons,List.forall_mem_cons]
    simp only [hit,not_false_eq_true,true_and]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨⟨fun m => (h a m).1 rfl,n⟩,fun x m => (h x m).2⟩
    rintro ⟨⟨no,n⟩,h⟩
    exact ⟨n,fun x m => ⟨fun eq => no (eq ▸ m),h x m⟩⟩

theorem sorting (xs : Rules) :
    makeSorted xs = if xs.Nodup then ordered xs else [] := by
  have eq : ordered xs.reverse = ordered xs := invariant (List.reverse_perm _)
  by_cases unique : xs.Nodup <;> simp [makeSorted,inserted,unique,eq]

theorem earlier_ne (h : Earlier a b) : a ≠ b := by
  rintro rfl
  rcases h with h|h
  · omega
  exact List.lt_irrefl _ h.2

theorem strict_nodup (h : xs.Pairwise Earlier) : xs.Nodup :=
  h.imp earlier_ne

theorem strict_sort (u : xs.Nodup) : (ordered xs).Pairwise Earlier := by
  have clean := (perm xs).nodup_iff.mpr u
  exact (sorted xs).imp₂ (fun _ _ leq ne => (non_strict.mp leq).resolve_right ne) clean

theorem sorted_identity (h : xs.Pairwise Earlier) : makeSorted xs = xs := by
  rw [sorting,if_pos (strict_nodup h)]
  exact canonical (h.imp (fun p => non_strict.mpr (.inl p))) (List.Perm.refl _)

theorem empty_iff : makeSorted xs = [] ↔ xs = [] ∨ ¬xs.Nodup := by
  rw [sorting]
  by_cases unique : xs.Nodup
  · rw [if_pos unique]
    constructor
    · intro eq
      have h := perm xs
      rw [eq] at h
      exact Or.inl h.symm.eq_nil
    rintro (rfl|bad)
    · simp [ordered]
    exact (bad unique).elim
  simp [unique]

theorem unique_iff (del : Bool) :
    (inspect xs del).unique = true ↔ xs ≠ [] ∧ xs.Nodup := by
  simp [inspect,empty_iff]

theorem sorted_iff (del : Bool) :
    (inspect xs del).sorted = true ↔ xs ≠ [] ∧ xs.Pairwise Earlier := by
  simp only [inspect,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨u,eq⟩
    have yes := (unique_iff (xs := xs) del).mp u
    rw [sorting,if_pos yes.2] at eq
    exact ⟨yes.1,eq ▸ strict_sort yes.2⟩
  rintro ⟨ne,h⟩
  exact ⟨(unique_iff (xs := xs) del).mpr ⟨ne,strict_nodup h⟩,sorted_identity h⟩

theorem pass_iff (del : Bool) : pass (inspect xs del) = true ↔ Good xs := by
  have p : pass (inspect xs del) = true ↔ (inspect xs del).size ≠ 0 ∧
      (inspect xs del).size ≤ limit ∧ (inspect xs del).unique = true ∧
        (inspect xs del).sorted = true := by simp [pass]
  rw [p,unique_iff,sorted_iff]
  simp only [inspect,Ne,List.length_eq_zero_iff,Good]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2⟩,fun h =>
    ⟨h.1,h.2.1,⟨h.1,strict_nodup h.2.2⟩,h.1,h.2.2⟩⟩

theorem good_unique (left : Good xs) (right : Good ys) (same : xs.Perm ys) : xs = ys := by
  have h := invariant same
  rw [← sorted_identity left.2.2,← sorted_identity right.2.2,sorting,sorting,
      if_pos (strict_nodup left.2.2),if_pos (strict_nodup right.2.2)]
  exact h

theorem canonical_good (h : xs ≠ []) (size : xs.length ≤ limit) (unique : xs.Nodup) :
    Good (makeSorted xs) := by
  rw [sorting,if_pos unique]
  have hw : (ordered xs).length = xs.length := (perm xs).length_eq
  exact ⟨fun z => h ((perm xs).symm.trans (z ▸ List.Perm.refl _)).eq_nil,
    hw ▸ size,strict_sort unique⟩

theorem same_issuer (h : a.1 = b.1) : Earlier a b ↔ a.2 < b.2 := by
  simp [Earlier,h]

theorem same_type (h : a.2 = b.2) : Earlier a b ↔ a.1 < b.1 := by
  simp [Earlier,h,List.lt_irrefl]

theorem canonical_or_empty (xs : Rules) :
    makeSorted (makeSorted xs) = makeSorted xs := by
  by_cases u : xs.Nodup
  · apply sorted_identity
    rw [sorting,if_pos u]
    exact strict_sort u
  have z := (empty_iff (xs := xs)).mpr (.inr u)
  rw [z]
  exact sorted_identity .nil

/-- Iterating the sorted set compares each credential to the source at
    the running index. The caller rejects an empty set separately. -/
def loop (input : Rules) (i : Nat) : Rules → Bool
  | [] => true
  | pair :: rest =>
    if input[i]? == some pair then loop input (i+1) rest else false

theorem loop_iff (input : Rules) (i : Nat) (items : Rules)
    (len : items.length = (input.drop i).length) :
    loop input i items = true ↔ items = input.drop i := by
  induction items generalizing i with
  | nil =>
    have eq := List.length_eq_zero_iff.mp len.symm
    simp [loop,eq]
  | cons a tail ih =>
    have next : tail.length = (input.drop (i+1)).length := by
      rw [← List.tail_drop,List.length_tail,← len]
      simp
    rw [loop,← List.head?_drop]
    have app := ih _ next
    rw [← List.tail_drop] at app
    cases h : input.drop i <;> simp [h] at app ⊢
    exact and_congr eq_comm app

theorem loop_sorted (xs : Rules) (d : Bool) : (inspect xs d).sorted =
    (!(makeSorted xs).isEmpty && loop xs 0 (makeSorted xs)) := by
  by_cases u : xs.Nodup
  · have len : (makeSorted xs).length = (xs.drop 0).length := by
      rw [sorting,if_pos u,List.drop_zero,(perm xs).length_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [inspect,Bool.and_eq_true,loop_iff xs 0 _ len,List.drop_zero,beq_iff_eq]
  simp [inspect,sorting,u]

def value : List (Fin 256) → Nat
  | [] => 0
  | b :: bs => b.val * 256^bs.length + value bs

theorem value_bound (xs : List (Fin 256)) : value xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    have hi := Nat.mul_le_mul_right (256^bs.length) (show b.val + 1 ≤ 256 from b.isLt)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm 256] at hi
    rw [value,List.length_cons,Nat.pow_succ]
    omega

theorem byte_order {x y : List (Fin 256)} (len : x.length = y.length) :
    value x < value y ↔ x < y := by
  induction x generalizing y with
  | nil =>
    have eq := List.length_eq_zero_iff.mp len.symm
    simp [eq,List.lt_irrefl]
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      have size : xs.length = ys.length := Nat.succ.inj len
      have hi := value_bound xs
      have lo := value_bound ys
      rw [size] at hi
      rw [List.cons_lt_cons_iff,← ih size,value,value,size]
      by_cases h : a = b
      · simp [h]
      by_cases p : a < b
      · have inc := Nat.mul_le_mul_right (256^ys.length) (show a.val + 1 ≤ b.val from p)
        rw [Nat.add_mul,Nat.one_mul] at inc
        exact iff_of_true (by omega) (.inl p)
      have inc := Nat.mul_le_mul_right (256^ys.length) (show b.val + 1 ≤ a.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at inc
      exact iff_of_false (by omega) (by simp [p,h])

def issuer (bytes : Fin 20 → Fin 256) : Fin (2^160) :=
  ⟨value (List.ofFn bytes),by simpa using value_bound (List.ofFn bytes)⟩

theorem issuer_order (x y : Fin 20 → Fin 256) :
    issuer x < issuer y ↔ List.ofFn x < List.ofFn y := byte_order (by simp)

end XRPL.DomainCredentials
