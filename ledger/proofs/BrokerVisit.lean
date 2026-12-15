import BrokerPolicy
import NFTLayout

/-! Ordered collection of the broker deletion record, the direct changes and
    the additional keys referenced through account roots and token holdings. -/
namespace XRPL.BrokerVisit
open InvariantCleanup (Event source target)
open BrokerAssets (ID brokerRef accountID)
open LoanSchedule (Index)
open BrokerPolicy (Context)
open AmountWalk (Tree)

structure Endpoints where
  low : ID := 0
  high : ID := 0

abbrev Row := SHAMap.Key × Event × (FieldPolicy.Fields × Endpoints)
def prior (x : Row) := x.2.2.1.old
def final (x : Row) := x.2.2.1.new
def before (x : Row) : Option Tree := x.2.1.edit.before.map (fun _ => prior x)
def key (x : Row) := NFTLayout.key x.1
def tag (x : Row) := target x.2.1
def removed (x : Row) := x.2.1.edit.deleted && source x.2.1 == some 136
def Removed (x : Row) := x.2.1.edit.deleted = true ∧ source x.2.1 = some 136

inductive Log where
  | empty
  | one (x : Row)
  | many

def mark (s : Log) (x : Row) :=
  if removed x then match s with
    | .empty => Log.one x
    | _ => .many
  else s

def track : List Row → Log
  | [] => .empty
  | [x] => .one x
  | _ => .many

def gone (xs : List Row) := xs.foldl mark .empty

theorem removed_iff {x : Row} : removed x = true ↔ Removed x := by simp [removed,Removed]

theorem mark_track (xs : List Row) (x : Row) :
    mark (track xs) x = track (xs ++ [x].filter removed) := by
  cases h : removed x <;> cases xs with
  | nil => simp [track,mark,h]
  | cons a as => cases as <;> simp [track,mark,h]

theorem gone_eq (xs : List Row) : gone xs = track (xs.filter removed) := by
  suffices ∀ ys, xs.foldl mark (track ys) = track (ys ++ xs.filter removed) by
    simpa [gone,show track [] = Log.empty by rfl] using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    rw [List.foldl_cons,mark_track,ih,List.append_assoc]
    rw [← List.filter_append]
    rfl

/-- Placeholders and direct entries share the same domain. A missing value
    at a key in ids denotes a placeholder. -/
structure Table where
  ids : List Index := []
  latest : Index → Option Row := fun _ => none

def add (s : Table) (i : Index) :=
  if i ∈ s.ids then s else {s with ids := i :: s.ids}

def touch (x : Row) : Option Index :=
  if tag x = 136 then some (key x)
  else if tag x = 97 then brokerRef (final x)
  else none

def write (s : Table) (x : Row) :=
  let base := match touch x with
    | some i => add s i
    | none => s
  if tag x = 136 then
    {base with latest := fun i => if key x = i then some x else s.latest i}
  else base

def hit (i : Index) (x : Row) := tag x == 136 && key x == i
def Direct (i : Index) (x : Row) := tag x = 136 ∧ key x = i
def Latest (xs : List Row) (i : Index) (x : Row) :=
  Direct i x ∧ ∃ p q, xs = p ++ x :: q ∧ ∀ y ∈ q, ¬Direct i y

def Named (i : Index) (x : Row) :=
  Direct i x ∨ tag x = 97 ∧ brokerRef (final x) = some i

def ref (e : Context) (a : ID) := (e.holdings.account a).bind brokerRef
def lines (e : Context) (x : Row) := [x.2.2.2.low,x.2.2.2.high].filterMap (ref e)
def tokens (e : Context) (x : Row) := ref e (accountID (final x))

def indirect (e : Context) (xs : List Row) :=
  ((xs.filter fun x => tag x == 114).flatMap (lines e)) ++
  ((xs.filter fun x => tag x == 127).filterMap (tokens e))

def collect (e : Context) (xs : List Row) := (indirect e xs).foldl add (xs.foldl write {})

def Linked (e : Context) (a : ID) (i : Index) :=
  ∃ t, e.holdings.account a = some t ∧ brokerRef t = some i

def ViaLine (e : Context) (x : Row) (i : Index) :=
  tag x = 114 ∧ (Linked e x.2.2.2.low i ∨ Linked e x.2.2.2.high i)

def ViaToken (e : Context) (x : Row) (i : Index) :=
  tag x = 127 ∧ Linked e (accountID (final x)) i

def Discovered (e : Context) (xs : List Row) (i : Index) :=
  (∃ x ∈ xs, Named i x) ∨ (∃ x ∈ xs, ViaLine e x i) ∨ ∃ x ∈ xs, ViaToken e x i

variable {s : Table} {e : Context} {x : Row} {xs : List Row} {i j : Index} {a : ID}

theorem hit_iff : hit i x = true ↔ Direct i x := by simp [hit,Direct]

theorem touch_iff : touch x = some i ↔ Named i x := by
  by_cases b : tag x = 136
  · simp [touch,Named,Direct,b]
  by_cases a : tag x = 97 <;> simp [touch,Named,Direct,b,a]

theorem ref_iff : ref e a = some i ↔ Linked e a i := by
  cases h : e.holdings.account a <;> simp [ref,Linked,h]

theorem lines_iff : i ∈ lines e x ↔ Linked e x.2.2.2.low i ∨ Linked e x.2.2.2.high i := by
  simp [lines,List.mem_filterMap,ref_iff,or_and_right,exists_or]

theorem indirect_iff :
    i ∈ indirect e xs ↔ (∃ x ∈ xs, ViaLine e x i) ∨ ∃ x ∈ xs, ViaToken e x i := by
  simp [indirect,List.mem_flatMap,List.mem_filterMap,lines_iff,tokens,ref_iff,
    ViaLine,ViaToken,and_assoc]

theorem add_mem : i ∈ (add s j).ids ↔ i = j ∨ i ∈ s.ids := by
  by_cases mem : j ∈ s.ids
  · rw [add,if_pos mem]
    exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ mem) id⟩
  simp [add,mem]

theorem add_nodup (ok : s.ids.Nodup) : (add s j).ids.Nodup := by
  unfold add
  split <;> simp_all

theorem add_latest (s : Table) (j : Index) : (add s j).latest = s.latest := by
  unfold add; split <;> rfl

theorem write_mem : i ∈ (write s x).ids ↔ Named i x ∨ i ∈ s.ids := by
  rw [← touch_iff]
  cases h : touch x <;> by_cases t : tag x = 136 <;> simp [write,h,t,add_mem,eq_comm]

theorem write_nodup (ok : s.ids.Nodup) : (write s x).ids.Nodup := by
  cases h : touch x <;> by_cases t : tag x = 136 <;> simp [write,h,t,ok,add_nodup ok]

theorem write_latest (s : Table) (x : Row) (i : Index) :
    (write s x).latest i = if hit i x then some x else s.latest i := by
  by_cases t : tag x = 136
  · simp [write,hit,t]
  cases h : touch x <;> simp [write,h,t,hit,add_latest]

theorem add_many (is : List Index) (s : Table) (i : Index) :
    (i ∈ (is.foldl add s).ids ↔ i ∈ is ∨ i ∈ s.ids) ∧
    (is.foldl add s).latest = s.latest ∧
    (s.ids.Nodup → (is.foldl add s).ids.Nodup) := by
  induction is generalizing s with
  | nil => simp
  | cons j is ih =>
    obtain ⟨m,l,d⟩ := ih (add s j)
    refine ⟨?_,l.trans (add_latest s j),fun ok => d (add_nodup ok)⟩
    rw [List.foldl_cons,m,add_mem,List.mem_cons]
    exact ⟨by rintro (a|b|c); exact .inl (.inr a); exact .inl (.inl b); exact .inr c,
      by rintro ((a|b)|c); exact .inr (.inl a); exact .inl b; exact .inr (.inr c)⟩

theorem write_many (xs : List Row) (s : Table) (i : Index) :
    (i ∈ (xs.foldl write s).ids ↔ (∃ x ∈ xs, Named i x) ∨ i ∈ s.ids) ∧
    (xs.foldl write s).latest i = (xs.reverse.find? (hit i)).or (s.latest i) ∧
    (s.ids.Nodup → (xs.foldl write s).ids.Nodup) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m,l,d⟩ := ih (write s x)
    refine ⟨?_,?_,fun ok => d (write_nodup ok)⟩
    · rw [List.foldl_cons,m,write_mem]
      simp [or_assoc,or_left_comm]
    · rw [List.foldl_cons,l,write_latest,List.reverse_cons,List.find?_append]
      cases u : xs.reverse.find? (hit i) <;> cases b : hit i x <;> simp [b]

theorem collect_mem : i ∈ (collect e xs).ids ↔ Discovered e xs i := by
  rw [collect,(add_many _ _ i).1,(write_many _ _ i).1,indirect_iff]
  have empty : i ∈ ({} : Table).ids ↔ False := by simp
  rw [empty,or_false,Discovered]
  exact or_comm

theorem collect_nodup (e : Context) (xs : List Row) : (collect e xs).ids.Nodup :=
  (add_many _ _ 0).2.2 ((write_many _ _ 0).2.2 (by simp))

theorem collect_latest (e : Context) (xs : List Row) (i : Index) :
    (collect e xs).latest i = xs.reverse.find? (hit i) := by
  rw [collect,(add_many _ _ i).2.1,(write_many _ _ i).2.1]
  cases xs.reverse.find? (hit i) <;> rfl

theorem latest_none :
    (collect e xs).latest i = none ↔ ∀ x ∈ xs, ¬Direct i x := by
  simp [collect_latest,List.find?_eq_none,← hit_iff]

theorem latest_some : (collect e xs).latest i = some x ↔ Latest xs i x := by
  rw [collect_latest,List.find?_eq_some_iff_append,hit_iff,Latest]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,b,eq,h⟩
    refine ⟨b.reverse,a.reverse,?_,?_⟩
    · simpa using congrArg List.reverse eq
    · simpa [← hit_iff] using h
  · rintro ⟨a,b,eq,h⟩
    refine ⟨b.reverse,a.reverse,?_,?_⟩
    · simp [eq]
    · simpa [← hit_iff] using h

theorem latest_mem (h : Latest xs i x) : x ∈ xs := by
  obtain ⟨p,q,rfl,_⟩ := h.2
  simp

theorem latest_direct (h : Latest xs i x) : Discovered e xs i :=
  .inl ⟨x,latest_mem h,.inl h.1⟩

theorem unique_latest (h : (xs.map Prod.fst).Nodup) (mem : x ∈ xs) (d : Direct i x) :
    Latest xs i x := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem mem
  refine ⟨d,p,q,rfl,?_⟩
  intro y hy dy
  have same : y.1 = x.1 := NFTLayout.key_injective (dy.2.trans d.2.symm)
  rw [List.map_append,List.map_cons] at h
  have tail := h.sublist (List.sublist_append_right _ _)
  exact (List.nodup_cons.mp tail).1 (List.mem_map.mpr ⟨y,hy,same⟩)

end XRPL.BrokerVisit
