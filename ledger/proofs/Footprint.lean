import Metadata
import Routing

/-! Conditional metadata bounds for modified required-fields-only AccountRoots.
    Values are opaque bytes of the release widths. There is no execution of
    the ledger database, invariants or the C++ serializer here. -/
namespace XRPL.Footprint
open SHAMap

abbrev Word (n : Nat) := Vector (Fin 256) n

/-- The five AccountRoot field values eligible for FinalFields and PreviousFields
    in this profile. Account is nondefault. The remaining two required threading
    fields are represented separately. LedgerEntryType is fixed to 0x0061. -/
structure Values where
  flags : Word 4
  seq : Word 4
  owners : Word 4
  drops : Word 8
  account : Word 20

structure Thread where
  ledger : Word 4
  tx : Word 32

structure Change where
  key : Word 32
  prior : Option Thread
  old : Values
  cur : Values

/-- Only the short identifiers used for the inner AccountRoot projection. -/
theorem release_headers :
    Codec.field 14 5 = [0xe5] ∧ Codec.field 14 1 = [0xe1] ∧
    Codec.field 1 1 = [0x11] ∧ Codec.field 2 5 = [0x25] ∧
    Codec.field 5 5 = [0x55] ∧ Codec.field 5 6 = [0x56] ∧
    Codec.field 14 6 = [0xe6] ∧ Codec.field 14 7 = [0xe7] ∧
    Codec.field 2 2 = [0x22] ∧ Codec.field 2 4 = [0x24] ∧
    Codec.field 2 13 = [0x2d] ∧ Codec.field 6 2 = [0x62] ∧
    Codec.field 8 1 = [0x81] := by decide

def threading : Option Thread → Blob
  | none => []
  | some t => [0x25] ++ t.ledger.toList ++ [0x55] ++ t.tx.toList

def fields (v : Values) : Blob :=
  [0x22] ++ v.flags.toList ++ [0x24] ++ v.seq.toList ++ [0x2d] ++ v.owners.toList ++
    [0x62] ++ v.drops.toList ++ [0x81,20] ++ v.account.toList

def diff {n : Nat} (header : Blob) (a b : Word n) : Blob :=
  if a = b then [] else header ++ a.toList

def changed (a b : Values) : Blob :=
  diff [0x22] a.flags b.flags ++ diff [0x24] a.seq b.seq ++
  diff [0x2d] a.owners b.owners ++ diff [0x62] a.drops b.drops ++
  diff [0x81,20] a.account b.account

def previous (body : Blob) : Blob :=
  if body.isEmpty then [] else [0xe6] ++ body ++ [0xe1]

def modified (c : Change) : Blob :=
  [0xe5,0x11,0,0x61] ++ threading c.prior ++ [0x56] ++ c.key.toList ++
  previous (changed c.old c.cur) ++ [0xe7] ++ fields c.cur ++ [0xe1,0xe1]

/-- Array elements in the supplied order. Reordering cannot increase the bound. -/
def nodes (cs : List Change) : Blob := (cs.map modified).flatten

def raw (i code : Nat) (cs : List Change) : Blob := Metadata.encode i code (nodes cs)

theorem threading_size (p : Option Thread) :
    (threading p).length = (if p.isSome then 38 else 0) := by
  cases p <;> simp [threading]

theorem fields_size (v : Values) : (fields v).length = 46 := by
  simp [fields]

theorem diff_size {n : Nat} (h : Blob) (a b : Word n) :
    (diff h a b).length = if a = b then 0 else h.length + n := by
  unfold diff
  split <;> simp

theorem changed_size (a b : Values) :
    (changed a b).length =
      (if a.flags = b.flags then 0 else 5) + (if a.seq = b.seq then 0 else 5) +
      (if a.owners = b.owners then 0 else 5) + (if a.drops = b.drops then 0 else 9) +
      (if a.account = b.account then 0 else 22) := by
  simp [changed, diff_size, Nat.add_assoc]

theorem previous_size (xs : Blob) :
    (previous xs).length = if xs.length = 0 then 0 else xs.length + 2 := by
  cases xs <;> simp [previous] <;> omega

theorem modified_size (c : Change) :
    (modified c).length = 86 + (if c.prior.isSome then 38 else 0) +
      (if (changed c.old c.cur).length = 0 then 0 else (changed c.old c.cur).length + 2) := by
  simp only [modified, List.length_append, List.length_cons, List.length_nil, threading_size,
    previous_size, Vector.length_toList, fields_size]
  omega

theorem modified_bound (c : Change) : (modified c).length ≤ 172 := by
  rw [modified_size,changed_size]
  repeat' first | decide | split

/-- The source may change sequence and balance. The destination may change
    flags and balance. OwnerCount and Account remain stable on either path. -/
def Ordinary (c : Change) : Prop :=
  c.old.owners = c.cur.owners ∧ c.old.account = c.cur.account ∧
    (c.old.flags = c.cur.flags ∨ c.old.seq = c.cur.seq)

theorem ordinary_bound {c : Change} (h : Ordinary c) : (modified c).length ≤ 140 := by
  obtain ⟨o,a,f⟩ := h
  rw [modified_size,changed_size]
  rcases f with h|h <;> simp [a,o,h]
  repeat' first | decide | split

/-- Characterizes attainment of the tight bound, including the previous
    transaction pair, balance change, and one changed 32-bit field. -/
theorem ordinary_exact {c : Change} (h : Ordinary c) :
    (modified c).length = 140 ↔
      c.prior.isSome = true ∧ c.old.drops ≠ c.cur.drops ∧
      (c.old.flags ≠ c.cur.flags ∨ c.old.seq ≠ c.cur.seq) := by
  obtain ⟨o,a,f⟩ := h
  rw [modified_size,changed_size]
  rcases f with h|h
  · by_cases h₁ : c.old.seq = c.cur.seq <;> by_cases h₂ : c.old.drops = c.cur.drops <;>
      cases ht : c.prior.isSome <;> simp [a,o,h,h₁,h₂,ht]
  · by_cases h₁ : c.old.flags = c.cur.flags <;> by_cases h₂ : c.old.drops = c.cur.drops <;>
      cases ht : c.prior.isSome <;> simp [a,o,h,h₁,h₂,ht]

theorem nodes_bound {cs : List Change} {n : Nat}
    (h : ∀ c ∈ cs, (modified c).length ≤ n) : (nodes cs).length ≤ cs.length * n := by
  induction cs with
  | nil => simp [nodes]
  | cons c cs ih =>
    have one := h c (by simp)
    have rest := ih (by intro d hd; exact h d (by simp [hd]))
    change (modified c ++ nodes cs).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem general_size (i code : Nat) (cs : List Change) :
    (raw i code cs).length ≤ cs.length * 172 + 11 := by
  rw [raw, Metadata.length_encode]
  exact Nat.add_le_add_right (nodes_bound (fun c _ => modified_bound c)) 11

theorem ordinary_size (i code : Nat) {cs : List Change}
    (h : ∀ c ∈ cs, Ordinary c) :
    (raw i code cs).length ≤ cs.length * 140 + 11 := by
  rw [raw, Metadata.length_encode]
  exact Nat.add_le_add_right (nodes_bound (fun c hc => ordinary_bound (h c hc))) 11

theorem payment_bounds (i code : Nat) {cs : List Change} (two : cs.length ≤ 2) :
    (raw i code cs).length ≤ 355 ∧
    ((∀ c ∈ cs, Ordinary c) → (raw i code cs).length ≤ 291) := by
  have wide := general_size i code cs
  exact ⟨by omega, fun h => by have t := ordinary_size i code h; omega⟩

theorem reset_bounds (i code : Nat) {cs : List Change} (one : cs.length ≤ 1) :
    (raw i code cs).length ≤ 183 ∧
    ((∀ c ∈ cs, Ordinary c) → (raw i code cs).length ≤ 151) := by
  have wide := general_size i code cs
  exact ⟨by omega, fun h => by have t := ordinary_size i code h; omega⟩

def FullChange (c : Change) : Prop :=
  c.prior.isSome = true ∧ c.old.drops ≠ c.cur.drops ∧
    (c.old.flags ≠ c.cur.flags ∨ c.old.seq ≠ c.cur.seq)

theorem payment_exact (i code : Nat) {a b : Change} (ha : Ordinary a) (hb : Ordinary b) :
    (raw i code [a,b]).length = 291 ↔ FullChange a ∧ FullChange b := by
  have u := ordinary_bound ha
  have v := ordinary_bound hb
  unfold FullChange
  rw [← ordinary_exact ha, ← ordinary_exact hb, raw, Metadata.length_encode]
  change (modified a ++ (modified b ++ [])).length + 11 = 291 ↔ _
  rw [List.length_append,List.append_nil]
  omega

theorem reset_exact (i code : Nat) {a : Change} (ha : Ordinary a) :
    (raw i code [a]).length = 151 ↔ FullChange a := by
  unfold FullChange
  rw [← ordinary_exact ha,raw,Metadata.length_encode]
  change (modified a ++ []).length + 11 = 151 ↔ _
  rw [List.append_nil]
  omega

theorem no_oversize (i code : Nat) {cs : List Change} (two : cs.length ≤ 2) :
    (raw i code cs).length ≤ 918744 := by
  rw [raw, Metadata.size_iff]
  have hn : (nodes cs).length ≤ cs.length * 172 :=
    nodes_bound (fun c _ => modified_bound c)
  omega

/-- The journal's count cap is separate from the byte cap. Cache-only
    entries need not be bounded. Some touched rows may have no byte output. -/
structure Profile (maxRows : Nat) where
  touched : Nat
  changes : List Change
  covered : changes.length ≤ touched
  bound : touched ≤ maxRows

theorem both_limits (i code : Nat) (p : Profile 2) :
    p.touched ≤ 5200 ∧ (raw i code p.changes).length ≤ 918744 :=
  ⟨Nat.le_trans p.bound (by decide), no_oversize i code (Nat.le_trans p.covered p.bound)⟩

/-- Specialize only the two length observations. The second candidate is
    the hypothetical plain tecOVERSIZE claim, even if execution stops earlier. -/
def observe (f : Routing.Flags) (i code : Nat) (p : Profile 2) (r : Profile 1) :
    Routing.Flags :=
  { f with
    firstLarge := decide (918744 < (raw i code p.changes).length)
    lastLarge := decide (918744 < (raw i 145 r.changes).length) }

theorem observations (f : Routing.Flags) (i code : Nat) (p : Profile 2) (r : Profile 1) :
    (observe f i code p r).firstLarge = false ∧
    (observe f i code p r).lastLarge = false := by
  have a := (both_limits i code p).2
  have b := (reset_bounds i 145 (Nat.le_trans r.covered r.bound)).1
  simp [observe, Nat.not_lt.mpr a, Nat.not_lt.mpr (show
    (raw i 145 r.changes).length ≤ 918744 by omega)]

theorem restricted_route (l : Routing.Local) (f : Routing.Flags) (i code : Nat)
    (p : Profile 2) (r : Profile 1) :
    let g := observe f i code p r
    Routing.select l g ≠ .oversize ∧ (Routing.select l g).attempts ≤ 1 ∧
      Routing.fits l g = Routing.first l g := by
  let g := observe f i code p r
  have small : g.firstLarge = false := (observations f i code p r).1
  have once : Routing.second l g = false := by simp [Routing.second,small]
  obtain ⟨_,_,_,attempts,_⟩ := Routing.contract l g
  have n : (Routing.select l g).attempts ≤ 1 := by
    rw [attempts,once]
    cases Routing.first l g <;> decide
  refine ⟨?_,n,?_⟩
  · intro bad
    change Routing.select l g = .oversize at bad
    rw [bad] at n
    exact (by decide : ¬ Routing.Decision.oversize.attempts ≤ 1) n
  · change Routing.fits l g = Routing.first l g
    simp [Routing.fits,small,once]

end XRPL.Footprint

#print axioms XRPL.Footprint.payment_bounds
#print axioms XRPL.Footprint.reset_bounds
#print axioms XRPL.Footprint.restricted_route
