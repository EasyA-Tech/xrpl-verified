import NFTLayout

/-! ValidNFTokenPage on keyed state-table callbacks. -/
namespace XRPL.NFTPage
open NFTLayout
open InvariantCleanup (Event source target)
open Activation (Rules enabled Active)

structure Token where
  id : Word
  uri : Option SHAMap.Blob := none

structure Page where
  prev : Option Word := none
  next : Option Word := none
  tokens : List Token := []

structure Counters where
  minted : Option (BitVec 32) := none
  burned : Option (BitVec 32) := none

structure Fields where
  prior : Page := {}
  finalPage : Page := {}
  oldCounts : Counters := {}
  newCounts : Counters := {}

abbrev Row := SHAMap.Key × Event × Fields

structure Flags where
  badLink : Bool := false
  badEntry : Bool := false
  badSort : Bool := false
  badURI : Bool := false
  invalidSize : Bool := false
  deletedFinal : Bool := false
  deletedLink : Bool := false

def merge (a b : Flags) : Flags :=
  ⟨a.badLink || b.badLink, a.badEntry || b.badEntry, a.badSort || b.badSort,
    a.badURI || b.badURI, a.invalidSize || b.invalidSize,
    a.deletedFinal || b.deletedFinal, a.deletedLink || b.deletedLink⟩

inductive Error where
  | links | placement | sorting | emptyURI | size | lastPage | lostNext
  deriving DecidableEq

def diagnose (fixed : Bool) (f : Flags) : Option Error :=
  if f.badLink then some .links
  else if f.badEntry then some .placement
  else if f.badSort then some .sorting
  else if f.badURI then some .emptyURI
  else if f.invalidSize then some .size
  else if fixed && f.deletedFinal then some .lastPage
  else if fixed && f.deletedLink then some .lostNext
  else none

def pass (fixed : Bool) (f : Flags) := (diagnose fixed f).isNone

theorem pass_iff {fixed : Bool} {f : Flags} :
    pass fixed f = true ↔ f.badLink = false ∧ f.badEntry = false ∧
      f.badSort = false ∧ f.badURI = false ∧ f.invalidSize = false ∧
      (fixed = true → f.deletedFinal = false ∧ f.deletedLink = false) := by
  have cond (p : Prop) [Decidable p] (x : Error) (o : Option Error) :
      (if p then some x else o) = none ↔ ¬p ∧ o = none := by split <;> simp_all
  cases fixed <;> simp [pass,diagnose,Option.isNone_iff_eq_none,cond]

theorem pass_empty (fixed : Bool) : pass fixed {} = true := by simp [pass_iff]

theorem pass_merge {fixed : Bool} {a b : Flags} :
    pass fixed (merge a b) = true ↔ pass fixed a = true ∧ pass fixed b = true := by
  cases fixed <;> simp [pass_iff,merge,and_assoc,and_comm,and_left_comm]

def seed (p : Page) := p.prev.getD 0 &&& mask
def lower (p : Page) := (p.prev.map slot).getD 0
def ids (p : Page) := p.tokens.map Token.id

def badPrev (k prev : Word) :=
  (k &&& ~~~mask != prev &&& ~~~mask) || decide (k &&& mask ≤ prev &&& mask)

def badNext (k next : Word) :=
  (k &&& ~~~mask != next &&& ~~~mask) || decide (k &&& mask ≥ next &&& mask)

def misplaced (k : Word) (p : Page) (t : Token) :=
  decide (t.id &&& mask < seed p) || decide (t.id &&& mask ≥ k &&& mask)

def emptyURI (t : Token) := t.uri.any List.isEmpty

def inspect (deleted : Bool) (k : Word) (p : Page) : Flags :=
  { badLink := p.prev.any (badPrev k) || p.next.any (badNext k)
    badEntry := p.tokens.any (misplaced k p)
    badSort := !(ascending (seed p) (ids p))
    badURI := p.tokens.any emptyURI
    invalidSize := (!deleted && p.tokens.isEmpty) || decide (p.tokens.length > 32) }

def valid (deleted : Bool) (k : Word) (p : Page) := pass false (inspect deleted k p)

def Links (k : Word) (p : Page) : Prop :=
  (∀ v ∈ p.prev, owner k = owner v ∧ slot v < slot k) ∧
  (∀ v ∈ p.next, owner k = owner v ∧ slot k < slot v)

def Inside (k : Word) (p : Page) : Prop :=
  ∀ t ∈ p.tokens, lower p ≤ slot t.id ∧ slot t.id < slot k

def Clean (p : Page) : Prop := ∀ t ∈ p.tokens, t.uri ≠ some []

def Size (deleted : Bool) (p : Page) : Prop :=
  (deleted = false → 0 < p.tokens.length) ∧ p.tokens.length ≤ 32

structure WellFormed (deleted : Bool) (k : Word) (p : Page) : Prop where
  links : Links k p
  bounds : Inside k p
  ordered : (seed p :: ids p).Pairwise Earlier
  uri : Clean p
  size : Size deleted p

variable {p : Page} {k v : Word} {deleted fixed : Bool} {r : Rules}
  {x : Row} {xs ys : List Row}

theorem seed_value (p : Page) : (seed p).toNat = lower p := by
  rw [seed,page_bits]
  unfold lower
  cases p.prev <;> rfl

theorem lower_bound (p : Page) : lower p < 2^96 := by
  unfold lower
  cases p.prev with
  | none => decide
  | some w => exact slot_lt w

theorem seed_parts (p : Page) : slot (seed p) = lower p ∧ owner (seed p) = 0 := by
  simp [slot,owner,seed_value,Nat.mod_eq_of_lt (lower_bound p),Nat.div_eq_of_lt (lower_bound p)]

theorem seeded_iff :
    Earlier (seed p) v ↔ lower p < slot v ∨ (lower p = slot v ∧ owner v ≠ 0) := by
  unfold Earlier
  rw [(seed_parts p).1,seed_value]
  have := decompose v
  omega

theorem prev_iff : badPrev k v = false ↔ owner k = owner v ∧ slot v < slot k := by
  simp [badPrev,masked_owner,BitVec.le_def,-BitVec.toNat_and,page_bits]

theorem next_iff : badNext k v = false ↔ owner k = owner v ∧ slot k < slot v := by
  simp [badNext,masked_owner,BitVec.le_def,-BitVec.toNat_and,page_bits]

theorem links_iff :
    (p.prev.any (badPrev k) || p.next.any (badNext k)) = false ↔ Links k p := by
  unfold Links
  cases p.prev <;> cases p.next <;> simp [Option.any,prev_iff,next_iff]

theorem bounds_iff : p.tokens.any (misplaced k p) = false ↔ Inside k p := by
  simp [Inside,misplaced,BitVec.lt_def,BitVec.le_def,-BitVec.toNat_and,page_bits,seed_value]

theorem clean_iff : p.tokens.any emptyURI = false ↔ Clean p := by
  rw [List.any_eq_false]
  unfold Clean
  apply forall_congr'
  intro t
  cases e : t.uri <;> simp [emptyURI,e,Option.any]

theorem size_iff :
    ((!deleted && p.tokens.isEmpty) || decide (p.tokens.length > 32)) = false ↔ Size deleted p := by
  unfold Size
  cases deleted <;> cases p.tokens <;> simp

theorem inspect_iff : pass fixed (inspect deleted k p) = true ↔ WellFormed deleted k p := by
  rw [pass_iff]
  simp only [inspect,links_iff,bounds_iff,Bool.not_eq_false',ascending_iff,clean_iff,size_iff,
    and_self,implies_true,and_true]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.links,h.bounds,h.ordered,h.uri,h.size⟩⟩

theorem valid_iff : valid deleted k p = true ↔ WellFormed deleted k p := inspect_iff

theorem placed (h : WellFormed deleted k p) {w : Word} (mem : w ∈ ids p) :
    lower p ≤ slot w ∧ slot w < slot k := by
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp mem
  exact h.bounds t hm

theorem seeded (h : WellFormed deleted k p) {w : Word} (mem : w ∈ ids p) :
    lower p < slot w ∨ (lower p = slot w ∧ owner w ≠ 0) :=
  seeded_iff.mp ((List.pairwise_cons.mp h.ordered).1 w mem)

theorem ordered_ids (h : WellFormed deleted k p) : (ids p).Pairwise Earlier :=
  (List.pairwise_cons.mp h.ordered).2

theorem unique_ids (h : WellFormed deleted k p) : (ids p).Nodup :=
  distinct (ordered_ids h)

theorem key_range (h : WellFormed deleted k p) {w : Word} (mem : w ∈ ids p) :
    locate k w < k ∧ ∀ prev ∈ p.prev, prev ≤ locate k w := by
  obtain ⟨lo,hi⟩ := placed h mem
  obtain ⟨acct,suffix⟩ := locate_parts k w
  constructor
  · exact order_iff.mpr (Or.inr ⟨acct,by rw [suffix]; exact hi⟩)
  intro prev hp
  have same := (h.links.1 prev hp).1
  have link : p.prev = some prev := hp
  simp [lower,link] at lo
  rw [BitVec.le_def]
  have := decompose prev
  have := decompose (locate k w)
  omega

theorem nonempty_range (h : WellFormed false k p) : lower p < slot k := by
  have ne : p.tokens ≠ [] := by have := h.size.1 rfl; exact List.ne_nil_of_length_pos this
  obtain ⟨t,hm⟩ := List.exists_mem_of_ne_nil _ ne
  exact Nat.lt_of_le_of_lt (h.bounds t hm).1 (h.bounds t hm).2

theorem terminal (h : WellFormed deleted k p) (last : slot k = 2^96 - 1) :
    p.next = none := by
  cases hn : p.next with
  | none => rfl
  | some n =>
    have lt := (h.links.2 n hn).2
    have := slot_lt n
    omega

def enabledLinks (r : Rules) := enabled r AmendmentTable.fixNFTokenPageLinks.id

theorem enabled_iff : enabledLinks r = true ↔ Active r AmendmentTable.fixNFTokenPageLinks.id :=
  Activation.enabled_iff

def transition (deleted : Bool) (k : Word) (before after : Page) : Flags :=
  { deletedFinal := deleted && (k &&& mask == mask) && before.prev.isSome
    deletedLink := !deleted && (k &&& mask != mask) && before.next.isSome && !after.next.isSome }

def Kept (deleted : Bool) (k : Word) (before after : Page) : Prop :=
  (deleted = true → slot k = 2^96 - 1 → before.prev = none) ∧
  (deleted = false → slot k ≠ 2^96 - 1 → before.next ≠ none → after.next ≠ none)

theorem transition_iff {before after : Page} :
    pass fixed (transition deleted k before after) = true ↔
      (fixed = true → Kept deleted k before after) := by
  cases fixed <;> cases deleted <;>
    simp [pass_iff,transition,Kept,masked_last,Option.isSome_iff_exists]
  cases before.next <;> cases after.next <;> simp

def applies (x : Row) :=
  (source x.2.1).all (· == 0x50) && target x.2.1 == 0x50

def Applies (x : Row) : Prop :=
  (source x.2.1 = none ∨ source x.2.1 = some 80) ∧ target x.2.1 = 80

def keyAt (x : Row) := key x.1
def erased (x : Row) := x.2.1.edit.deleted
def old (x : Row) := x.2.2.prior
def current (x : Row) := x.2.2.finalPage

def observe (x : Row) : Flags :=
  if applies x then
    let post := inspect (erased x) (keyAt x) (current x)
    if (source x.2.1).isSome then
      merge (merge (inspect (erased x) (keyAt x) (old x)) post)
        (transition (erased x) (keyAt x) (old x) (current x))
    else post
  else {}

def Good (r : Rules) (x : Row) : Prop :=
  Applies x →
    WellFormed (erased x) (keyAt x) (current x) ∧
    (source x.2.1 = some 80 →
      WellFormed (erased x) (keyAt x) (old x) ∧
      (enabledLinks r = true → Kept (erased x) (keyAt x) (old x) (current x)))

theorem applies_iff : applies x = true ↔ Applies x := by
  unfold applies Applies
  cases source x.2.1 <;> simp [Option.all]

theorem observe_iff : pass (enabledLinks r) (observe x) = true ↔ Good r x := by
  by_cases ha : applies x = true
  · have app := applies_iff.mp ha
    rcases app.1 with h|h <;>
      simp [observe,ha,h,pass_merge,inspect_iff,transition_iff,Good,app,
        and_assoc,and_left_comm,and_comm]
  · have na : ¬Applies x := mt applies_iff.mpr ha
    simp [observe,ha,pass_empty,Good,na]

def visit (f : Flags) (x : Row) := merge f (observe x)

def check (r : Rules) (rows : List Row) : Bool :=
  pass (enabledLinks r) (rows.foldl visit {})

theorem accumulated (rows : List Row) (f : Flags) :
    pass (enabledLinks r) (rows.foldl visit f) = true ↔
      pass (enabledLinks r) f = true ∧ ∀ x ∈ rows, Good r x := by
  induction rows generalizing f with
  | nil => simp
  | cons y rows ih =>
    rw [List.foldl_cons,ih,visit,pass_merge,observe_iff]
    simp [and_assoc]

theorem check_iff : check r xs = true ↔ ∀ y ∈ xs, Good r y := by
  simp [check,accumulated,pass_empty]

theorem check_append :
    check r (xs ++ ys) = true ↔ check r xs = true ∧ check r ys = true := by
  simp only [check_iff,List.mem_append,or_imp,forall_and]

theorem permute (perm : xs.Perm ys) : check r xs = check r ys := by
  rw [Bool.eq_iff_iff,check_iff,check_iff]
  simp only [perm.mem_iff]

theorem relax {s : Rules} (fix : enabledLinks s = true → enabledLinks r = true)
    (h : check r xs = true) : check s xs = true := by
  refine check_iff.mpr ?_
  intro y m app
  obtain ⟨post,oldOK⟩ := check_iff.mp h y m app
  exact ⟨post,fun src => ⟨(oldOK src).1,fun en => (oldOK src).2 (fix en)⟩⟩

theorem no_pages (no : ∀ y ∈ xs, target y.2.1 ≠ 80) : check r xs = true :=
  check_iff.mpr fun y m app => False.elim (no y m app.2)

theorem live_page (h : check r xs = true) (mem : x ∈ xs)
    (tag : target x.2.1 = 80) (types : InvariantCleanup.typeOK x.2.1 = true)
    (live : erased x = false) :
    WellFormed false (keyAt x) (current x) := by
  have app : Applies x := applies_iff.mp (by
    unfold InvariantCleanup.typeOK at types
    obtain ⟨t,_⟩ := (Bool.and_eq_true ..).mp types
    rw [tag] at t
    exact (Bool.and_eq_true ..).mpr ⟨t,by simp [tag]⟩)
  exact live ▸ (check_iff.mp h x mem app).1

theorem final_erasure (h : check r xs = true) (fix : enabledLinks r = true) (mem : x ∈ xs)
    (post : target x.2.1 = 80) (prior : source x.2.1 = some 80)
    (del : erased x = true) (final : slot (keyAt x) = 2^96 - 1) :
    (old x).prev = none ∧ (old x).next = none ∧ (current x).next = none := by
  obtain ⟨after,before⟩ := check_iff.mp h x mem ⟨Or.inr prior,post⟩
  obtain ⟨prev,kept⟩ := before prior
  exact ⟨(kept fix).1 del final,terminal prev final,terminal after final⟩

theorem retain_next (h : check r xs = true) (fix : enabledLinks r = true) (mem : x ∈ xs)
    (post : target x.2.1 = 80) (prior : source x.2.1 = some 80)
    (live : erased x = false) (linked : (old x).next ≠ none) :
    (current x).next ≠ none := by
  obtain ⟨oldOK,kept⟩ := (check_iff.mp h x mem ⟨Or.inr prior,post⟩).2 prior
  have notLast : slot (keyAt x) ≠ 2^96 - 1 := fun last => linked (terminal oldOK last)
  exact (kept fix).2 live notLast linked

end XRPL.NFTPage
