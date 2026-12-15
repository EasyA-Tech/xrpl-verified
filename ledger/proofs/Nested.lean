import InnerTable
import FormatCheck

/-! Presence and element identity on decoded finite objects and arrays.
    Unsupported scalar data and framing are outside the recursive check. -/
namespace XRPL.Nested
open Template InnerTable

inductive Node where
  | scalar (field : Field)
  | object (field : Field) (contents : List Node)
  | array (field : Field) (contents : List Node)

def top : Node → Field
  | .scalar f | .object f _ | .array f _ => f

def children : Node → List Node
  | .scalar _ => []
  | .object _ cs | .array _ cs => cs

def passes (schema : List Spec) (xs : List Field) : Bool :=
  match applyTemplate schema xs with
  | .ok _ => true
  | .error _ => false

/-- No inner template is applied to a known object without a registered one. -/
def inner (k : Nat) (xs : List Field) : Bool :=
  definitions.all (fun row => if row.1 = k then passes row.2 xs else true)

def matchesElement (k : Nat) : Node → Bool
  | .object entry _ => elements.all fun pair => if pair.1 = k then entry.code == pair.2 else true
  | _ => false

def validNode : Node → Bool
  | .scalar f => Catalog.codes.contains f.code && Catalog.encodable f.code &&
      !(objects.contains f.code) && !(arrays.contains f.code)
  | .object f cs => objects.contains f.code && decide ((cs.map top).map Field.code).Nodup &&
      inner f.code (cs.map top)
  | .array f cs => arrays.contains f.code && cs.all (matchesElement f.code)

def visit (x : Node) : Bool :=
  validNode x && (children x).attach.all (fun c => visit c.val)
termination_by sizeOf x
decreasing_by
  have small := List.sizeOf_lt_of_mem c.property
  cases x <;> simp [children] at small ⊢ <;> omega

/-- An independently stated local requirement for each node. -/
def Local : Node → Prop
  | .scalar f => f.code ∈ Catalog.codes ∧ Catalog.encodable f.code = true ∧
      f.code ∉ objects ∧ f.code ∉ arrays
  | .object f cs => f.code ∈ objects ∧ ((cs.map top).map Field.code).Nodup ∧
      ∀ specs, (f.code,specs) ∈ definitions → Accepts specs (cs.map top)
  | .array f cs => f.code ∈ arrays ∧
      ∀ child ∈ cs, ∃ entry body, child = .object entry body ∧
        ∀ k, (f.code,k) ∈ elements → entry.code = k

inductive Reaches (root : Node) : Node → Prop where
  | here : Reaches root root
  | down {p child} : Reaches root p → child ∈ children p → Reaches root child

variable {n root : Node} {k : Nat} {xs : List Field}

theorem inner_iff : inner k xs = true ↔
    ∀ schema, (k,schema) ∈ definitions → Accepts schema xs := by
  rw [inner,List.all_eq_true]
  have law (schema : List Spec) (mem : (k,schema) ∈ definitions) :
      passes schema xs = true ↔ Accepts schema xs := by
    rw [← success_iff (nested_fields _ mem).2.1]
    unfold passes
    cases applyTemplate schema xs <;> simp
  constructor
  · intro all schema mem
    exact (law _ mem).mp (by simpa using all _ mem)
  intro each row mem
  obtain ⟨key,schema⟩ := row
  by_cases eq : key = k
  · subst key
    simpa using (law _ mem).mpr (each _ mem)
  simp [eq]

theorem matches_iff : matchesElement k n = true ↔
    ∃ entry body, n = .object entry body ∧ ∀ target, (k,target) ∈ elements → entry.code = target := by
  cases n with
  | scalar | array => simp [matchesElement]
  | object f cs =>
    simp only [matchesElement,List.all_eq_true,Node.object.injEq]
    constructor
    · intro h
      exact ⟨f,cs,⟨rfl,rfl⟩,fun target mem => by simpa using h _ mem⟩
    rintro ⟨_,_,⟨rfl,rfl⟩,eq⟩ ⟨key,val⟩ mem
    by_cases same : key = k
    · subst key
      simp [eq _ mem]
    simp [same]

theorem local_iff (n : Node) : validNode n = true ↔ Local n := by
  cases n <;> simp [validNode,Local,inner_iff,List.all_eq_true,matches_iff,and_assoc]

theorem visit_iff (n : Node) :
    visit n = true ↔ Local n ∧ ∀ y ∈ children n, visit y = true := by
  rw [visit,Bool.and_eq_true,local_iff,List.all_eq_true]
  simp

theorem all_descendants (ok : visit root = true) (path : Reaches root n) : visit n = true := by
  induction path with
  | here => exact ok
  | down _ mem ih => exact (visit_iff _ |>.mp ih).2 _ mem

theorem follow {c : Node} (edge : c ∈ children root) (path : Reaches c n) :
    Reaches root n := by
  induction path with
  | here => exact .down .here edge
  | down _ mem ih => exact .down ih mem

theorem complete (x : Node) (all : ∀ y, Reaches x y → Local y) : visit x = true := by
  apply (visit_iff _).mpr
  refine ⟨all _ .here,?_⟩
  intro child mem
  exact complete child (fun y reach => all y (follow mem reach))
termination_by sizeOf x
decreasing_by
  have small := List.sizeOf_lt_of_mem mem
  cases x <;> simp [children] at small ⊢ <;> omega

theorem tree_iff : visit root = true ↔ ∀ y, Reaches root y → Local y :=
  ⟨fun ok _ path => ((visit_iff _).mp (all_descendants ok path)).1,complete _⟩

inductive AtDepth : Node → Nat → Node → Prop where
  | one (x : Node) : AtDepth x 1 x
  | descend {x child d y} : child ∈ children x → AtDepth child d y → AtDepth x (d+1) y

def within : Nat → Node → Bool
  | 0, _ => false
  | d + 1, x => (children x).all (within d)

theorem bound {limit : Nat} (ok : within limit root = true) {d : Nat}
    (path : AtDepth root d n) : d ≤ limit := by
  induction path generalizing limit with
  | one =>
    cases limit with
    | zero => simp [within] at ok
    | succ k => omega
  | descend mem _ ih =>
    cases limit with
    | zero => simp [within] at ok
    | succ k =>
      rw [within,List.all_eq_true] at ok
      exact Nat.succ_le_succ (ih (ok _ mem))

theorem within_iff (limit : Nat) (x : Node) :
    within limit x = true ↔ ∀ d y, AtDepth x d y → d ≤ limit := by
  refine ⟨fun ok _ _ path => bound ok path,?_⟩
  induction limit generalizing x with
  | zero =>
    intro all
    have := all _ _ (.one x)
    omega
  | succ k ih =>
    intro all
    rw [within,List.all_eq_true]
    intro child edge
    exact ih _ (fun d y reach => Nat.le_of_succ_le_succ (all _ y (.descend edge reach)))

def inspect (x : Node) : Bool := within 10 x && visit x

theorem inspect_iff (x : Node) : inspect x = true ↔
    (∀ d y, AtDepth x d y → d ≤ 10) ∧ ∀ y, Reaches x y → Local y := by
  rw [inspect,Bool.and_eq_true,within_iff,tree_iff]

def check (tx : Bool) (kind : Nat) (cs : List Node) : Option (List Slot) := do
  if cs.all inspect then
    let .ok slots ← FormatCheck.check tx kind (cs.map top) | none
    some slots
  else none

theorem check_iff {tx : Bool} {kind : Nat} {cs : List Node} {slots : List Slot} :
    check tx kind cs = some slots ↔
      (∀ child ∈ cs, (∀ d y, AtDepth child d y → d ≤ 10) ∧ ∀ x, Reaches child x → Local x) ∧
      ∃ f ∈ FormatCheck.table tx, f.kind = kind ∧ Accepts f.fields (cs.map top) ∧
        slots = layout f.fields (cs.map top) := by
  rw [← FormatCheck.accepts_iff]
  have all : (∀ child ∈ cs, (∀ d y, AtDepth child d y → d ≤ 10) ∧ ∀ x, Reaches child x → Local x) ↔ cs.all inspect = true := by
    simp only [List.all_eq_true,inspect_iff]
  rw [all,check]
  split
  · rename_i yes
    cases FormatCheck.check tx kind (cs.map top) with
    | none => simp
    | some r => cases r <;> simp [yes]
  · rename_i no
    simp [no]

end XRPL.Nested
