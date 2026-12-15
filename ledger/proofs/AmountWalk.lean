import SHAMap
import CommonFlight
import Nested
import InvariantCleanup

/-! The overloaded hasInvalidAmount walk. The array overload calls the
    object overload on each element, without another STBase depth check. -/
namespace XRPL.AmountWalk
open CommonFlight (Amount amountOK)
open Nested (Node top children)
open Template (Field)
open Activation (Rules enabled)

structure Tree where
  fields : List Node := []
  decode : Field → Amount := fun _ => .other

/-- An STBase call on an object reads STBase children. On an array the
    element object is already typed, and its fields are the next STBase calls. -/
def next : Node → List Node
  | .scalar _ => []
  | .object _ cs => cs
  | .array _ cs => cs.flatMap children

def amount (read : Field → Amount) : Node → Amount
  | .scalar f => if f.code / 65536 == 6 then read f else .other
  | _ => .other

theorem smaller {x c : Node} (h : c ∈ children x) : sizeOf c < sizeOf x := by
  have bound := List.sizeOf_lt_of_mem h
  cases x <;> simp [children] at bound ⊢ <;> omega

theorem below {x c : Node} (h : c ∈ next x) : sizeOf c < sizeOf x := by
  cases x with
  | scalar => contradiction
  | object => exact smaller h
  | array f cs =>
    obtain ⟨o,m,k⟩ := List.mem_flatMap.mp h
    exact Nat.lt_trans (smaller k) (smaller (x := .array f cs) m)

def log (read : Field → Amount) (d : Nat) (x : Node) : List (Nat × Amount) :=
  (d,amount read x) :: (next x).attach.flatMap fun c => log read (d+1) c.val
termination_by sizeOf x
decreasing_by exact below c.property

def bad (read : Field → Amount) (d : Nat) (x : Node) : Bool :=
  if 10 < d then true
  else !amountOK (amount read x) || (next x).attach.any fun c => bad read (d+1) c.val
termination_by sizeOf x
decreasing_by exact below c.property

inductive At (base : Nat) (start : Node) : Nat → Node → Prop where
  | root : At base start base start
  | step {d x y} : At base start d x → y ∈ next x → At base start (d+1) y

variable {read : Field → Amount} {d n : Nat} {x y : Node}

theorem down {z : Node} (m : z ∈ next x) (h : At (d+1) z n y) : At d x n y := by
  induction h with
  | root => exact .step .root m
  | step _ e ih => exact .step ih e

theorem entry (read : Field → Amount) (d : Nat) (x : Node) (v : Nat × Amount) :
    v ∈ log read d x ↔ v = (d,amount read x) ∨ ∃ c ∈ next x, v ∈ log read (d+1) c := by
  rw [log]
  simp

theorem reached (h : At d x n y) (read : Field → Amount) : (n,amount read y) ∈ log read d x := by
  have convert : ∀ {k z}, At d x k z → ∀ v ∈ log read k z, v ∈ log read d x := by
    intro k z a
    induction a with
    | root => exact fun _ h => h
    | step _ e ih => exact fun v m => ih v ((entry ..).mpr (.inr ⟨_,e,m⟩))
  exact convert h _ ((entry ..).mpr (.inl rfl))

theorem from_log (read : Field → Amount) (d : Nat) (x : Node) (v : Nat × Amount)
    (h : v ∈ log read d x) : ∃ y, At d x v.1 y ∧ v.2 = amount read y := by
  rcases (entry ..).mp h with rfl|⟨c,m,hc⟩
  · exact ⟨x,.root,rfl⟩
  obtain ⟨z,e,eq⟩ := from_log read (d+1) c v hc
  exact ⟨z,down m e,eq⟩
termination_by sizeOf x
decreasing_by exact below m

def failed (v : Nat × Amount) := decide (10 < v.1) || !amountOK v.2

theorem scan (read : Field → Amount) (d : Nat) (x : Node) :
    bad read d x = (log read d x).any failed := by
  rw [bad,log,List.any_cons]
  have aux : ((next x).attach.any fun c => bad read (d+1) c.val) =
      ((next x).attach.flatMap fun c => log read (d+1) c.val).any failed := by
    rw [List.any_flatMap]
    congr 1
    funext c
    exact scan read (d+1) c.val
  rw [aux]
  by_cases h : 10 < d <;> simp [h,failed]
termination_by sizeOf x
decreasing_by exact below c.property

theorem accepted : bad read d x = false ↔
    ∀ n y, At d x n y → n ≤ 10 ∧ amountOK (amount read y) = true := by
  rw [scan,List.any_eq_false]
  constructor
  · intro ok n y path
    simpa [failed] using ok _ (reached path read)
  · intro ok v m
    obtain ⟨z,p,e⟩ := from_log read d x v m
    simpa [failed,e] using ok _ _ p

def root (t : Tree) := Node.object ⟨0,false,0⟩ t.fields
def trace (t : Tree) := log t.decode 0 (root t)
def invalid (t : Tree) := bad t.decode 0 (root t)
def Valid (t : Tree) := ∀ n y, At 0 (root t) n y →
  n ≤ 10 ∧ amountOK (amount t.decode y) = true

theorem valid_iff (t : Tree) : invalid t = false ↔ Valid t := accepted
theorem trace_eq (t : Tree) : invalid t = (trace t).any failed := scan ..

def load (tx : CommonFlight.Tx) (t : Tree) : CommonFlight.Tx := {tx with inspected := trace t}

theorem preflight (ctx : CommonFlight.Context) (tx : CommonFlight.Tx) (t : Tree) :
    CommonFlight.preflightUniversal ctx (load tx t) =
    if ctx.cleanup32 && invalid t then -298 else 0 := by
  rw [trace_eq]; rfl

theorem preflight_iff (ctx : CommonFlight.Context) (tx : CommonFlight.Tx) (t : Tree) :
    CommonFlight.preflightUniversal ctx (load tx t) = 0 ↔
    (ctx.cleanup32 = true → Valid t) := by
  rw [preflight, ← valid_iff]
  cases ctx.cleanup32 <;> cases invalid t <;> decide

theorem hop {parent child : Node} (h : child ∈ next parent) :
    child ∈ children parent ∨ ∃ middle ∈ children parent, child ∈ children middle := by
  cases parent with
  | scalar => contradiction
  | object => exact .inl h
  | array => exact .inr (List.mem_flatMap.mp h)

theorem nested_extend {p c z : Node} (path : Nested.AtDepth z n p) (m : c ∈ children p) :
    Nested.AtDepth z (n+1) c := by
  induction path with
  | one => exact .descend m (.one _)
  | descend m' _ ih => exact .descend m' (ih m)

theorem structural (p : At 0 x n y) : ∃ m, n < m ∧ Nested.AtDepth x m y := by
  induction p with
  | root => exact ⟨1,by decide,.one _⟩
  | step _ m ih =>
    obtain ⟨k,lt,path⟩ := ih
    rcases hop m with one|⟨middle,first,last⟩
    · exact ⟨k+1,by omega,nested_extend path one⟩
    exact ⟨k+2,by omega,nested_extend (nested_extend path first) last⟩

theorem depth (t : Tree) (bound : ∀ c ∈ t.fields, Nested.within 10 c = true)
    (p : At 0 (root t) n y) : n ≤ 10 := by
  have ok : Nested.within 11 (root t) = true := by
    rw [Nested.within,List.all_eq_true]; exact bound
  obtain ⟨m,lt,path⟩ := structural p
  have := Nested.bound ok path
  omega

theorem formatted {t : Tree} {kind : Nat} {slots : List Template.Slot} {tx : Bool}
    (ok : Nested.check tx kind t.fields = some slots) :
    Valid t ↔ ∀ n y, At 0 (root t) n y → amountOK (amount t.decode y) = true := by
  have bound : ∀ c ∈ t.fields, Nested.within 10 c = true := fun c m =>
    (Nested.within_iff ..).mpr (((Nested.check_iff.mp ok).1 c m).1)
  exact ⟨fun h k y p => (h k y p).2,fun h k y p => ⟨depth t bound p,h k y p⟩⟩

theorem direct {t : Tree} (ok : Valid t) (f : Field) (mem : Node.scalar f ∈ t.fields)
    (tag : f.code / 65536 = 6) : amountOK (t.decode f) = true := by
  have path : At 0 (root t) 1 (.scalar f) := .step .root mem
  simpa [amount,tag] using (ok 1 _ path).2

theorem in_array {t : Tree} (ok : Valid t) (f a o : Field) (cs : List Node)
    (xs : List Node) (arr : Node.array a xs ∈ t.fields) (obj : Node.object o cs ∈ xs)
    (mem : Node.scalar f ∈ cs) (tag : f.code / 65536 = 6) :
    At 0 (root t) 2 (.scalar f) ∧ amountOK (t.decode f) = true := by
  have path : At 0 (root t) 2 (.scalar f) :=
    .step (.step .root arr) (List.mem_flatMap.mpr ⟨_,obj,mem⟩)
  exact ⟨path,by simpa [amount,tag] using (ok 2 _ path).2⟩

abbrev Row := SHAMap.Key × InvariantCleanup.Event × Tree
def live (e : Row) := !e.2.1.edit.deleted
def collect (rows : List Row) := (rows.filter live).map fun e => e.2.2
def enforce (r : Rules) := enabled r AmendmentTable.fixCleanup3_2_0.id
def check (r : Rules) (rows : List Row) := !((collect rows).any invalid) || !enforce r

theorem check_iff {r : Rules} {rows : List Row} :
    check r rows = true ↔ (enforce r = true →
      ∀ e ∈ rows, e.2.1.edit.deleted = false → Valid e.2.2) := by
  cases flag : enforce r <;>
    simp [check,flag,collect,live,List.any_eq_false,valid_iff]

theorem combine (r : Rules) (xs ys : List Row) :
    check r (xs ++ ys) = (check r xs && check r ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,check_iff,List.mem_append]
  exact ⟨fun h => ⟨fun a e m => h a e (.inl m),fun a e m => h a e (.inr m)⟩,
    fun h a e m => m.elim (h.1 a e) (h.2 a e)⟩

theorem reorder {r : Rules} {xs ys : List Row} (p : xs.Perm ys) :
    check r xs = check r ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,p.mem_iff]

theorem witness {r : Rules} {rows : List Row} :
    check r rows = false ↔ enforce r = true ∧ ∃ e ∈ rows, e.2.1.edit.deleted = false ∧
      ∃ d y, At 0 (root e.2.2) d y ∧ (10 < d ∨ amountOK (amount e.2.2.decode y) = false) := by
  rw [← Bool.not_eq_true,check_iff]
  simp only [Valid,Classical.not_forall,Classical.not_imp,Nat.not_le,Bool.not_eq_true]
  simp only [Classical.not_and_iff_not_or_not,Nat.not_le,Bool.not_eq_true]
  constructor <;> rintro ⟨a,b,c,d,e,f,g,h⟩ <;> exact ⟨a,b,c,d,e,f,g,h⟩

end XRPL.AmountWalk
