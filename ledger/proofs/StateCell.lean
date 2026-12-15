import Accounting

/-! Single-key abstraction of ApplyStateTable. Values are the fields seen
    by the projected XRP visitor. A token denotes a stable SLE pointer. -/
namespace XRPL.StateCell
open Accounting (Entry Change)

structure Item where
  token : Nat
  value : Entry
  deriving Repr, DecidableEq

inductive Cell where
  | empty
  | cache (x : Item)
  | erase (x : Item)
  | insert (x : Item)
  | modify (x : Item)
  deriving Repr, DecidableEq

inductive Op where
  | peek (token : Nat) (matchesType : Bool)
  | insert (x : Item)
  | replace (x : Item)
  | rawErase (x : Item)
  | update (token : Nat)
  | erase (token : Nat)
  | write (token : Nat) (value : Entry)
  deriving Repr, DecidableEq

inductive Fault where
  | missing
  | unknown
  | doubleErase
  | alreadyCached
  | alreadyInserted
  | alreadyModified
  | alreadyErased
  | caller
  deriving Repr, DecidableEq

def stored : Cell → Option Item
  | .empty => none
  | .cache x | .erase x | .insert x | .modify x => some x

def visible (base : Option Entry) : Cell → Option Entry
  | .empty => base
  | .erase _ => none
  | .cache x | .insert x | .modify x => some x.value

def read (base : Option Entry) (c : Cell) (matchesType : Bool) : Option Entry :=
  if matchesType then visible base c else none

def existsAt (base : Option Entry) (c : Cell) (matchesType : Bool) : Bool :=
  match c with
  | .empty => base.isSome && matchesType
  | .erase _ => false
  | _ => matchesType

def peek (base : Option Entry) (c : Cell) (token : Nat) (matchesType : Bool) : Cell × Option Item :=
  match c with
  | .empty =>
    match base with
    | some x => if matchesType then (.cache ⟨token,x⟩,some ⟨token,x⟩) else (.empty,none)
    | none => (.empty,none)
  | .erase _ => (c,none)
  | _ => (c,if matchesType then stored c else none)

def insert (c : Cell) (x : Item) : Except Fault Cell :=
  match c with
  | .empty => .ok (.insert x)
  | .cache _ => .error .alreadyCached
  | .insert _ => .error .alreadyInserted
  | .modify _ => .error .alreadyModified
  | .erase _ => .ok (.modify x)

def replace (c : Cell) (x : Item) : Except Fault Cell :=
  match c with
  | .empty | .cache _ | .modify _ => .ok (.modify x)
  | .insert _ => .ok (.insert x)
  | .erase _ => .error .alreadyErased

def rawErase (c : Cell) (x : Item) : Except Fault Cell :=
  match c with
  | .empty | .cache _ | .modify _ => .ok (.erase x)
  | .insert _ => .ok .empty
  | .erase _ => .error .doubleErase

def erase (c : Cell) (token : Nat) : Except Fault Cell :=
  match stored c with
  | none => .error .missing
  | some x => if x.token ≠ token then .error .unknown else rawErase c x

def update (c : Cell) (token : Nat) : Except Fault Cell :=
  match stored c with
  | none => .error .missing
  | some x => if x.token ≠ token then .error .unknown else replace c x

/-- In-place mutation of the retained pointer, separate from announcing
    the update. Writes to a retained erased item affect its final fields. -/
def write (c : Cell) (token : Nat) (value : Entry) : Except Fault Cell :=
  match stored c with
  | none => .error .missing
  | some x =>
    if x.token ≠ token then .error .unknown
    else .ok (match c with
      | .empty => .empty
      | .cache _ => .cache ⟨token,value⟩
      | .erase _ => .erase ⟨token,value⟩
      | .insert _ => .insert ⟨token,value⟩
      | .modify _ => .modify ⟨token,value⟩)

def dispatch (base : Option Entry) (c : Cell) : Op → Except Fault Cell
  | .peek n b => .ok (peek base c n b).1
  | .insert x => insert c x
  | .replace x => replace c x
  | .rawErase x => rawErase c x
  | .update n => update c n
  | .erase n => erase c n
  | .write n v => write c n v

/-- Additional RawView requirements for first writes to a slot. -/
def caller (base : Option Entry) (c : Cell) : Op → Bool
  | .insert _ => (visible base c).isNone
  | .replace _ | .rawErase _ => (visible base c).isSome
  | _ => true

/-- Preserve the table's local failures. Separately reject violation of
    a caller obligation that the original function need not check. -/
def checked (base : Option Entry) (c : Cell) (o : Op) : Except Fault Cell :=
  match dispatch base c o with
  | .error e => .error e
  | .ok v => if caller base c o then .ok v else .error .caller

def step (base : Option Entry) (c : Cell) (o : Op) := (checked base c o).toOption

def Valid (base : Option Entry) : Cell → Prop
  | .empty => True
  | .cache _ | .modify _ | .erase _ => base.isSome = true
  | .insert _ => base = none

def registered (base : Option Entry) : Cell → Prop
  | .cache x => base = some x.value
  | _ => True

def applied (base : Option Entry) : Cell → Option Entry
  | .empty | .cache _ => base
  | .erase _ => none
  | .insert x | .modify x => some x.value

def visit (base : Option Entry) : Cell → Option Change
  | .empty | .cache _ => none
  | .erase x => some ⟨base,x.value,true⟩
  | .insert x => some ⟨none,x.value,false⟩
  | .modify x => some ⟨base,x.value,false⟩

def frame (base : Option Entry) : Cell → Option Entry
  | .empty | .cache _ => base
  | _ => none

def active : Cell → Bool
  | .empty | .cache _ => false
  | _ => true

def forward : Cell → Option Op
  | .empty | .cache _ => none
  | .erase x => some (.rawErase x)
  | .insert x => some (.insert x)
  | .modify x => some (.replace x)

variable {base : Option Entry} {c v : Cell} {o : Op}

theorem checked_iff :
    step base c o = some v ↔ dispatch base c o = .ok v ∧ caller base c o = true := by
  cases h : dispatch base c o <;> cases k : caller base c o <;> simp [step,checked,h,k,Except.toOption]

theorem exists_iff (b : Option Entry) (c : Cell) (t : Bool) :
    existsAt b c t = (read b c t).isSome := by
  cases c <;> cases t <;> simp [existsAt,read,visible]

theorem peek_read (b : Option Entry) (c : Cell) (n : Nat) (t : Bool) :
    (peek b c n t).2.map Item.value = read b c t := by
  cases c <;> cases t <;> cases b <;> rfl

theorem peek_stable (b : Option Entry) (c : Cell) (n : Nat) (t : Bool) :
    visible b (peek b c n t).1 = visible b c ∧
    applied b (peek b c n t).1 = applied b c ∧ visit b (peek b c n t).1 = visit b c := by
  cases c <;> cases t <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem step_peek (b : Option Entry) (c : Cell) (n : Nat) (t : Bool) :
    step b c (.peek n t) = some (peek b c n t).1 := checked_iff.mpr ⟨rfl,rfl⟩

theorem visible_iff (b : Option Entry) (c : Cell) : applied b c = visible b c ↔ registered b c := by
  cases c <;> simp [applied,visible,registered]

theorem valid (h : Valid base c) (ok : step base c o = some v) : Valid base v := by
  obtain ⟨transition,request⟩ := checked_iff.mp ok
  cases o with
  | peek n t =>
    cases c <;> cases base <;> cases t <;> cases transition <;> first | exact h | rfl | trivial
  | insert x =>
    cases c <;> simp [dispatch,insert,caller,visible,Valid] at transition request h
    all_goals subst v; simp_all [Valid]
  | replace x =>
    cases c <;> simp [dispatch,replace,caller,visible,Valid] at transition request h
    all_goals subst v; simp_all [Valid]
  | rawErase x =>
    cases c <;> simp [dispatch,rawErase,caller,visible,Valid] at transition request h
    all_goals subst v; simp_all [Valid]
  | update n =>
    cases c <;> simp only [dispatch,update,stored] at transition
    all_goals repeat' first | split at transition | contradiction
    all_goals cases transition <;> exact h
  | erase n =>
    cases c <;> simp only [dispatch,erase,stored] at transition
    all_goals repeat' first | split at transition | contradiction
    all_goals cases transition <;> first | exact h | trivial
  | write n e =>
    cases c <;> simp only [dispatch,write,stored] at transition
    all_goals repeat' first | split at transition | contradiction
    all_goals cases transition <;> exact h

theorem active_visit (b : Option Entry) (c : Cell) : (visit b c).isSome = active c := by
  cases c <;> rfl

theorem active_forward (c : Cell) : (forward c).isSome = active c := by cases c <;> rfl

theorem before_entry (h : Valid base c) {change : Change} (hit : visit base c = some change) :
    change.before = base ∧ Accounting.liveAfter change = applied base c ∧ frame base c = none := by
  cases c <;> cases hit <;> simp_all [Accounting.liveAfter,applied,frame,Valid]

theorem silent (miss : visit base c = none) :
    frame base c = base ∧ applied base c = base := by
  cases c <;> cases miss <;> exact ⟨rfl,rfl⟩

theorem deletion (b : Option Entry) (x : Item) :
    visit b (.erase x) = some ⟨b,x.value,true⟩ ∧
    applied b (.erase x) = none ∧ visible b (.erase x) = none := ⟨rfl,rfl,rfl⟩

theorem same_value_modified (x : Item) :
    visit (some x.value) (.modify x) = some (Accounting.change x.value x.value) := rfl

theorem insert_then_erase (x : Item) :
    step none .empty (.insert x) = some (.insert x) ∧
    step none (.insert x) (.erase x.token) = some .empty ∧
    visit none .empty = none := by
  refine ⟨rfl,checked_iff.mpr ⟨?_,rfl⟩,rfl⟩
  simp [dispatch,erase,stored,rawErase]

theorem erase_then_insert (b : Entry) (x y : Item) :
    step (some b) (.modify x) (.erase x.token) = some (.erase x) ∧
    step (some b) (.erase x) (.insert y) = some (.modify y) ∧
    visit (some b) (.modify y) = some (Accounting.change b y.value) := by
  refine ⟨checked_iff.mpr ⟨?_,rfl⟩,rfl,rfl⟩
  simp [dispatch,erase,stored,rawErase]

theorem raw_erase_replaces (b : Entry) (x y : Item) :
    step (some b) (.cache x) (.rawErase y) = some (.erase y) ∧
    step (some b) (.modify x) (.rawErase y) = some (.erase y) ∧
    visit (some b) (.erase y) = some (Accounting.erase b y.value) := ⟨rfl,rfl,rfl⟩

theorem guard_example (b : Entry) (x : Item) :
    dispatch (some b) .empty (.insert x) = .ok (.insert x) ∧
    checked (some b) .empty (.insert x) = .error .caller ∧
    checked none .empty (.replace x) = .error .caller ∧
    checked none .empty (.rawErase x) = .error .caller := ⟨rfl,rfl,rfl,rfl⟩

theorem wrong_token {n : Nat} {x : Item} (held : stored c = some x) (foreign : x.token ≠ n) :
    update c n = .error .unknown ∧ erase c n = .error .unknown := by
  simp [update,erase,held,foreign]

theorem double_erase (x : Item) :
    erase (.erase x) x.token = .error .doubleErase ∧
    update (.erase x) x.token = .error .alreadyErased := by
  simp [erase,update,stored,rawErase,replace]

theorem pending (x : Item) (b : Entry) (ne : x.value ≠ b) :
    visit (some b) (.cache x) = none ∧ applied (some b) (.cache x) = some b ∧
    visible (some b) (.cache x) ≠ some b := by simp [visit,applied,visible,ne]

/-- Forward a child cell through the parent's ordinary raw API. -/
def push (b : Option Entry) (p d : Cell) : Option Cell :=
  match forward d with
  | none => some p
  | some a => step b p a

/-- Total normal form used only on compatible parent and child cells. -/
def combine (p d : Cell) : Cell :=
  match d with
  | .empty | .cache _ => p
  | .erase x => match p with
    | .insert _ => .empty
    | _ => .erase x
  | .insert x => match p with
    | .erase _ => .modify x
    | _ => .insert x
  | .modify x => match p with
    | .insert _ => .insert x
    | _ => .modify x

theorem push_ok {p d : Cell} (hp : Valid base p) (hd : Valid (visible base p) d) :
    push base p d = some (combine p d) := by
  cases base <;> cases p <;> cases d <;> first | rfl | simp [Valid,visible] at hp hd

theorem combine_valid {p d : Cell} (hp : Valid base p) (hd : Valid (visible base p) d) :
    Valid base (combine p d) := by
  have success := push_ok hp hd
  cases hit : forward d with
  | none =>
    rw [push,hit] at success
    exact Option.some.inj success ▸ hp
  | some a =>
    rw [push,hit] at success
    exact valid hp success

theorem combine_registered (p d : Cell) (ok : registered base p) :
    registered base (combine p d) := by
  cases p <;> cases d <;> first | exact ok | trivial

theorem combine_applied {p d : Cell} (hp : Valid base p) :
    applied base (combine p d) = applied (applied base p) d := by
  cases p <;> cases d <;> first | rfl | exact hp

theorem combine_read {p d : Cell} (hp : Valid base p) (announced : registered base p) :
    applied base (combine p d) = applied (visible base p) d := by
  rw [combine_applied hp,(visible_iff ..).mpr announced]

theorem combine_empty (d : Cell) :
    applied base (combine .empty d) = applied base d := combine_applied (p := .empty) trivial

theorem combine_neutral (p d : Cell) (miss : forward d = none) : combine p d = p := by
  cases d <;> cases miss <;> rfl

theorem peek_modify (b x : Entry) (n : Nat) :
    let cached : Cell := .cache ⟨n,b⟩
    let pendingCell : Cell := .cache ⟨n,x⟩
    let finalCell : Cell := .modify ⟨n,x⟩
    step (some b) .empty (.peek n true) = some cached ∧
    step (some b) cached (.write n x) = some pendingCell ∧
    step (some b) pendingCell (.update n) = some finalCell ∧
    visit (some b) finalCell = some (Accounting.change b x) := by
  refine ⟨rfl,checked_iff.mpr ⟨?_,rfl⟩,checked_iff.mpr ⟨?_,rfl⟩,rfl⟩
  · simp [dispatch,write,stored]
  · simp [dispatch,update,stored,replace]

end XRPL.StateCell
