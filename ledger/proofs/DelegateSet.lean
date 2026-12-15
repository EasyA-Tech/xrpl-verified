import DelegateRegistry

/-! Typed transaction, lookup and projected state transitions for DelegateSet. -/
namespace XRPL.DelegateSet
open Activation (Rules)

abbrev Key := Nat × Nat

structure Packet where
  account : Nat
  authorize : Nat
  permissions : List Nat
  deriving DecidableEq, Repr

def key (x : Packet) : Key := (x.account, x.authorize)

structure Row where
  account : Nat
  authorize : Nat
  permissions : List Nat
  ownerPage : Nat
  destinationPage : Option Nat
  sponsor : Option Nat
  deriving DecidableEq, Repr

structure Facts where
  ownerExists : Bool := true
  targetExists : Bool := true
  pseudo : Bool := false
  reserve : Int := 0
  ownerPage : Option Nat := some 0
  destinationPage : Option Nat := some 0
  sponsor : Option Nat := none
  removeOwner : Bool := true
  removeDestination : Bool := true
  deriving DecidableEq, Repr

structure Result where
  code : Int
  row : Option Row
  delta : Int
  deriving DecidableEq, Repr

def flight (r : Rules) (x : Packet) : Int :=
  if x.permissions.length > 10 then -252 else
  if x.account = x.authorize then -299 else
  if x.permissions.Nodup ∧ x.permissions.all (DelegateRegistry.delegable r) then 0 else -299

def claim (x : Packet) (old : Option Row) (f : Facts) : Int :=
  if !f.ownerExists then -96 else
  if !f.targetExists then 138 else
  if f.pseudo then 196 else
  if x.permissions.isEmpty && old.isNone then 140 else 0

def fail (old : Option Row) (code : Int) : Result := ⟨code, old, 0⟩

def deleteDelegate (old : Option Row) (f : Facts) : Result :=
  match old with
  | none => fail old 144
  | some a =>
    if !f.removeOwner then fail old (-195) else
    if a.destinationPage.isSome && !f.removeDestination then fail old (-195) else
    if !f.ownerExists then fail old 144 else ⟨0, none, -1⟩

def create (x : Packet) (f : Facts) (p q : Nat) : Row :=
  ⟨x.account, x.authorize, x.permissions, p, some q, f.sponsor⟩

/-- Return the row and delegator's direct owner-count delta after discarding failed writes. -/
def apply (x : Packet) (old : Option Row) (f : Facts) : Result :=
  if !f.ownerExists then fail old (-192) else
  match old with
  | some a =>
    if x.permissions.isEmpty then deleteDelegate old f
    else ⟨0, some { a with permissions := x.permissions }, 0⟩
  | none =>
    if x.permissions.isEmpty then fail old 144 else
    if f.reserve ≠ 0 then fail old f.reserve else
    match f.ownerPage, f.destinationPage with
    | some p, some q => ⟨0, some (create x f p q), 1⟩
    | _, _ => fail old 121

def execute (r : Rules) (x : Packet) (old : Option Row) (f : Facts) : Result :=
  if flight r x ≠ 0 then fail old (flight r x) else
  if claim x old f ≠ 0 then fail old (claim x old f) else apply x old f

theorem flight_iff (r : Rules) (x : Packet) : flight r x = 0 ↔
    x.permissions.length ≤ 10 ∧ x.account ≠ x.authorize ∧ x.permissions.Nodup ∧
    ∀ v ∈ x.permissions, DelegateRegistry.delegable r v = true := by
  unfold flight
  simp only [List.all_eq_true]
  split
  · next h => simp [Nat.not_le.mpr h]
  · next h =>
    simp only [Nat.le_of_not_lt h, true_and]
    split <;> rename_i h' <;> simp [h']

def AtKey (k : Key) (old : Option Row) : Prop :=
  ∀ a, old = some a → (a.account, a.authorize) = k

/-- Well-formedness records eligibility when the permissions were last written. -/
def Well (old : Option Row) : Prop :=
  ∀ a, old = some a → a.account ≠ a.authorize ∧ a.permissions ≠ [] ∧
    a.permissions.length ≤ 10 ∧ a.permissions.Nodup ∧
    ∃ prior : Rules, ∀ v ∈ a.permissions, DelegateRegistry.delegable prior v = true

variable {r : Rules} {x : Packet} {old : Option Row} {f : Facts}

theorem claim_iff : claim x old f = 0 ↔
    f.ownerExists = true ∧ f.targetExists = true ∧ f.pseudo = false ∧
    (x.permissions = [] → old ≠ none) := by
  cases h : f.ownerExists <;> cases t : f.targetExists <;> cases p : f.pseudo <;>
    simp [claim, h, t, p, not_and]

theorem execute_iff : (execute r x old f).code = 0 ↔
    flight r x = 0 ∧ claim x old f = 0 ∧ (apply x old f).code = 0 := by
  by_cases pass : flight r x = 0 <;> by_cases ok : claim x old f = 0 <;>
    simp [execute, pass, ok, fail]

theorem executed (ok : (execute r x old f).code = 0) :
    execute r x old f = apply x old f := by
  obtain ⟨flight_ok, claim_ok, _⟩ := execute_iff.mp ok
  simp [execute, flight_ok, claim_ok]

theorem write (ok : (execute r x old f).code = 0) :
    ∀ a, (execute r x old f).row = some a → a.permissions = x.permissions ∧
      a.permissions ≠ [] ∧ (old = none → (a.account, a.authorize) = key x) ∧
      ∀ b, old = some b → a = { b with permissions := x.permissions } := by
  rw [executed ok]
  obtain ⟨_, ho, ha⟩ := execute_iff.mp ok
  have owner := (claim_iff.mp ho).1
  cases old with
  | none =>
    have nz : x.permissions ≠ [] := fun h => (claim_iff.mp ho).2.2.2 h rfl
    cases p : f.ownerPage <;> cases q : f.destinationPage <;>
      by_cases bal : f.reserve = 0 <;>
      simp [apply, owner, nz, p, q, bal, fail, create, key]
  | some b =>
    by_cases nz : x.permissions = []
    · cases p : f.removeOwner <;> cases q : b.destinationPage <;>
        cases t : f.removeDestination <;>
        simp [apply, owner, nz, deleteDelegate, p, q, t, fail] at ha ⊢
    · simp [apply, owner, nz]

inductive Effect (x : Packet) (f : Facts) : Option Row → Result → Prop
  | failed (old : Option Row) (code : Int) (bad : code ≠ 0) : Effect x f old (fail old code)
  | created (p q : Nat) (reserve : f.reserve = 0)
      (pages : f.ownerPage = some p ∧ f.destinationPage = some q)
      (nonempty : x.permissions ≠ []) : Effect x f none ⟨0, some (create x f p q), 1⟩
  | updated (a : Row) (nonempty : x.permissions ≠ []) :
      Effect x f (some a) ⟨0, some { a with permissions := x.permissions }, 0⟩
  | deleted (a : Row) (empty : x.permissions = [])
      (removed : f.removeOwner = true ∧ (a.destinationPage ≠ none → f.removeDestination = true)) :
      Effect x f (some a) ⟨0, none, -1⟩

theorem apply_effect : Effect x f old (apply x old f) := by
  unfold apply
  split
  · exact .failed _ _ (by decide)
  next h =>
    cases old with
    | none =>
      simp only [List.isEmpty_iff]
      split
      · exact .failed _ _ (by decide)
      next nonempty =>
        split
        · exact .failed _ _ (by assumption)
        next bal =>
          cases p : f.ownerPage <;> cases q : f.destinationPage
          all_goals first | exact .failed _ _ (by decide) |
            exact .created _ _ (by simpa using bal) ⟨p, q⟩ nonempty
    | some a =>
      simp only [List.isEmpty_iff]
      split
      · next empty =>
        simp only [deleteDelegate,h, if_false]
        split
        · exact .failed _ _ (by decide)
        next owner =>
          split
          · exact .failed _ _ (by decide)
          next dest => exact .deleted _ empty ⟨by simpa using owner, by cases p : a.destinationPage <;> simp_all⟩
      · exact .updated _ (by assumption)

theorem effect : Effect x f old (execute r x old f) := by
  unfold execute
  split
  · exact .failed _ _ (by assumption)
  split
  · exact .failed _ _ (by assumption)
  exact apply_effect

theorem rollback (bad : (execute r x old f).code ≠ 0) :
    (execute r x old f).row = old ∧ (execute r x old f).delta = 0 := by
  have h := effect (r := r) (old := old) (f := f) (x := x)
  generalize execute r x old f = z at bad h ⊢
  cases h <;> simp [fail] at bad ⊢

theorem preserves_key (prior : AtKey (key x) old) : AtKey (key x) (execute r x old f).row := by
  have h := effect (r := r) (old := old) (f := f) (x := x)
  generalize execute r x old f = z at h ⊢
  cases h <;> simp [AtKey,fail,create,key] at prior ⊢ <;> assumption

theorem preserves (prior : AtKey (key x) old) (well : Well old) : Well (execute r x old f).row := by
  by_cases ok : (execute r x old f).code = 0
  · intro a eq
    have pair := preserves_key prior a eq
    have fields := Prod.mk.inj pair
    obtain ⟨perms, nonempty, _⟩ := write ok a eq
    obtain ⟨bound, distinct, nodup, valid⟩ := (flight_iff r x).mp (execute_iff.mp ok).1
    exact ⟨fun h => distinct (fields.1.symm.trans (h.trans fields.2)),
      nonempty, perms.symm ▸ bound, perms.symm ▸ nodup, ⟨r, perms.symm ▸ valid⟩⟩
  · rwa [(rollback ok).1]

def units (old : Option Row) : Int := if old.isSome then 1 else 0

theorem accounting (r : Rules) (x : Packet) (old : Option Row) (f : Facts) :
    units (execute r x old f).row = units old + (execute r x old f).delta := by
  have h := effect (r := r) (old := old) (f := f) (x := x)
  generalize execute r x old f = z at h ⊢
  cases h <;> simp [units,fail]


end XRPL.DelegateSet
