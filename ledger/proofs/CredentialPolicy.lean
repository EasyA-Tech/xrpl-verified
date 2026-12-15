import CommonStages

/-! Credential field checks and permissioned-domain decisions over decoded,
    typed read results. No cryptographic key uniqueness is assumed. -/
namespace XRPL.CredentialPolicy
open CommonStages (ite_eq_iff)

abbrev Id := Fin (2^256)
abbrev Time := Fin (2^32)
abbrev IDs := Option (List Id)

structure Row where
  subject : Nat
  accepted : Bool
  expiry : Option Time

def expired (t : Time) (v : Row) :=
  decide ((v.expiry.getD ⟨2^32-1,by decide⟩).val < t.val)

def fields (fix34 : Bool) : IDs → Int
  | none => 0
  | some ids =>
    if ids.isEmpty || ids.length > 8 then -299
    else if fix34 && ids.any (· == 0) then -299
    else if ids.Nodup then 0 else -299

def Shape (fix34 : Bool) (ids : List Id) :=
  ids ≠ [] ∧ ids.length ≤ 8 ∧ (fix34 = true → 0 ∉ ids) ∧ ids.Nodup

def individual (fix34 : Bool) (src : Nat) (read : Id → Option Row) (id : Id) : Int :=
  if fix34 && id == 0 then 144 else
  match read id with
  | none => 193
  | some row =>
    if row.subject ≠ src then 193 else if !row.accepted then 193 else 0

def scan (f : Id → Int) : List Id → Int
  | [] => 0
  | x :: xs => if f x ≠ 0 then f x else scan f xs

def valid (fix34 : Bool) (src : Nat) (read : Id → Option Row) (ids : IDs) : Int :=
  scan (individual fix34 src read) (ids.getD [])

def Owned (src : Nat) (read : Id → Option Row) (id : Id) :=
  ∃ row, read id = some row ∧ row.subject = src ∧ row.accepted = true

variable {fix34 : Bool} {src : Nat} {read : Id → Option Row} {id : Id}
  {ids : List Id} {t : Time} {v : Row}

theorem expiry_iff : expired t v = true ↔ ∃ e, v.expiry = some e ∧ e.val < t.val := by
  cases h : v.expiry with
  | none =>
    have width := t.isLt
    simp [expired,h]
    omega
  | some e => simp [expired,h]

theorem equality_live (eq : v.expiry = some t) : expired t v = false := by
  simp [expired,eq]

theorem fields_iff : fields fix34 (some ids) = 0 ↔ Shape fix34 ids := by
  simp [fields,Shape,ite_eq_iff,and_assoc]

theorem first (f : Id → Int) (before after : List Id) (ok : ∀ i ∈ before, f i = 0)
    (bad : f id ≠ 0) : scan f (before ++ id :: after) = f id := by
  induction before with
  | nil => simp [scan,bad]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    simp [scan,ok.1,ih ok.2]

theorem scan_iff (f : Id → Int) : scan f ids = 0 ↔ ∀ i ∈ ids, f i = 0 := by
  induction ids with
  | nil => simp [scan]
  | cons i ids ih => simp [scan,ite_eq_iff,ih]

theorem individual_iff : individual fix34 src read id = 0 ↔
    (fix34 = true → id ≠ 0) ∧ Owned src read id := by
  cases e : read id <;> simp [individual,Owned,e,ite_eq_iff,and_assoc]

theorem valid_iff (form : fields fix34 (some ids) = 0) :
    valid fix34 src read (some ids) = 0 ↔ ∀ i ∈ ids, Owned src read i := by
  have good := (fields_iff.mp form).2.2.1
  simp only [valid,Option.getD,scan_iff,individual_iff]
  constructor
  · exact fun h i hi => (h i hi).2
  exact fun h i hi => ⟨fun fix eq => good fix (eq ▸ hi),h i hi⟩

theorem bad_credential (form : fields fix34 (some ids) = 0) :
    valid fix34 src read (some ids) = 193 ↔ ∃ i ∈ ids, ¬Owned src read i := by
  have allowed : valid fix34 src read (some ids) = 0 ∨ valid fix34 src read (some ids) = 193 := by
    have ok := (fields_iff.mp form).2.2.1
    clear form
    change scan _ ids = 0 ∨ scan _ ids = 193
    induction ids with
    | nil => exact Or.inl rfl
    | cons i xs ih =>
      have nonzero : ¬(fix34 = true ∧ i = 0) := fun h => ok h.1 (by simp [h.2])
      have step := ih fun h hit => ok h (List.mem_cons_of_mem i hit)
      rw [scan]
      split
      · rename_i bad
        right
        unfold individual at *
        simp only [Bool.and_eq_true,beq_iff_eq,nonzero,if_false] at *
        cases f : read i <;> simp [f] at *
        split at bad <;> simp_all
      exact step
  rw [← show valid fix34 src read (some ids) ≠ 0 ↔ valid fix34 src read (some ids) = 193 by omega,
    Ne,valid_iff form]
  simp

end XRPL.CredentialPolicy
