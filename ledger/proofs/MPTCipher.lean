import MPTFacts

/-! Confidential MPToken holder fields. Ciphertext is observed as optional
    byte strings, and the version is an optional UInt32 field. -/
namespace XRPL.MPTCipher
open MPTFacts
open SHAMap (Blob)

inductive Field where
  | inbox | spending | issuer | auditor
  deriving Repr, DecidableEq

def value (c : Cipher) : Field → Option Blob
  | .inbox => c.inbox
  | .spending => c.spending
  | .issuer => c.issuer
  | .auditor => c.auditor

def encrypted (c : Cipher) :=
  c.spending.isSome || c.inbox.isSome || c.issuer.isSome || c.auditor.isSome

def inconsistent (c : Cipher) :=
  c.inbox.isSome != c.spending.isSome || c.inbox.isSome != c.issuer.isSome ||
    (c.auditor.isSome && !c.issuer.isSome)

def altered (v : Row) (f : Field) :=
  let last := value (new v).cipher f
  if last.isNone then false
  else if !oldToken v then true
  else value (old v).cipher f != last

def modified (v : Row) :=
  altered v .inbox || altered v .spending || altered v .issuer || altered v .auditor

def stale (v : Row) :=
  let a := (old v).cipher
  let b := (new v).cipher
  oldToken v && a.spending.isSome && a.spending != b.spending && a.version == b.version

def Consistent (c : Cipher) : Prop :=
  (c.inbox.isSome = true ∧ c.spending.isSome = true ∧ c.issuer.isSome = true) ∨
  (c.inbox = none ∧ c.spending = none ∧ c.issuer = none ∧ c.auditor = none)

def Preserved (v : Row) : Prop :=
  ∀ f data, value (new v).cipher f = some data →
    oldToken v = true ∧ value (old v).cipher f = some data

def Current (v : Row) : Prop :=
  oldToken v = true → (old v).cipher.spending.isSome = true →
  (old v).cipher.spending ≠ (new v).cipher.spending →
    (old v).cipher.version ≠ (new v).cipher.version

variable {c : Cipher} {v : Row} {f : Field}

theorem encrypted_iff :
    encrypted c = true ↔ ∃ f, (value c f).isSome = true := by
  rw [encrypted]
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((s|i)|a)|b)
    · exact ⟨.spending,s⟩
    · exact ⟨.inbox,i⟩
    · exact ⟨.issuer,a⟩
    · exact ⟨.auditor,b⟩
  · rintro ⟨g,h⟩
    cases g with
    | inbox => exact Or.inl (Or.inl (Or.inr h))
    | spending => exact Or.inl (Or.inl (Or.inl h))
    | issuer => exact Or.inl (Or.inr h)
    | auditor => exact Or.inr h

theorem consistency_iff : inconsistent c = false ↔ Consistent c := by
  cases a : c.inbox <;> cases b : c.spending <;> cases i : c.issuer <;>
    cases d : c.auditor <;> simp [inconsistent,Consistent,a,b,i,d]

theorem altered_iff :
    altered v f = false ↔ ∀ data, value (new v).cipher f = some data →
      oldToken v = true ∧ value (old v).cipher f = some data := by
  cases h : value (new v).cipher f <;> cases o : oldToken v <;>
    simp [altered,h,o]

theorem modified_iff : modified v = false ↔ Preserved v := by
  simp only [modified,Bool.or_eq_false_iff,altered_iff]
  constructor
  · rintro ⟨⟨⟨i,s⟩,a⟩,b⟩ f
    cases f
    · exact i
    · exact s
    · exact a
    · exact b
  · exact fun h => ⟨⟨⟨h _,h _⟩,h _⟩,h _⟩

theorem stale_iff : stale v = false ↔ Current v := by
  simp only [stale,Current,← Bool.not_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  simp [and_assoc]

theorem clear (v : Row) (none : encrypted (new v).cipher = false) :
    modified v = false := by
  rw [modified_iff]
  intro f d hit
  have any := encrypted_iff.mpr (show ∃ j, (value (new v).cipher j).isSome = true from
    ⟨f,by rw [hit]; rfl⟩)
  rw [none] at any
  contradiction

theorem present (h : Consistent c) (seen : encrypted c = true) :
    c.inbox.isSome = true ∧ c.spending.isSome = true ∧ c.issuer.isSome = true := by
  rcases h with yes|⟨a,b,d,e⟩
  · exact yes
  · simp [encrypted,a,b,d,e] at seen

theorem no_creation (p : Preserved v) (missing : oldToken v = false) :
    encrypted (new v).cipher = false := by
  apply Bool.eq_false_iff.mpr
  intro any
  obtain ⟨f,h⟩ := encrypted_iff.mp any
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp h
  exact Bool.false_ne_true (missing.symm.trans (p f d hd).1)

theorem cannot_reuse (current : Current v) (prior : oldToken v = true)
    (funded : encrypted (old v).cipher = true) (consistent : Consistent (old v).cipher)
    (same : (old v).cipher.version = (new v).cipher.version) :
    (old v).cipher.spending = (new v).cipher.spending := by
  apply Classical.byContradiction
  intro changed
  exact current prior (present consistent funded).2.1 changed same

end XRPL.MPTCipher
