import DelegateFields

/-! Granular TrustSet. For Issue amounts the release compares asset
    class and currency plus sign, exponent and mantissa. -/
namespace XRPL.DelegateTrust
open DelegateFields
open DelegateSet (Row)
open DelegateUtils (values)
open CommonStages (Early)

def family : Family := ⟨20,[
  ⟨65537,20,0xc0010000,[393219]⟩,
  ⟨65538,20,0xc0100000,[393219]⟩,
  ⟨65539,20,0xc0200000,[393219]⟩],by decide⟩

structure Amount where
  currency : Nat
  issuer : Nat
  negative : Bool
  exponent : Int
  mantissa : Nat
  deriving DecidableEq, Repr

structure Line where
  low : Amount
  high : Amount
  deriving DecidableEq, Repr

structure Packet where
  account : Nat
  limit : Amount
  flags : Nat := 0
  qualityIn : Bool := false
  qualityOut : Bool := false
  deriving DecidableEq, Repr

abbrev Key := Nat × Nat × Nat
abbrev Lines := Key → Option Line

def key (account issuer currency : Nat) : Key :=
  (min account issuer,max account issuer,currency)

def current (x : Packet) (l : Line) :=
  if x.account > x.limit.issuer then l.high else l.low

def equal (a b : Amount) :=
  a.currency == b.currency && a.negative == b.negative && a.exponent == b.exponent &&
    a.mantissa == b.mantissa

def semantic (x : Packet) (old : Option Line) : Early :=
  match old with
  | none => .noDelegate
  | some l =>
    if equal (current x l) {x.limit with issuer := x.account} then .success else .noDelegate

def codes (x : Packet) := [393219] ++ need x.qualityIn 131092 ++ need x.qualityOut 131093

def check (d : Nat) (row : Option Row) (x : Packet) (old : Option Line) :=
  DelegateUtils.check (some d) row family.kind x.flags (codes x) (semantic x old)

def run (t : DelegateGrant.Table) (lines : Lines) (d : Nat) (x : Packet) :=
  check d (t x.account d) x (lines (key x.account x.limit.issuer x.limit.currency))

variable {x : Packet} {old : Option Line} {l : Line} {row : Option Row} {d : Nat}

theorem key_symm (a b c : Nat) : key a b c = key b a c := by
  rw [key,key,Nat.min_comm a b,Nat.max_comm a b]

theorem key_iff {a b c d e f : Nat} : key a b c = key d e f ↔
    c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  simp [key]
  omega

theorem semantic_iff : semantic x old = .success ↔
    ∃ line, old = some line ∧ equal (current x line) x.limit = true := by
  cases old <;> simp [semantic,equal,and_assoc]

theorem same_limit (stored : (current x l).issuer = x.account) :
    semantic x (some l) = .success ↔ current x l = {x.limit with issuer := x.account} := by
  rw [semantic_iff]
  simp only [Option.some.injEq,exists_eq_left']
  generalize current x l = obs at stored ⊢
  cases obs
  simp only at stored
  simp [equal,stored,and_assoc]

theorem has_iff : held family row ↔
    65537 ∈ values row ∨ 65538 ∈ values row ∨ 65539 ∈ values row := by
  simp [held,family]

theorem shape_iff (h : held family row) : fields family row (codes x) ↔
    x.qualityIn = false ∧ x.qualityOut = false := by
  have same : ∀ p ∈ family.entries, p.fields = [393219] := by decide
  have good : covers family row 393219 := (uniform h same).mpr (.inr (by decide))
  have bad : ∀ v ∈ [131092,131093], ¬covers family row v := by
    simp only [uniform h same]
    decide
  simp only [codes,allowed_append,allowed_single,allowed_need,good,
    bad 131092 (by decide),bad 131093 (by decide)]
  simp

theorem check_iff : check d row x old = .success ↔ 21 ∈ values row ∨
    ((65537 ∈ values row ∨ 65538 ∈ values row ∨ 65539 ∈ values row) ∧
      flags family row x.flags ∧ x.qualityIn = false ∧ x.qualityOut = false ∧
      ∃ line, old = some line ∧ equal (current x line) x.limit = true) := by
  rw [check,DelegateFields.check_iff,semantic_iff,← has_iff,
    show family.kind+1 = 21 by rfl]
  by_cases h : held family row
  · rw [shape_iff h,and_assoc (a := x.qualityIn = false)]
  simp [h]

theorem restrictions (bounded : x.flags < 2^32) (limited : 21 ∉ values row)
    (pass : check d row x old = .success) :
    x.flags &&& 0x3fceffff = 0 ∧
    (x.flags.testBit 16 = true → 65537 ∈ values row) ∧
    (x.flags.testBit 20 = true → 65538 ∈ values row) ∧
    (x.flags.testBit 21 = true → 65539 ∈ values row) := by
  have ok := ((check_iff.mp pass).resolve_left limited).2.1
  exact ⟨ceiling (word := 0xc0310000) bounded ok (by decide),
    fun h => one_bit bounded ok h (by decide),fun h => one_bit bounded ok h (by decide),
    fun h => one_bit bounded ok h (by decide)⟩

theorem existing (limited : 21 ∉ values row) (pass : check d row x old = .success) :
    ∃ line, old = some line ∧ equal (current x line) x.limit = true :=
  ((check_iff.mp pass).resolve_left limited).2.2.2.2

theorem unchanged (limited : 21 ∉ values row) (pass : check d row x (some l) = .success)
    (stored : (current x l).issuer = x.account) :
    current x l = {x.limit with issuer := x.account} :=
  (same_limit stored).mp (semantic_iff.mpr (existing limited pass))

theorem no_creation : check d row x none = .success ↔ 21 ∈ values row := by
  simp [check_iff]

end XRPL.DelegateTrust
