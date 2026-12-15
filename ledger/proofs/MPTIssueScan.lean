import MPTFacts

/-! Ordered stale/terminal callbacks for ValidMPTIssuance. -/
namespace XRPL.MPTIssueScan
open MPTFacts
open Activation (Rules)
open FreezeLines (Flags)

inductive Kind where
  | openIssue | closeIssue | openToken | closeToken
  deriving Repr, DecidableEq

open Kind
abbrev Word := BitVec 32

def mark (k : Kind) (v : Row) : Bool :=
  match k with
  | openIssue => newIssue v && !deleted v && !previous v
  | closeIssue => newIssue v && deleted v
  | openToken => newToken v && !deleted v && !previous v
  | closeToken => newToken v && deleted v

def revised (v : Row) := newIssue v && !deleted v && previous v

def changed (v : Row) := revised v && (old v).reference != (new v).reference
def assigned (v : Row) := mark openIssue v && (new v).reference.isSome
def self (v : Row) := mark openToken v && issuer (post v).side.issuanceID == (post v).holder

def dropped (v : Row) : Flags :=
  if revised v then (old v).flags &&& ~~~(new v).flags &&& ~~~(1#32) else 0

def capture (r : Rules) (v : Row) :=
  (mark closeToken v && (legacy r || modern r)) ||
  (legacy r && deleted v && newLine v)

def vault (env : Env) (v : Row) : Bool :=
  if newToken v then env.vault (post v).holder
  else env.vault (extra v).low || env.vault (extra v).high

def funded (v : Row) := newToken v && (post v).side.amount != 0

structure Scan where
  tally : Kind → Word := fun _ => 0
  mask : Flags := 0
  moved : Bool := false
  setOnCreate : Bool := false
  issuerToken : Bool := false
  removed : List Row := []

def visit (r : Rules) (s : Scan) (v : Row) : Scan :=
  {tally := fun k => if mark k v then s.tally k + 1 else s.tally k
   mask := s.mask ||| dropped v
   moved := s.moved || (legacy r && changed v)
   setOnCreate := s.setOnCreate || (legacy r && assigned v)
   issuerToken := s.issuerToken || self v
   removed := if capture r v then s.removed ++ [v] else s.removed}

def fold (r : Rules) (rs : List Row) (s : Scan := {}) := rs.foldl (visit r) s
def count (rs : List Row) (k : Kind) := (rs.filter (mark k)).length

variable {r : Rules} {rs : List Row} {v : Row} {env : Env}

theorem count_cons (k : Kind) (v : Row) (rs : List Row) :
    count (v :: rs) k = (mark k v).toNat + count rs k := by
  cases h : mark k v <;> simp [count,h,Nat.add_comm]

theorem count_le (rs : List Row) (k : Kind) : count rs k ≤ rs.length :=
  List.length_filter_le _ _

theorem disjoint (v : Row) :
    (mark openToken v).toNat + (mark closeToken v).toNat ≤ 1 := by
  cases t : newToken v <;> cases d : deleted v <;> cases h : previous v <;>
    simp [mark,t,d,h]

theorem combined (rs : List Row) :
    count rs openToken + count rs closeToken ≤ rs.length := by
  induction rs with
  | nil => simp [count]
  | cons v rs ih =>
    rw [count_cons,count_cons,List.length_cons]
    have := disjoint v
    omega

theorem tally_fold (r : Rules) (rs : List Row) (s : Scan) (k : Kind) :
    (fold r rs s).tally k = s.tally k + BitVec.ofNat 32 (count rs k) := by
  induction rs generalizing s with
  | nil => simp [fold,count]
  | cons v rs ih =>
    change (fold r rs (visit r s v)).tally k = _
    rw [ih,count_cons,BitVec.ofNat_add]
    cases h : mark k v <;> simp [visit,h,BitVec.add_assoc]

theorem counts (r : Rules) (size : rs.length < 2^32) (k : Kind) :
    ((fold r rs).tally k).toNat = count rs k := by
  rw [tally_fold]
  have bound := Nat.lt_of_le_of_lt (count_le rs k) size
  simp [Nat.mod_eq_of_lt bound]

theorem total (r : Rules) (size : rs.length < 2^32) :
    ((fold r rs).tally openToken + (fold r rs).tally closeToken).toNat =
      count rs openToken + count rs closeToken := by
  rw [BitVec.toNat_add,counts r size,counts r size,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (combined rs) size)]

theorem or_zero (x y : Flags) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  simp [BitVec.eq_of_getLsbD_eq_iff,BitVec.getLsbD_or,BitVec.getLsbD_zero,
    Bool.or_eq_false_iff,forall_and]

def Sticky (v : Row) := revised v = true →
  ∀ j < 32, j ≠ 0 → (old v).flags.getLsbD j = true → (new v).flags.getLsbD j = true

theorem dropped_iff : dropped v = 0 ↔ Sticky v := by
  unfold dropped Sticky
  cases h : revised v with
  | false => simp
  | true =>
    simp only [if_true,forall_const,BitVec.eq_of_getLsbD_eq_iff,BitVec.getLsbD_and,
      BitVec.getLsbD_not,BitVec.getLsbD_one,BitVec.getLsbD_zero]
    constructor
    · intro ok j lt nz
      have yes := ok j lt
      simp [lt,nz] at yes
      exact yes
    · intro ok j lt
      by_cases eq : j = 0
      · simp [eq]
      · simpa [lt,eq] using ok j lt eq

theorem no_drops (r : Rules) (rs : List Row) (s : Scan) :
    (fold r rs s).mask = 0 ↔ s.mask = 0 ∧ ∀ v ∈ rs, Sticky v := by
  induction rs generalizing s with
  | nil => simp [fold]
  | cons v rs ih =>
    change (fold r rs (visit r s v)).mask = 0 ↔ _
    rw [ih]
    simp only [visit,or_zero,dropped_iff,List.forall_mem_cons,and_assoc]

theorem flags (r : Rules) (rs : List Row) (s : Scan) :
    (fold r rs s).moved = (s.moved || (legacy r && rs.any changed)) ∧
    (fold r rs s).setOnCreate = (s.setOnCreate || (legacy r && rs.any assigned)) ∧
    (fold r rs s).issuerToken = (s.issuerToken || rs.any self) := by
  induction rs generalizing s with
  | nil => simp [fold]
  | cons v rs ih =>
    obtain ⟨a,b,c⟩ := ih (visit r s v)
    simp only [fold,List.foldl_cons] at *
    rw [a,b,c]
    cases h : legacy r <;> simp [visit,h,Bool.or_assoc]

theorem removed (r : Rules) (rs : List Row) (s : Scan) :
    (fold r rs s).removed = s.removed ++ rs.filter (capture r) := by
  induction rs generalizing s with
  | nil => simp [fold]
  | cons v rs ih =>
    change (fold r rs (visit r s v)).removed = _
    rw [ih]
    cases h : capture r v <;> simp [visit,h,List.append_assoc]

def protectsReference (r : Rules) (tx : Nat) (env : Env) (s : Scan) :=
  if legacy r then
    !(s.moved || (s.setOnCreate && tx != 65) || (tx != 67 && s.removed.any (vault env)))
  else true

def protectsBalance (r : Rules) (s : Scan) :=
  if modern r then !(s.mask != 0 || s.removed.any funded) else true

def Reference (r : Rules) (tx : Nat) (env : Env) (rs : List Row) : Prop :=
  legacy r = true →
    (∀ v ∈ rs, revised v = true → (old v).reference = (new v).reference) ∧
    (tx ≠ 65 → ∀ v ∈ rs, mark openIssue v = true → (new v).reference = none) ∧
    (tx ≠ 67 → ∀ v ∈ rs, deleted v = true →
      (newToken v = true → env.vault (post v).holder = false) ∧
      (newLine v = true → env.vault (extra v).low = false ∧ env.vault (extra v).high = false))

def Balance (r : Rules) (rs : List Row) : Prop :=
  modern r = true →
    (∀ v ∈ rs, Sticky v) ∧
    (∀ v ∈ rs, mark closeToken v = true → (post v).side.amount = 0)

def ExcludesIssuer (rs : List Row) : Prop :=
  ∀ v ∈ rs, mark openToken v = true → issuer (post v).side.issuanceID ≠ (post v).holder

variable {tx : Nat}

theorem captured (yes : legacy r = true) (v : Row) :
    capture r v = true ↔ deleted v = true ∧ (newToken v = true ∨ newLine v = true) := by
  simp [capture,mark,yes,and_comm,and_or_left]

theorem distinct_tags (v : Row) : newLine v = true → newToken v = false := by
  simp [newLine,newToken]; omega

theorem reserved (yes : legacy r = true) :
    ((fold r rs).removed.any (vault env)) = false ↔ ∀ v ∈ rs, deleted v = true →
      (newToken v = true → env.vault (post v).holder = false) ∧
      (newLine v = true → env.vault (extra v).low = false ∧ env.vault (extra v).high = false) := by
  rw [removed]
  simp only [List.nil_append,List.any_eq_false,List.mem_filter,captured yes]
  constructor
  · intro h x mem gone
    constructor
    · intro isToken
      simpa [vault,isToken] using h x ⟨mem,gone,Or.inl isToken⟩
    · intro isLine
      simpa [vault,distinct_tags x isLine] using h x ⟨mem,gone,Or.inr isLine⟩
  · intro h x mem
    obtain ⟨m,d,t|l⟩ := mem
    · simpa [vault,t] using (h x m d).1 t
    · simpa [vault,distinct_tags x l] using (h x m d).2 l

theorem reference_iff :
    protectsReference r tx env (fold r rs) = true ↔ Reference r tx env rs := by
  cases b : legacy r with
  | false => simp [protectsReference,Reference,b]
  | true =>
    obtain ⟨mv,assign,_⟩ := flags r rs {}
    have notMoved : (fold r rs).moved = false ↔
        ∀ v ∈ rs, revised v = true → (old v).reference = (new v).reference := by
      rw [mv]; simp [b,changed]
    have notSet : (fold r rs).setOnCreate = false ↔
        ∀ v ∈ rs, mark openIssue v = true → (new v).reference = none := by
      rw [assign]; simp [b,assigned]
    simp only [protectsReference,b,if_true,Reference,forall_const,Bool.not_eq_true',
      Bool.or_eq_false_iff,notMoved,and_assoc]
    have set : ((fold r rs).setOnCreate && tx != 65) = false ↔
        (tx ≠ 65 → ∀ v ∈ rs, mark openIssue v = true → (new v).reference = none) := by
      rw [← notSet]; by_cases h : tx = 65 <;> simp [h]
    rw [set,← reserved b]
    by_cases h : tx = 67 <;> simp [h]

theorem erased (yes : modern r = true) :
    (fold r rs).removed.any funded = false ↔
    ∀ v ∈ rs, mark closeToken v = true → (post v).side.amount = 0 := by
  rw [removed]
  simp only [List.nil_append,List.any_eq_false,List.mem_filter]
  constructor
  · intro ok x mem gone
    have included : capture r x = true := by simp [capture,gone,yes]
    have tagged := (Bool.and_eq_true _ _).mp gone
    simpa [funded,tagged.1] using ok x ⟨mem,included⟩
  · intro ok x mem
    rcases mem with ⟨m,h⟩
    cases t : newToken x
    · simp [funded,t]
    · have gone : mark closeToken x = true := by
        simp [capture,mark,t,yes] at h
        simp only [mark,t,Bool.true_and]
        exact h.elim id (fun p => p.1.2)
      simp [funded,ok x m gone]

theorem balance_iff :
    protectsBalance r (fold r rs) = true ↔ Balance r rs := by
  cases yes : modern r with
  | false => simp [protectsBalance,Balance,yes]
  | true =>
    have mask : (fold r rs).mask = 0 ↔ ∀ v ∈ rs, Sticky v := by
      rw [no_drops]; simp
    rw [Balance,← mask,← erased yes]
    simp [protectsBalance,yes]

theorem issuer_iff : (fold r rs).issuerToken = false ↔ ExcludesIssuer rs := by
  rw [(flags r rs {}).2.2]
  simp [ExcludesIssuer,self]

end XRPL.MPTIssueScan
