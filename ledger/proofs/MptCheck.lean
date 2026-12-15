import FormatCheck
import MptTable

/-! Top-level MPT amount/issue eligibility, after decoding a field's variant.
    See ../MptCheck.md for the precise scope of the local helper. -/
namespace XRPL.MptCheck
open Template Registry MptTable

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

inductive Mode where
  | unrelated
  | supported
  | unsupported
  deriving DecidableEq

inductive Value where
  | amount (holdsMPT : Bool)
  | issue (holdsMPT : Bool)
  | other

def carries : Value → Bool
  | .amount b | .issue b => b
  | .other => false

def packed (c : Nat) : Bool := c / 65536 == 6 || c / 65536 == 24

def mode (k c : Nat) : Mode :=
  if typed.contains c then
    if supported.contains (k,c) then .supported else .unsupported
  else .unrelated

def bad (k c : Nat) (x : Option Value) : Bool :=
  match x with
  | none => false
  | some v => mode k c != .unrelated && carries v && mode k c != .supported

def invalid (kind : Option Nat) (atCode : Nat → Option Value) : Bool :=
  match kind.bind (FormatCheck.select true) with
  | none => false
  | some f => f.fields.any fun s => bad f.kind s.code (atCode s.code)

def occurrences (p : Nat → Bool) : List (Nat × Nat) :=
  transactions.flatMap fun f =>
    ((f.fields.map Spec.code).filter p).map fun c => (f.kind,c)

variable {k c : Nat} {f : Registry.Format} {x : Option Value} {xs ys : List Field}
  {out : List Slot} {atCode : Nat → Option Value}

theorem declared : typed = Catalog.codes.filter packed := by decide

theorem typed_iff : c ∈ typed ↔ c ∈ Catalog.codes ∧ (c / 65536 = 6 ∨ c / 65536 = 24) := by
  rw [declared,List.mem_filter]
  simp [packed]

theorem typed_kept (mem : c ∈ typed) : discardable c = false := by
  have good : typed.all (fun d => !discardable d) = true := by decide
  exact Bool.not_eq_true' _ ▸ List.all_eq_true.mp good _ mem

theorem registry_typed : occurrences typed.contains = relevant := by decide

theorem registry_packed : occurrences packed = relevant := by decide

theorem registry_occurrence (p : Nat → Bool) : (k,c) ∈ occurrences p ↔
    p c = true ∧ ∃ f ∈ FormatCheck.table true, f.kind = k ∧ c ∈ f.fields.map Spec.code := by
  simp only [occurrences,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨f,hf,d,⟨mem,ok⟩,eq,rfl⟩
    exact ⟨ok,f,hf,eq,mem⟩
  rintro ⟨ok,f,hf,eq,mem⟩
  exact ⟨f,hf,c,⟨mem,ok⟩,eq,rfl⟩

theorem relevant_iff : (k,c) ∈ relevant ↔
    c ∈ typed ∧ ∃ f, FormatCheck.select true k = some f ∧ c ∈ f.fields.map Spec.code := by
  rw [← registry_typed,registry_occurrence,List.contains_iff_mem]
  simp only [FormatCheck.select_iff,and_assoc]

theorem packed_iff (selected : FormatCheck.select true k = some f) (mem : c ∈ f.fields.map Spec.code) :
    c ∈ typed ↔ c / 65536 = 6 ∨ c / 65536 = 24 := by
  refine ⟨fun h => (typed_iff.mp h).2,?_⟩
  intro h
  have got : (k,c) ∈ relevant := by
    rw [← registry_packed,registry_occurrence]
    exact ⟨by simpa [packed] using h, f,(FormatCheck.select_iff.mp selected).1,
      (FormatCheck.select_iff.mp selected).2,mem⟩
  exact (relevant_iff.mp got).1


theorem explicit (mem : (k,c) ∈ supported) :
    c ∈ typed ∧ ∃ f, FormatCheck.select true k = some f ∧ c ∈ f.fields.map Spec.code :=
  relevant_iff.mp (MptTable.subset _ mem)

theorem mode_supported : mode k c = .supported ↔ (k,c) ∈ supported := by
  by_cases mem : (k,c) ∈ supported
  · simp [mode,mem,(explicit mem).1]
  by_cases t : c ∈ typed <;> simp [mode,mem,t]

theorem default_typed : mode k c = .unsupported ↔ c ∈ typed ∧ (k,c) ∉ supported := by
  by_cases type : c ∈ typed <;> by_cases mem : (k,c) ∈ supported <;> simp [mode,type,mem]

theorem default_untyped : mode k c = .unrelated ↔ c ∉ typed := by
  by_cases type : c ∈ typed <;> by_cases mem : (k,c) ∈ supported <;> simp [mode,type,mem]

theorem test (m : Mode) (v : Value) :
    (m != .unrelated && carries v && m != .supported) = true ↔
    m = .unsupported ∧ carries v = true := by
  cases m <;> simp

theorem bad_iff : bad k c x = true ↔ c ∈ typed ∧ (k,c) ∉ supported ∧
    ∃ v, x = some v ∧ carries v = true := by
  cases x with
  | none => simp [bad]
  | some v => rw [bad,test,default_typed]; simp [and_assoc]

theorem variant (v : Value) :
    carries v = true ↔ v = .amount true ∨ v = .issue true := by cases v <;> simp [carries]

theorem missing (atCode : Nat → Option Value) : invalid none atCode = false := rfl

theorem unknown (absent : k ∉ Catalog.transactions) (atCode : Nat → Option Value) :
    invalid (some k) atCode = false := by
  have unfound : FormatCheck.select true k = none := by
    cases sel : FormatCheck.select true k with
    | none => rfl
    | some f =>
      obtain ⟨hf,eq⟩ := FormatCheck.select_iff.mp sel
      exact (absent (indices.1 ▸ List.mem_map.mpr ⟨f,hf,eq⟩)).elim
  simp [invalid,unfound]

theorem invalid_iff : invalid (some k) atCode = true ↔
    ∃ c, (k,c) ∈ relevant ∧ (k,c) ∉ supported ∧
        ∃ v, atCode c = some v ∧ carries v = true := by
  simp only [invalid,Option.some_bind]
  cases sel : FormatCheck.select true k with
  | none => simp [relevant_iff,sel]
  | some f =>
    have eq := (FormatCheck.select_iff.mp sel).2
    simp only [List.any_eq_true,eq,bad_iff]
    constructor
    · rintro ⟨s,mem,ty,off,holds⟩
      exact ⟨s.code,relevant_iff.mpr ⟨ty,f,sel,List.mem_map_of_mem mem⟩,off,holds⟩
    rintro ⟨c,hit,off,holds⟩
    obtain ⟨ty,g,found,mem⟩ := relevant_iff.mp hit
    obtain rfl := Option.some.inj (sel.symm.trans found)
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,hs,ty,off,holds⟩

theorem clear_iff : invalid (some k) atCode = false ↔
    ∀ c, (k,c) ∈ relevant → ∀ v, atCode c = some v → carries v = true → (k,c) ∈ supported := by
  rw [Bool.eq_false_iff,Ne,invalid_iff]
  constructor
  · intro no c hit v hv holds
    exact Classical.byContradiction (fun off => no ⟨c,hit,off,v,hv,holds⟩)
  rintro yes ⟨c,hit,off,v,hv,holds⟩
  exact off (yes c hit v hv holds)

def decode (mpt : Field → Bool) (x : Field) : Value :=
  match x.code / 65536 with
  | 6 => .amount (mpt x)
  | 24 => .issue (mpt x)
  | _ => .other

def lookup (xs : List Field) (mpt : Field → Bool) (c : Nat) : Option Value :=
  (rows xs c).head?.map (decode mpt)

def fromFields (kind : Option Nat) (xs : List Field) (mpt : Field → Bool) : Bool :=
  invalid kind (lookup xs mpt)

/-- Convention for a decoded TransactionType field: its value is the numeric tag. -/
def typeIn (xs : List Field) := (rows xs 65538).head?.map Field.value

def invalidTx (xs : List Field) (mpt : Field → Bool) : Bool := fromFields (typeIn xs) xs mpt

variable {mpt : Field → Bool} {a : Field}

theorem decode_typed (mem : a.code ∈ typed) : carries (decode mpt a) = mpt a := by
  rcases (typed_iff.mp mem).2 with h|h <;> simp [decode,h,carries]

theorem head_mem (head : (rows xs c).head? = some a) : a ∈ xs ∧ a.code = c := by
  have r : a ∈ rows xs c := List.mem_of_mem_head? head
  simpa [rows] using r

theorem fields_iff : fromFields (some k) xs mpt = true ↔
    ∃ a, (k,a.code) ∈ relevant ∧ (k,a.code) ∉ supported ∧
      (rows xs a.code).head? = some a ∧ mpt a = true := by
  rw [fromFields,invalid_iff]
  constructor
  · rintro ⟨c,hit,off,v,reads,holds⟩
    obtain ⟨a,head,rfl⟩ := Option.map_eq_some.mp reads
    obtain rfl := (head_mem head).2
    rw [decode_typed (relevant_iff.mp hit).1] at holds
    exact ⟨a,hit,off,head,holds⟩
  rintro ⟨a,hit,off,head,yes⟩
  exact ⟨a.code,hit,off,decode mpt a,by simp [lookup,head],
    (decode_typed (relevant_iff.mp hit).1).trans yes⟩

theorem field_once (ok : FormatCheck.check true k xs = some (.ok out))
    (mem : a ∈ xs) (ty : a.code ∈ typed) :
    (k,a.code) ∈ relevant ∧ rows xs a.code = [a] := by
  obtain ⟨f,hf,eq,acc,_⟩ := FormatCheck.accepts_iff.mp ok
  have kept := typed_kept ty
  have bound := acc.2 a.code kept
  have inside : a ∈ rows xs a.code := by simp [rows,mem]
  have hit : a.code ∈ f.fields.map Spec.code := by
    apply Classical.byContradiction
    intro miss
    rw [if_neg miss] at bound
    have zero := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    simp [zero] at inside
  refine ⟨relevant_iff.mpr ⟨ty,f,FormatCheck.select_iff.mpr ⟨hf,eq⟩,hit⟩,?_⟩
  rw [if_pos hit] at bound
  cases r : rows xs a.code with
  | nil => simp [r] at inside
  | cons x rest =>
    simp [r] at bound
    simp [r,bound] at inside
    simp [bound,inside]

theorem accepted_iff (ok : FormatCheck.check true k xs = some (.ok out)) :
    fromFields (some k) xs mpt = true ↔
      ∃ a ∈ xs, a.code ∈ typed ∧ mpt a = true ∧ (k,a.code) ∉ supported := by
  rw [fields_iff]
  constructor
  · rintro ⟨a,hit,off,head,yes⟩
    exact ⟨a,(head_mem head).1,(relevant_iff.mp hit).1,yes,off⟩
  rintro ⟨a,mem,ty,yes,off⟩
  obtain ⟨hit,one⟩ := field_once ok mem ty
  exact ⟨a,hit,off,by simp [one],yes⟩

theorem accepted_clear (ok : FormatCheck.check true k xs = some (.ok out)) :
    fromFields (some k) xs mpt = false ↔
      ∀ a ∈ xs, a.code ∈ typed → mpt a = true → (k,a.code) ∈ supported := by
  rw [Bool.eq_false_iff,Ne,accepted_iff ok]
  simp

theorem permute (ok : FormatCheck.check true k xs = some (.ok out)) (perm : xs.Perm ys) :
    fromFields (some k) xs mpt = fromFields (some k) ys mpt := by
  have ok' := FormatCheck.permute ok perm
  apply Bool.eq_iff_iff.mpr
  simp only [accepted_iff ok,accepted_iff ok',perm.mem_iff]

theorem tag_once (ok : FormatCheck.check true k xs = some (.ok out)) :
    ∃ t, rows xs 65538 = [t] ∧ typeIn xs = some t.value := by
  obtain ⟨f,hf,_,_,one,_⟩ := FormatCheck.required_once ok
  have all : transactions.all Registry.Format.tx = true := by decide
  have tx := List.all_eq_true.mp all f hf
  have tag : Registry.tag f = 65538 := by simp [Registry.tag,tx]
  rw [tag] at one
  obtain ⟨t,eq⟩ := List.length_eq_one_iff.mp one
  exact ⟨t,eq,by simp [typeIn,eq]⟩

theorem absent_tag (empty : rows xs 65538 = []) (mpt : Field → Bool) :
    invalidTx xs mpt = false := by
  rw [invalidTx,typeIn,empty]
  rfl

theorem unknown_tag (kind : typeIn xs = some k) (absent : k ∉ Catalog.transactions)
    (mpt : Field → Bool) : invalidTx xs mpt = false := by
  rw [invalidTx,kind,fromFields,unknown absent]

theorem tagged_rules (kind : typeIn xs = some k)
    (ok : FormatCheck.check true k xs = some (.ok out)) :
    invalidTx xs mpt = false ↔
      ∀ a ∈ xs, a.code ∈ typed → mpt a = true → (k,a.code) ∈ supported := by
  rw [invalidTx,kind,accepted_clear ok]

/-- The conjunction of the template check and this one local helper. -/
def eligible (xs : List Field) (mpt : Field → Bool) : Bool :=
  match typeIn xs with
  | none => false
  | some n =>
    match FormatCheck.check true n xs with
    | some (.ok _) => !fromFields (some n) xs mpt
    | _ => false

theorem eligible_iff : eligible xs mpt = true ↔
    ∃ k, typeIn xs = some k ∧ (∃ out, FormatCheck.check true k xs = some (.ok out)) ∧
      ∀ a ∈ xs, a.code ∈ typed → mpt a = true → (k,a.code) ∈ supported := by
  unfold eligible
  cases found : typeIn xs with
  | none => simp
  | some n =>
    simp only [Option.some.injEq,exists_eq_left']
    cases ok : FormatCheck.check true n xs with
    | none => simp
    | some res =>
      cases res with
      | error => simp
      | ok out => simp [accepted_clear ok]

theorem release_rules (hf : f ∈ FormatCheck.table true) (kind : typeIn xs = some f.kind) :
    eligible xs mpt = true ↔
      (∀ s ∈ f.fields, Shape s.style (rows xs s.code)) ∧
      (∀ a ∈ xs, discardable a.code = false → a.code ∈ f.fields.map Spec.code) ∧
      (∀ a ∈ xs, a.code ∈ typed → mpt a = true → (f.kind,a.code) ∈ supported) := by
  rw [eligible_iff,kind]
  simp [FormatCheck.exact_rules hf,and_assoc]

theorem eligibility_permutation (success : eligible xs mpt = true) (perm : xs.Perm ys) :
    eligible ys mpt = true := by
  obtain ⟨k,kind,⟨out,ok⟩,rule⟩ := eligible_iff.mp success
  obtain ⟨t,one,_⟩ := tag_once ok
  have same : rows ys 65538 = rows xs 65538 :=
    (perm_short (perm.filter _) (by change (rows xs 65538).length ≤ 1; simp [one])).symm
  refine eligible_iff.mpr ⟨k,by rwa [typeIn,same],⟨out,FormatCheck.permute ok perm⟩,?_⟩
  exact fun x hx => rule x (perm.mem_iff.mpr hx)

def denied : List (Nat × Nat) := relevant.filter fun slot => !supported.contains slot

theorem denied_iff : (k,c) ∈ denied ↔ (k,c) ∈ relevant ∧ (k,c) ∉ supported := by
  simp [denied]

theorem partition :
    (relevant.filter fun s => s.2 / 65536 == 6).length = 141 ∧
    (relevant.filter fun s => s.2 / 65536 == 24).length = 13 ∧
    (supported.filter fun s => s.2 / 65536 == 6).length = 24 ∧
    (supported.filter fun s => s.2 / 65536 == 24).length = 13 ∧
    (supported.map Prod.fst).eraseDups.length = 21 ∧
    denied.length = 117 ∧ (denied.filter fun s => s.2 != 393224).length = 31 := by decide

theorem denied_amount (hit : (k,c) ∈ denied) : c / 65536 = 6 := by
  have all : denied.all (fun s => s.2 / 65536 == 6) = true := by decide
  exact eq_of_beq (List.all_eq_true.mp all _ hit)

theorem issue_supported (hit : (k,c) ∈ relevant) (iss : c / 65536 = 24) :
    (k,c) ∈ supported := by
  apply Classical.byContradiction
  intro off
  have amt := denied_amount (denied_iff.mpr ⟨hit,off⟩)
  omega

theorem witness (flag : fromFields (some k) xs mpt = true) :
    ∃ a ∈ xs, a.code / 65536 = 6 ∧ mpt a = true ∧ (k,a.code) ∈ denied := by
  obtain ⟨a,hit,off,head,yes⟩ := fields_iff.mp flag
  have blocked := denied_iff.mpr ⟨hit,off⟩
  exact ⟨a,(head_mem head).1,denied_amount blocked,yes,blocked⟩

theorem fee_denied (known : k ∈ Catalog.transactions) : (k,393224) ∈ denied := by
  have fees : Catalog.transactions.all (fun n => denied.contains (n,393224)) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp fees _ known)

theorem fee_rejected (known : k ∈ Catalog.transactions) (fee : atCode 393224 = some (.amount true)) :
    invalid (some k) atCode = true := by
  obtain ⟨hit,off⟩ := denied_iff.mp (fee_denied known)
  exact invalid_iff.mpr ⟨393224,hit,off,.amount true,fee,rfl⟩

theorem fee_non_mpt (good : eligible xs mpt = true) :
    ∃ fee, rows xs 393224 = [fee] ∧ mpt fee = false := by
  obtain ⟨k,_,⟨out,ok⟩,rule⟩ := eligible_iff.mp good
  obtain ⟨f,mem,eq,once,_⟩ := FormatCheck.required_once ok
  have common : transactions.all
      (fun x => x.fields.any fun s => decide (s.code = 393224 ∧ s.style = .required)) = true := by decide
  obtain ⟨s,hs,facts⟩ := List.any_eq_true.mp (List.all_eq_true.mp common _ mem)
  have both := of_decide_eq_true facts
  have one : (rows xs 393224).length = 1 := both.1 ▸ once s hs both.2
  obtain ⟨fee,rowsFee⟩ := List.length_eq_one_iff.mp one
  have got : fee ∈ rows xs 393224 := by simp [rowsFee]
  obtain ⟨hf,code⟩ := List.mem_filter.mp got
  have known : k ∈ Catalog.transactions := indices.1 ▸ List.mem_map.mpr ⟨f,mem,eq⟩
  have off := (denied_iff.mp (fee_denied known)).2
  refine ⟨fee,rowsFee,Bool.eq_false_iff.mpr fun yes => off ?_⟩
  have declaredFee : fee.code ∈ typed := by rw [eq_of_beq code]; decide
  simpa [eq_of_beq code] using rule fee hf declaredFee yes

theorem payment_only_fee : (0,c) ∈ denied ↔ c = 393224 := by
  have list : denied.filter (fun z => z.1 == 0) = [(0,393224)] := by decide
  have same : (0,c) ∈ denied ↔ (0,c) ∈ denied.filter (fun z => z.1 == 0) := by simp
  rw [same,list]
  simp

theorem payment_iff :
    fromFields (some 0) xs mpt = true ↔
      ∃ fee, (rows xs 393224).head? = some fee ∧ mpt fee = true := by
  rw [fields_iff]
  constructor
  · rintro ⟨a,hit,off,head,yes⟩
    have eq := payment_only_fee.mp (denied_iff.mpr ⟨hit,off⟩)
    exact ⟨a,eq ▸ head,yes⟩
  rintro ⟨fee,head,yes⟩
  have eq := (head_mem head).2
  obtain ⟨hit,off⟩ := denied_iff.mp (payment_only_fee.mpr eq)
  exact ⟨fee,hit,off,by rwa [eq],yes⟩

/-- Opaque values for the field-shape check. The classifier below interprets
    value 1 as an MPT variant only for amount/issue fields. -/
def exampleFields (kind : Nat) (more : List Nat) : List Field :=
  [⟨65538,false,kind⟩,⟨524289,false,0⟩,⟨131076,false,0⟩,
    ⟨393224,false,0⟩,⟨458755,false,0⟩] ++ more.map (fun c => ⟨c,false,1⟩)

def exampleMPT (x : Field) := x.value == 1

theorem payment_example :
    eligible (exampleFields 0 [524291,393217,393225,393226]) exampleMPT = true ∧
    eligible (exampleFields 0 [524291,393217]) (fun _ => true) = false ∧
    eligible (⟨1179649,true,0⟩ :: exampleFields 0 [524291,393217]) exampleMPT = false := by decide

theorem channel_example :
    eligible (exampleFields 14 [327702,393217]) exampleMPT = false ∧
    eligible (exampleFields 14 [327702,393217]) (fun _ => false) = true := by decide

theorem amm_example :
    eligible (exampleFields 36 [1572867,1572868,393217,393227]) exampleMPT = true ∧
    eligible (exampleFields 36 [1572867,1572868,393241]) exampleMPT = false ∧
    eligible (exampleFields 36 [1572867,1572868,393243]) exampleMPT = false := by decide

theorem no_template_examples :
    invalidTx [] exampleMPT = false ∧ eligible [] exampleMPT = false ∧
    invalidTx (exampleFields 6 [393217]) exampleMPT = false ∧
    eligible (exampleFields 6 [393217]) exampleMPT = false := by decide

end XRPL.MptCheck

#print axioms XRPL.MptCheck.registry_typed
#print axioms XRPL.MptCheck.invalid_iff
#print axioms XRPL.MptCheck.release_rules
#print axioms XRPL.MptCheck.issue_supported
#print axioms XRPL.MptCheck.fee_non_mpt
#print axioms XRPL.MptCheck.payment_iff
