import FormatCheck

/-! STTx::isPathSetOkay uses *constructed* node types. Path values in the
    field interface are projected to lists of those types. -/
namespace XRPL.PathSet
open Template (Field Slot)

abbrev Paths := List (List Nat)

def code : Nat := 1179649

def isCanonical (ps : Paths) : Bool :=
  ps.all (fun p => p.all (fun t => t != 0))

def Canonical (ps : Paths) : Prop := ∀ p ∈ ps, ∀ t ∈ p, t ≠ 0

/-- Check every Paths occurrence. The release template permits at most one. -/
def check (xs : List Field) (paths : Field → Paths) : Bool :=
  xs.all (fun f => if f.code = code then isCanonical (paths f) else true)

/-- An alternative interface using the single field lookup in STTx. -/
def lookup (xs : List Field) (paths : Field → Paths) : Bool :=
  match (Template.rows xs code).head? with
  | none => true
  | some f => isCanonical (paths f)

variable {xs ys : List Field} {paths : Field → Paths} {ps : Paths} {kind : Nat}
  {out : List Slot} {f : Field}

theorem packed : code = (18 <<< 16 ||| 1) ∧ Template.discardable code = false := by decide

theorem canonical_iff : isCanonical ps = true ↔ Canonical ps := by
  simp [isCanonical,Canonical,List.all_eq_true]

theorem canonical_flat : isCanonical ps = true ↔ 0 ∉ ps.flatten := by
  rw [canonical_iff]
  constructor
  · intro h bad
    obtain ⟨p,hp,hz⟩ := List.mem_flatten.mp bad
    exact h p hp 0 hz rfl
  · rintro h p hp t ht rfl
    exact h (List.mem_flatten.mpr ⟨p,hp,ht⟩)

theorem rejected_iff : isCanonical ps = false ↔ ∃ p ∈ ps, 0 ∈ p := by
  rw [Bool.eq_false_iff,Ne,canonical_flat]
  simp [List.mem_flatten]

theorem check_iff : check xs paths = true ↔
    ∀ f ∈ xs, f.code = code → ∀ p ∈ paths f, ∀ t ∈ p, t ≠ 0 := by
  rw [check,List.all_eq_true]
  constructor
  · intro all x hx eq
    exact canonical_iff.mp (by simpa [eq] using all x hx)
  · intro all x hx
    by_cases h : x.code = code
    · simpa [h] using (canonical_iff.mpr (all x hx h))
    · simp [h]

theorem failure_iff : check xs paths = false ↔
    ∃ f ∈ xs, f.code = code ∧ ∃ p ∈ paths f, 0 ∈ p := by
  simp [check,List.all_eq_false,rejected_iff]

theorem permute (p : xs.Perm ys) : check xs paths = check ys paths := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,p.mem_iff]

theorem unique_lookup (bound : (Template.rows xs code).length ≤ 1) :
    check xs paths = lookup xs paths := by
  have via : check xs paths = true ↔
      ∀ x ∈ Template.rows xs code, isCanonical (paths x) = true := by
    simp only [check_iff,Template.rows,List.mem_filter,beq_iff_eq,canonical_iff,Canonical,
      and_imp]
  apply Bool.eq_iff_iff.mpr
  rw [via,lookup]
  cases h : Template.rows xs code with
  | nil => simp
  | cons a tail =>
    have empty : tail = [] := by simpa [h] using bound
    simp [empty]

theorem format_lookup (ok : FormatCheck.check true kind xs = some (.ok out)) :
    check xs paths = lookup xs paths := by
  obtain ⟨_,_,_,_,_,bound⟩ := FormatCheck.required_once ok
  exact unique_lookup (bound code packed.2)

theorem absent (none : ∀ f ∈ xs, f.code ≠ code) : check xs paths = true :=
  check_iff.mpr fun x hx eq => (none x hx eq).elim

theorem present (ok : FormatCheck.check true kind xs = some (.ok out))
    (mem : f ∈ xs) (eq : f.code = code) :
    Template.rows xs code = [f] ∧ check xs paths = isCanonical (paths f) := by
  obtain ⟨_,_,_,_,_,bound⟩ := FormatCheck.required_once ok
  have lim := bound code packed.2
  have hit : f ∈ Template.rows xs code := by simp [Template.rows,mem,eq]
  rw [format_lookup ok,lookup]
  cases h : Template.rows xs code with
  | nil => simp [h] at hit
  | cons x tail =>
    have empty : tail = [] := by simpa [h] using lim
    simp [h,empty] at hit
    simp [empty,hit]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem path_catalog :
    Registry.transactions.all (fun r => r.fields.all (fun s =>
      if s.code = code then decide (r.kind = 0 ∧ s.style = .defaulted) else true)) = true ∧
    ((Registry.transactions.filter (fun r => r.kind == 0)).flatMap (fun r =>
      r.fields.filter fun s => s.code == code)) = [⟨code,.defaulted⟩] := by
  decide

theorem only_payment (ok : FormatCheck.check true kind xs = some (.ok out))
    (mem : f ∈ xs) (eq : f.code = code) :
    kind = 0 ∧ f.isDefault = false := by
  obtain ⟨r,hr,rfl,acc,_⟩ := FormatCheck.accepts_iff.mp ok
  have hit : f.code ∈ r.fields.map Template.Spec.code :=
    ((FormatCheck.exact_rules hr).mp ⟨_,ok⟩).2 f mem (eq.symm ▸ packed.2)
  obtain ⟨s,hs,same⟩ := List.mem_map.mp hit
  have tag := same.trans eq
  have law := List.all_eq_true.mp (List.all_eq_true.mp path_catalog.1 r hr) s hs
  simp [tag] at law
  refine ⟨law.1,(acc.1 s hs).2 law.2 f ?_⟩
  rw [tag,(present (paths := fun _ => []) ok mem eq).1]
  rfl

theorem nonpayment (ok : FormatCheck.check true kind xs = some (.ok out))
    (other : kind ≠ 0) : check xs paths = true :=
  absent (fun _ hx eq => other (only_payment ok hx eq).1)

theorem payment_present (ok : FormatCheck.check true kind xs = some (.ok out))
    (mem : f ∈ xs) (eq : f.code = code)
    (defaulted : f.isDefault = true ↔ paths f = []) :
    kind = 0 ∧ paths f ≠ [] ∧ (check xs paths = true ↔ Canonical (paths f)) := by
  obtain ⟨kind_eq,nondefault⟩ := only_payment ok mem eq
  refine ⟨kind_eq,fun h => ?_,?_⟩
  · have bad := defaulted.mpr h
    simp [nondefault] at bad
  · rw [(present ok mem eq).2,canonical_iff]

theorem empty_helper : isCanonical [] = true ∧ isCanonical [[]] = true := by decide

/-- Projection of a type octet and any successfully read payloads. A number
    in an absent account/issuer position is ignored. Asset payloads have no
    influence on the normalized type because their presence forces the bit. -/
structure Raw where
  tag : Fin 256
  account : Nat
  issuer : Nat
  deriving DecidableEq, Repr

def flag (k mask : Nat) : Bool := (k &&& mask) != 0

def ordinary (tag : Fin 256) : Bool :=
  let k := tag.val
  k != 0 && k != 255 && !flag k 0x8e && !(flag k 0x10 && flag k 0x40)

def allowed : List Nat := [1,16,17,32,33,48,49,64,65,96,97]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem octets : ∀ t : Fin 256, ordinary t = allowed.contains t.val := by decide

theorem ordinary_iff (t : Fin 256) : ordinary t = true ↔ t.val ∈ allowed := by
  rw [octets,List.contains_iff_mem]

def combine (acct currency mpt issuer : Bool) : Nat :=
  (if acct then 1 else 0) ||| (if currency then 16 else 0) |||
    (if mpt then 64 else 0) ||| (if issuer then 32 else 0)

def nodeType (r : Raw) : Nat :=
  combine (flag r.tag.val 1 && r.account != 0)
    (flag r.tag.val 16) (flag r.tag.val 64) (flag r.tag.val 32 && r.issuer != 0)

def Active (r : Raw) : Prop :=
  (flag r.tag.val 1 = true ∧ r.account ≠ 0) ∨ flag r.tag.val 16 = true ∨
    flag r.tag.val 64 = true ∨ (flag r.tag.val 32 = true ∧ r.issuer ≠ 0)

theorem combine_iff (a c m i : Bool) :
    combine a c m i ≠ 0 ↔ a = true ∨ c = true ∨ m = true ∨ i = true := by
  cases a <;> cases c <;> cases m <;> cases i <;> decide

theorem node_iff (r : Raw) : nodeType r ≠ 0 ↔ Active r := by
  simp [nodeType,combine_iff,Active]

theorem combine_range (a c m i : Bool) (exclusive : ¬(c = true ∧ m = true)) :
    combine a c m i ∈ allowed ∨ combine a c m i = 0 := by
  cases a <;> cases c <;> cases m <;> cases i <;> first | contradiction | decide

theorem normalized_iff (r : Raw) (good : ordinary r.tag = true) :
    nodeType r ∈ allowed ↔ Active r := by
  have excl : ¬(flag r.tag.val 16 = true ∧ flag r.tag.val 64 = true) := by
    simp only [ordinary,Bool.and_eq_true,Bool.not_eq_true'] at good
    intro bad
    simp [bad.1,bad.2] at good
  rw [← node_iff]
  constructor
  · exact fun mem h => (show 0 ∉ allowed by decide) (h ▸ mem)
  · intro nz
    exact (combine_range _ _ _ _ excl).resolve_right nz

def project (raw : List (List Raw)) : Paths := raw.map (List.map nodeType)

theorem project_iff (raw : List (List Raw)) :
    isCanonical (project raw) = true ↔ ∀ p ∈ raw, ∀ r ∈ p, Active r := by
  simp [project,canonical_iff,Canonical,node_iff]

/-- Read nonempty paths separated by 255 and terminated by 0. `acc` stores
    the current path in reverse. All markers stand for type octets only. -/
def read (acc : List Raw) : List Raw → Option (List (List Raw) × List Raw)
  | [] => none
  | r::rs =>
    if r.tag.val = 0 then
      if acc = [] then none else some ([acc.reverse],rs)
    else if r.tag.val = 255 then
      if acc = [] then none else
        (read [] rs).map (fun p => (acc.reverse::p.1,p.2))
    else if ordinary r.tag then read (r::acc) rs
    else none

/-- Declarative grammar, with no assumption about the suffix. -/
inductive Framed : List Raw → List (List Raw) → List Raw → Prop where
  | last {path : List Raw} {z : Raw} {rest : List Raw}
      (nonempty : path ≠ []) (valid : ∀ r ∈ path, ordinary r.tag = true)
      (stop : z.tag.val = 0) :
      Framed (path ++ z::rest) [path] rest
  | next {path : List Raw} {b : Raw} {more : List Raw} {paths : List (List Raw)}
      {rest : List Raw} (nonempty : path ≠ []) (valid : ∀ r ∈ path, ordinary r.tag = true)
      (sep : b.tag.val = 255) (tail : Framed more paths rest) :
      Framed (path ++ b::more) (path::paths) rest

variable {src rest acc path : List Raw} {raw : List (List Raw)}

theorem read_prefix (ok : ∀ r ∈ path, ordinary r.tag = true) (rest acc : List Raw) :
    read acc (path ++ rest) = read (path.reverse ++ acc) rest := by
  induction path generalizing acc with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have h := head
    simp only [ordinary,Bool.and_eq_true,bne_iff_ne] at h
    rw [List.cons_append,read,if_neg h.1.1.1,if_neg h.1.1.2,if_pos head,ih tail]
    simp

theorem read_complete (frame : Framed src raw rest) : read [] src = some (raw,rest) := by
  induction frame with
  | last ne valid stop =>
    rw [read_prefix valid]
    simp [read,ne,stop]
  | next ne valid sep tail ih =>
    rw [read_prefix valid]
    simp [read,ne,sep,ih]

theorem read_sound (valid : ∀ r ∈ acc, ordinary r.tag = true)
    (ok : read acc src = some (raw,rest)) :
    Framed (acc.reverse ++ src) raw rest := by
  induction src generalizing acc raw with
  | nil => contradiction
  | cons r rs ih =>
    have rev : ∀ x ∈ acc.reverse, ordinary x.tag = true := by simpa using valid
    rw [read] at ok
    split at ok
    next stop =>
      split at ok
      next => contradiction
      next ne =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        exact .last (by simpa using ne) rev stop
    next =>
      split at ok
      next sep =>
        split at ok
        next => contradiction
        next ne =>
          obtain ⟨⟨paths,more⟩,result,eq⟩ := Option.map_eq_some.mp ok
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .next (by simpa using ne) rev sep (ih (by simp) result)
      next =>
        split at ok
        next ordinary' =>
          have step := ih (List.forall_mem_cons.mpr ⟨ordinary',valid⟩) ok
          simpa using step
        next => contradiction

theorem read_iff : read [] src = some (raw,rest) ↔ Framed src raw rest :=
  ⟨fun h => read_sound (by simp) h,read_complete⟩

theorem framed_paths (frame : Framed src raw rest) :
    raw ≠ [] ∧ ∀ p ∈ raw, p ≠ [] ∧ ∀ r ∈ p, ordinary r.tag = true := by
  induction frame with
  | last ne valid _ =>
    exact ⟨by simp,List.forall_mem_cons.mpr ⟨⟨ne,valid⟩,by simp⟩⟩
  | next ne valid _ _ ih =>
    exact ⟨by simp,List.forall_mem_cons.mpr ⟨⟨ne,valid⟩,ih.2⟩⟩

theorem decoded_paths (ok : read [] src = some (raw,rest)) :
    project raw ≠ [] ∧ (∀ p ∈ project raw, p ≠ []) ∧
      (isCanonical (project raw) = true ↔ ∀ p ∈ project raw, ∀ t ∈ p, t ∈ allowed) := by
  obtain ⟨nonempty,each⟩ := framed_paths (read_iff.mp ok)
  refine ⟨by simp [project,nonempty],?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa using (each q hq).1
  · rw [project_iff]
    simp only [project,List.forall_mem_map]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    exact (normalized_iff r ((each p hp).2 r hr)).symm

theorem read_checked (ok : FormatCheck.check true kind xs = some (.ok out))
    (mem : f ∈ xs) (eq : f.code = code)
    (input : read [] src = some (raw,rest)) (value : paths f = project raw) :
    kind = 0 ∧ f.isDefault = false ∧ paths f ≠ [] ∧ (∀ p ∈ paths f, p ≠ []) ∧
      (check xs paths = true ↔ ∀ p ∈ raw, ∀ r ∈ p, Active r) ∧
      (check xs paths = true ↔ ∀ p ∈ paths f, ∀ t ∈ p, t ∈ allowed) := by
  obtain ⟨payment,nd⟩ := only_payment ok mem eq
  obtain ⟨nonempty,all,rule⟩ := decoded_paths input
  rw [(present ok mem eq).2,value]
  exact ⟨payment,nd,nonempty,all,project_iff _,rule⟩

theorem append_suffix (ok : read [] src = some (raw,rest)) (tail : List Raw) :
    read [] (src ++ tail) = some (raw,rest ++ tail) := by
  have frame := read_iff.mp ok
  clear ok
  apply read_complete
  induction frame with
  | last ne valid stop =>
    rw [List.append_assoc,List.cons_append]
    exact .last ne valid stop
  | next ne valid sep _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .next ne valid sep ih

/-- Closed checks on schematic records with already-read payloads. -/
theorem examples :
    let a : Raw := ⟨1,7,0⟩
    let c : Raw := ⟨16,0,0⟩
    let i : Raw := ⟨32,0,8⟩
    let m : Raw := ⟨64,0,0⟩
    let b : Raw := ⟨255,0,0⟩
    let z : Raw := ⟨0,0,0⟩
    read [] [] = none ∧ read [] [z] = none ∧
    read [] [a,b,z] = none ∧ read [] [a,b,b,c,z] = none ∧ read [] [a,c,i] = none ∧
    read [] [a,c,b,i,m,z,a] = some ([[a,c],[i,m]],[a]) ∧
    project [[a,c],[i,m]] = [[1,16],[32,64]] ∧
    isCanonical (project [[a,c],[i,m]]) = true ∧
    check [] (fun _ => [[0]]) = true ∧
    check [⟨code,false,0⟩] (fun _ => [[1],[16,32]]) = true ∧
    check [⟨code,false,0⟩] (fun _ => [[1],[16,0,32]]) = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms examples
#print axioms check_iff
#print axioms failure_iff
#print axioms format_lookup
#print axioms payment_present
#print axioms nonpayment
#print axioms octets
#print axioms normalized_iff
#print axioms read_iff
#print axioms decoded_paths
#print axioms read_checked
#print axioms append_suffix

end XRPL.PathSet
