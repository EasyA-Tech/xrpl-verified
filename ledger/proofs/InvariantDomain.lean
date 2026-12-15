import DomainCredentials
import InvariantView

/-! Keyed field projections shared by the three domain and book invariants.
    A terminal payload is supplied even on deletion. -/
namespace XRPL.InvariantDomain
open SHAMap (Key zeroDigest Blob Hash)
open InvariantCleanup (Event source target)
open Activation (Rules enabled)
open DomainCredentials (Status Good pass inspect)

structure Fields where
  credentials : DomainCredentials.Rules := []
  domain : Option Key := none
  flags : BitVec 32 := 0
  additionalBooks : Option Nat := none
  oldRoot : Key := zeroDigest
  root : Key := zeroDigest
  rate : Option (BitVec 64) := none
  paysCurrency : Bool := false
  paysIssuer : Bool := false
  paysMPT : Bool := false
  getsCurrency : Bool := false
  getsIssuer : Bool := false
  getsMPT : Bool := false

abbrev Row := Key × Event × Fields

structure Env where
  txDomain : Option Key := none
  existsAt : Nat → Key → Bool := fun _ _ => false
  read : Nat → Key → Bool := fun _ _ => false

def attach (x : InvariantView.Context) (t : InvariantView.Attempt) (fields : Key → Fields) :
    List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,fields kc.1)

theorem aligned (x : InvariantView.Context) (t : InvariantView.Attempt) (fields : Key → Fields) :
    (attach x t fields).map (fun e => e.2.1) = InvariantView.records x t := by
  rw [attach,List.map_map]
  rfl

def domainType : Nat := 130
def setType : Nat := 62
def deleteType : Nat := 63

def fixed (r : Rules) := enabled r AmendmentTable.fixCleanup3_1_3.id

def track (e : Row) :=
  (source e.2.1).all (· == domainType) && target e.2.1 == domainType

def affected (es : List Row) := es.filter track

def status (e : Row) := inspect e.2.2.credentials e.2.1.edit.deleted

def visit (acc : List Status) (e : Row) :=
  if track e then acc ++ [status e] else acc

def finalize (fix : Bool) (tx : Nat) (rc : Int) (ss : List Status) : Bool :=
  if fix then
    if rc ≠ 0 then ss.isEmpty
    else if ss.length > 1 then false
    else if tx = setType then ss.head?.any (fun s => !s.deleted && pass s)
    else if tx = deleteType then ss.head?.any Status.deleted
    else ss.isEmpty
  else if tx ≠ setType ∨ rc ≠ 0 ∨ ss.isEmpty then true
  else ss.head?.any pass

def check (r : Rules) (tx : Nat) (rc : Int) (es : List Row) : Bool :=
  finalize (fixed r) tx rc (es.foldl visit [])

def SetOK (e : Row) := e.2.1.edit.deleted = false ∧ Good e.2.2.credentials

def Current (tx : Nat) (rc : Int) (xs : List Row) : Prop :=
  if rc ≠ 0 then xs = []
  else if tx = setType then ∃ e, xs = [e] ∧ SetOK e
  else if tx = deleteType then ∃ e, xs = [e] ∧ e.2.1.edit.deleted = true
  else xs = []

def Legacy (tx : Nat) (rc : Int) (xs : List Row) : Prop :=
  tx = setType → rc = 0 → ∀ e rest, xs = e :: rest → Good e.2.2.credentials

variable {r : Rules} {tx : Nat} {rc : Int} {es xs : List Row} {e : Row}

theorem track_iff : track e = true ↔
    (∀ tag ∈ source e.2.1, tag = domainType) ∧ target e.2.1 = domainType := by
  cases h : source e.2.1 <;> simp [track,h]

theorem tracked_type (known : InvariantCleanup.typeOK e.2.1 = true) :
    track e = true ↔ target e.2.1 = domainType := by
  rw [track_iff]
  exact ⟨And.right,fun h => ⟨fun tag mem =>
    ((InvariantCleanup.type_iff _).mp known).1 tag mem |>.trans h,h⟩⟩

theorem visit_eq (es : List Row) (acc : List Status) :
    es.foldl visit acc = acc ++ (affected es).map status := by
  induction es generalizing acc with
  | nil => simp [affected]
  | cons e es ih =>
    unfold affected at *
    cases h : track e <;> simp [visit,h,ih,List.append_assoc]

theorem deletion_bit (xs : DomainCredentials.Rules) (d : Bool) :
    (inspect xs d).deleted = d := rfl

theorem fixed_iff :
    finalize true tx rc (xs.map status) = true ↔ Current tx rc xs := by
  by_cases bad : rc ≠ 0
  · simp [finalize,Current,bad]
  by_cases set : tx = setType
  · cases xs with
    | nil => simp [finalize,Current,bad,set]
    | cons a tail => cases tail <;>
        simp [finalize,Current,bad,set,SetOK,status,deletion_bit,DomainCredentials.pass_iff]
  by_cases del : tx = deleteType
  · cases xs with
    | nil => simp [finalize,Current,bad,set,del,setType,deleteType]
    | cons a tail => cases tail <;>
        simp [finalize,Current,bad,set,del,setType,deleteType,status,inspect]
  cases xs with
  | nil => simp [finalize,Current,bad,set,del]
  | cons a tail => cases tail <;> simp [finalize,Current,bad,set,del]

theorem legacy_iff :
    finalize false tx rc (xs.map status) = true ↔ Legacy tx rc xs := by
  by_cases set : tx = setType <;> by_cases ok : rc = 0 <;> cases xs <;>
    simp [finalize,Legacy,set,ok,status,DomainCredentials.pass_iff]

theorem check_iff : check r tx rc es = true ↔
    if fixed r then Current tx rc (affected es) else Legacy tx rc (affected es) := by
  cases h : fixed r <;> simp [check,visit_eq,h,fixed_iff,legacy_iff]

theorem current_legacy (yes : Current tx rc xs) : Legacy tx rc xs := by
  intro set ok e rest eq
  subst tx rc xs
  rw [Current,if_neg (by simp),if_pos rfl] at yes
  obtain ⟨a,eq,_,valid⟩ := yes
  have h := (List.cons.inj eq).1
  exact h.symm ▸ valid

theorem stronger {s : Rules} (onMode : fixed r = true) (offMode : fixed s = false)
    (yes : check r tx rc es = true) : check s tx rc es = true := by
  rw [check_iff,if_pos onMode] at yes
  rw [check_iff,if_neg (by simp [offMode])]
  exact current_legacy yes

theorem set_iff (enabled : fixed r = true) :
    check r setType 0 es = true ↔ ∃ e, affected es = [e] ∧ SetOK e := by
  simp [check_iff,enabled,Current]

theorem delete_iff (enabled : fixed r = true) :
    check r deleteType 0 es = true ↔ ∃ e, affected es = [e] ∧ e.2.1.edit.deleted = true := by
  simp [check_iff,enabled,Current,setType,deleteType]

theorem nonzero_iff (enabled : fixed r = true) (failed : rc ≠ 0) :
    check r tx rc es = true ↔ affected es = [] := by
  simp [check_iff,enabled,Current,failed]

theorem other_iff (enabled : fixed r = true) (s : tx ≠ setType) (d : tx ≠ deleteType) :
    check r tx rc es = true ↔ affected es = [] := by
  simp [check_iff,enabled,Current,s,d]

theorem bound (enabled : fixed r = true) (ok : check r tx rc es = true) :
    (affected es).length ≤ 1 := by
  rw [check_iff,if_pos enabled,Current] at ok
  split at ok
  · simp [ok]
  split at ok
  · obtain ⟨a,h,_⟩ := ok; simp [h]
  split at ok
  · obtain ⟨a,h,_⟩ := ok; simp [h]
  simp [ok]

theorem authority (enabled : fixed r = true) (ok : check r tx rc es = true)
    (mem : e ∈ es) (hit : track e = true) :
    rc = 0 ∧ affected es = [e] ∧
      ((tx = setType ∧ SetOK e) ∨ (tx = deleteType ∧ e.2.1.edit.deleted = true)) := by
  have inside : e ∈ affected es := List.mem_filter.mpr ⟨mem,hit⟩
  have success : rc = 0 := by
    by_cases yes : rc = 0
    · exact yes
    simp [(nonzero_iff enabled yes).mp ok] at inside
  subst rc
  by_cases set : tx = setType
  · subst tx
    obtain ⟨a,h,good⟩ := (set_iff enabled).mp ok
    simp [h] at inside
    subst a
    exact ⟨rfl,h,.inl ⟨rfl,good⟩⟩
  by_cases del : tx = deleteType
  · subst tx
    obtain ⟨a,h,deleted⟩ := (delete_iff enabled).mp ok
    simp [h] at inside
    subst a
    exact ⟨rfl,h,.inr ⟨rfl,deleted⟩⟩
  simp [(other_iff enabled set del).mp ok] at inside

theorem set_canonical (enabled : fixed r = true) (yes : check r setType 0 es = true) :
    ∃ a ∈ es, affected es = [a] ∧ a.2.1.edit.deleted = false ∧
      a.2.2.credentials ≠ [] ∧ a.2.2.credentials.length ≤ 10 ∧
      a.2.2.credentials.Nodup ∧ DomainCredentials.makeSorted a.2.2.credentials =
        a.2.2.credentials := by
  obtain ⟨a,sole,del,pos,small,sorted⟩ := (set_iff enabled).mp yes
  have inside : a ∈ affected es := by simp [sole]
  exact ⟨a,(List.mem_filter.mp inside).1,sole,del,pos,small,
    DomainCredentials.strict_nodup sorted,DomainCredentials.sorted_identity sorted⟩

theorem order_fixed {ys : List Row} (enabled : fixed r = true) (p : es.Perm ys) :
    check r tx rc es = check r tx rc ys := by
  have q : (affected es).Perm (affected ys) := p.filter track
  have nil : affected es = [] ↔ affected ys = [] :=
    ⟨fun h => (h ▸ q.symm).eq_nil,fun h => (h ▸ q).eq_nil⟩
  have single (a : Row) : affected es = [a] ↔ affected ys = [a] :=
    ⟨fun h => (h ▸ q.symm).eq_singleton,fun h => (h ▸ q).eq_singleton⟩
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,enabled,if_true,Current,nil,single]

theorem legacy_first (offMode : fixed r = false) (head : affected es = e :: xs) :
    check r setType 0 es = true ↔ Good e.2.2.credentials := by
  simp [check_iff,offMode,Legacy,head]

/-- The two-argument domain creation key hashes namespace, owner and
    sequence-proxy value. DomainID lookups use the resulting key directly. -/
def creationInput (owner : Fin 20 → Fin 256) (seq : BitVec 32) : Blob :=
  [0,109] ++ List.ofFn owner ++ (RootCodec.word 4 seq.toNat).toList

def key (h : Hash) (owner : Fin 20 → Fin 256) (seq : BitVec 32) : Key :=
  h (creationInput owner seq)

theorem input_length (owner : Fin 20 → Fin 256) (seq : BitVec 32) :
    (creationInput owner seq).length = 26 := by simp [creationInput]

theorem creation_injective {a b : Fin 20 → Fin 256} {x y : BitVec 32}
    (eq : creationInput a x = creationInput b y) : a = b ∧ x = y := by
  simp only [creationInput,List.append_assoc,List.cons_append,List.nil_append,
    List.cons.injEq,true_and] at eq
  obtain ⟨ab,xy⟩ := List.append_inj eq (by simp)
  have packed := congrArg (RootCodec.readWord 4) xy
  have word (z : BitVec 32) : RootCodec.readWord 4 (RootCodec.word 4 z.toNat).toList = z.toNat :=
    by simpa using RootCodec.read_word 4 z.toNat z.isLt []
  rw [word,word] at packed
  exact ⟨SHAMap.ofFn_unique ab,BitVec.eq_of_toNat_eq packed⟩

/-- Instantiate both observations where typed reads and existence are
    obtained from one projected post-state tag lookup. -/
def fromTags (d : Option Key) (lookup : Key → Option Nat) : Env :=
  ⟨d,fun tag k => lookup k == some tag,fun tag k => lookup k == some tag⟩

theorem typed {d : Option Key} {lookup : Key → Option Nat} {tag : Nat} {k : Key} :
    ((fromTags d lookup).existsAt tag k = true ↔ lookup k = some tag) ∧
    ((fromTags d lookup).read tag k = true ↔ lookup k = some tag) := by
  simp [fromTags]

/-- Resolve a concrete keylet type with the overlay, delegating empty
    slots to the corresponding observation on the base view. -/
def probe (base : Nat → Key → Bool) (t : InvariantView.Attempt) (ty : Nat) (k : Key) : Bool :=
  match t.table.item k with
  | .empty => base ty k
  | .erase _ => false
  | .cache a | .insert a | .modify a =>
      InvariantCleanup.tag (t.lookups k).newOther a.value == ty

def overlay (base : Env) (t : InvariantView.Attempt) : Env :=
  ⟨base.txDomain,probe base.existsAt t,probe base.read t⟩

def tags (x : InvariantView.Context) (t : InvariantView.Attempt) (k : Key) : Option Nat :=
  (StateTable.read x.base t.table k).map
    (InvariantCleanup.tag (if t.table.item k = .empty then (t.lookups k).oldOther
      else (t.lookups k).newOther))

variable {x : InvariantView.Context} {t : InvariantView.Attempt} {k : Key}
  {fields : Key → Fields} {ty : Nat}

theorem probe_iff {base : Nat → Key → Bool}
    (typedBase : t.table.item k = .empty →
      (base ty k = true ↔
        (x.base k).map (InvariantCleanup.tag (t.lookups k).oldOther) = some ty)) :
    probe base t ty k = true ↔ tags x t k = some ty := by
  cases state : t.table.item k <;> simp [probe,tags,StateTable.read,state,StateCell.visible]
  simpa using typedBase state

theorem ordered_keys (x : InvariantView.Context) (t : InvariantView.Attempt)
    (fields : Key → Fields) :
    ((attach x t fields).map Prod.fst).Pairwise (fun a b => StateTable.rank a < StateTable.rank b) ∧
      ((attach x t fields).map Prod.fst).Nodup := by
  rw [attach,List.map_map]
  exact ⟨StateTable.event_sorted ..,StateTable.event_unique ..⟩

theorem row_member {c : Accounting.Change}
    (ran : StateTable.run x.base t.ops = some t.table)
    (visitAt : StateCell.visit (x.base k) (t.table.item k) = some c) :
    (k,⟨c,t.lookups k⟩,fields k) ∈ attach x t fields := by
  have row := (StateTable.event_iff (StateTable.covers ran [])).mpr visitAt
  exact List.mem_map_of_mem (f := fun p : Key × Accounting.Change =>
    ((p.1,⟨p.2,t.lookups p.1⟩,fields p.1) : Row)) row

theorem domain_inactive
    (ran : StateTable.run x.base t.ops = some t.table)
    (types : (InvariantView.records x t).all InvariantCleanup.typeOK = true)
    (mode : fixed x.rules = true) (ok : check x.rules x.tx rc (attach x t fields) = true)
    (other : x.tx ≠ setType) (another : x.tx ≠ deleteType)
    (hit : tags x t k = some domainType) :
    StateCell.active (t.table.item k) = false := by
  have never := (other_iff mode other another).mp ok
  unfold affected at never
  have rule : ∀ c, StateCell.visit (x.base k) (t.table.item k) = some c →
      InvariantCleanup.tag (t.lookups k).newOther c.after ≠ domainType := by
    intro c eq targetEq
    have member := row_member (fields := fields) ran eq
    rw [← aligned x t fields] at types
    have yes := List.all_eq_true.mp types _ (List.mem_map_of_mem member)
    have contradiction := List.mem_filter.mpr
      ⟨member,(tracked_type (e := (k,⟨c,t.lookups k⟩,fields k)) yes).mpr targetEq⟩
    exact List.not_mem_nil (never ▸ contradiction)
  cases state : t.table.item k <;>
    simp [tags,StateTable.read,state,StateCell.visible,StateCell.visit,StateCell.active] at hit rule ⊢
  · exact rule hit
  · exact rule hit

theorem legacy_selective {f : Row} (offMode : fixed r = false)
    (a : track e = true) (b : track f = true) (good : Good e.2.2.credentials)
    (bad : ¬ Good f.2.2.credentials) :
    check r setType 0 [e,f] = true ∧ check r setType 0 [f,e] = false := by
  have first : affected [e,f] = e :: [f] := by simp [affected,a,b]
  have last : affected [f,e] = f :: [e] := by simp [affected,a,b]
  exact ⟨(legacy_first offMode first).mpr good,
    Bool.eq_false_iff.mpr (fun ok => bad ((legacy_first offMode last).mp ok))⟩

theorem sole_set {a : Row} (active : fixed r = true) (yes : track a = true) :
    check r setType 0 [a] = true ↔
    a.2.1.edit.deleted = false ∧ a.2.2.credentials ≠ [] ∧
      a.2.2.credentials.length ≤ 10 ∧ a.2.2.credentials.Pairwise DomainCredentials.Earlier := by
  simp [set_iff active,affected,yes,SetOK,Good,DomainCredentials.limit]

end XRPL.InvariantDomain
