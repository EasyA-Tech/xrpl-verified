import NativeWire
import InvariantCreation

/-! ValidPseudoAccounts and ObjectHasPseudoAccount. Additional read-only
    observations represent the post-transaction view. -/
namespace XRPL.InvariantPseudo
open Activation (Rules enabled)
open InvariantCreation (Row marked mask)
open InvariantCleanup (target source noSponsor)

inductive Asset where
  | xrp
  | issued (issuer currency : Nat)
  | mpt (id : Nat)

structure Root where
  account : Nat
  amm : Option Nat := none
  vault : Option Nat := none
  broker : Option Nat := none

def Root.pseudo (a : Root) := a.amm.isSome || a.vault.isSome || a.broker.isSome

structure Pool where
  first : Asset
  second : Asset
  lpCurrency : Nat

structure Vault where
  asset : Asset
  share : Nat

/-- Only the variants used in the ownership decision. -/
inductive Data where
  | amm (pool : Pool)
  | vault (vault : Vault)
  | broker (vaultID : Nat)
  | loan (brokerID : Nat)
  | line (low high : Nat)
  | issuance
  | token
  | other

structure Entry where
  key : Nat
  data : Data

structure View where
  account : Nat → Option Root := fun _ => none
  existsAccount : Nat → Bool := fun _ => false
  entry : Nat → Option Entry := fun _ => none
  trustLine : Nat → Nat → Nat → Nat := fun _ _ _ => 0
  token : Nat → Nat → Nat := fun _ _ => 0
  issuance : Nat → Nat := fun _ => 0

def typed (v : View) (k : Nat) : Option Data := do
  let e ← v.entry k
  if e.key = k then some e.data else none

def holding (v : View) (a : Nat) (e : Entry) : Asset → Bool
  | .xrp => false
  | .issued issuer currency =>
    match e.data with
    | .line .. => e.key == v.trustLine a issuer currency
    | _ => false
  | .mpt id =>
    match e.data with
    | .token => e.key == v.token id a
    | _ => false

def liquidity (v : View) (a : Nat) (e : Entry) (currency : Nat) : Bool :=
  match e.data with
  | .line lo hi => (lo == a || hi == a) && e.key == v.trustLine lo hi currency
  | _ => false

def poolLink (v : View) (a : Nat) (e : Entry) (k : Nat) :=
  match e.data with
  | .amm _ => e.key == k
  | _ =>
    match typed v k with
    | some (.amm p) =>
      holding v a e p.first || holding v a e p.second || liquidity v a e p.lpCurrency
    | _ => false

def share (v : View) (e : Entry) (id : Nat) :=
  match e.data with
  | .issuance => e.key == v.issuance id
  | _ => false

def vaultLink (v : View) (a : Nat) (e : Entry) (k : Nat) :=
  match e.data with
  | .broker id => id == k
  | _ =>
    match typed v k with
    | some (.vault t) => share v e t.share || holding v a e t.asset
    | _ => false

def brokerLink (v : View) (a : Nat) (e : Entry) (k : Nat) :=
  match e.data with
  | .loan id => id == k
  | _ =>
    match typed v k with
    | some (.broker id) =>
      match typed v id with
      | some (.vault t) => holding v a e t.asset
      | _ => false
    | _ => false

def owned (v : View) (a : Root) (e : Entry) :=
  match a.amm, a.vault, a.broker with
  | some k, _, _ => poolLink v a.account e k
  | none, some k, _ => vaultLink v a.account e k
  | none, none, some k => brokerLink v a.account e k
  | _, _, _ => false

def linked (v : View) (pair : Nat × Nat) :=
  match v.account pair.1 with
  | none => true
  | some a => !a.pseudo || (v.entry pair.2).any (owned v a)

def newIndexes (e : Row) :=
  if e.1.edit.before.isNone then e.2.indexes
  else e.2.indexes.filter fun k => !e.2.oldIndexes.contains k

def directory (e : Row) := !e.1.edit.deleted && target e.1 == 100

def additions (e : Row) : List (Nat × Nat) :=
  if directory e then
    match e.2.owner with
    | some owner => (newIndexes e).map fun k => (owner,k)
    | none => []
  else []

def links (es : List Row) := es.flatMap additions

def kinds (e : Row) := InvariantCleanup.pseudo.filter e.1.facts.present

def candidate (e : Row) :=
  !e.1.edit.deleted && target e.1 == 97 && (marked e || e.2.sequence == 0)

def valid (e : Row) :=
  (kinds e).length == 1 && (e.1.edit.before.isNone || e.2.oldSequence == e.2.sequence) &&
  (e.2.flags &&& mask) == mask && !e.2.regularKey && noSponsor e.1.facts

def enforce (r : Rules) := enabled r AmendmentTable.featureSingleAssetVault.id
def ownership (r : Rules) := enabled r AmendmentTable.fixCleanup3_5_0.id

def check (r : Rules) (v : View) (es : List Row) :=
  (!enforce r || (es.filter candidate).all valid) &&
  (!ownership r || (links es).all (linked v))

def killed (e : Row) :=
  e.1.edit.deleted && (source e.1).any fun k => [121,132,136].contains k

def removal (r : Rules) := enabled r AmendmentTable.fixCleanup3_3_0.id

def gone (v : View) (e : Row) :=
  e.2.formerAccount.any fun id => !v.existsAccount id

def deleted (r : Rules) (v : View) (es : List Row) :=
  !removal r || (es.filter killed).all (gone v)

variable {r : Rules} {v : View} {es : List Row} {e : Row}
variable {a : Root} {owner k : Nat}

theorem guarded_all {α : Type} (gate : Bool) (es : List α) (active good : α → Bool) :
    (!gate || (es.filter active).all good) = true ↔
      (gate = true → ∀ e ∈ es, active e = true → good e = true) := by
  rw [Bool.or_eq_true,List.all_eq_true]
  simp only [List.mem_filter,and_imp]
  cases gate <;> simp

theorem gone_iff : gone v e = true ↔
    ∃ id, e.2.formerAccount = some id ∧ v.existsAccount id = false := by
  cases h : e.2.formerAccount <;> simp [gone,h]

theorem deleted_iff : deleted r v es = true ↔
    (removal r = true → ∀ e ∈ es, killed e = true →
      ∃ id, e.2.formerAccount = some id ∧ v.existsAccount id = false) := by
  simp only [deleted,guarded_all,gone_iff]

theorem killed_iff : killed e = true ↔
    e.1.edit.deleted = true ∧
    (source e.1 = some 121 ∨ source e.1 = some 132 ∨ source e.1 = some 136) := by
  cases h : source e.1 <;> simp [killed,h]

theorem check_iff : check r v es = true ↔
    (enforce r = true → ∀ e ∈ es, candidate e = true → valid e = true) ∧
    (ownership r = true → ∀ p ∈ links es, linked v p = true) := by
  rw [check,Bool.and_eq_true,guarded_all]
  cases h : ownership r <;> simp [List.all_eq_true]

theorem valid_iff : valid e = true ↔
    (kinds e).length = 1 ∧
    (e.1.edit.before.isSome = true → e.2.sequence = e.2.oldSequence) ∧
    (e.2.flags &&& mask) = mask ∧ e.2.regularKey = false ∧
    e.1.facts.sponsoredOwnerCount = false ∧ e.1.facts.sponsoringOwnerCount = false ∧
    e.1.facts.sponsoringAccountCount = false ∧ e.1.facts.sponsor = false := by
  cases h : e.1.edit.before <;>
    simp [valid,h,noSponsor,and_assoc,eq_comm (a := e.2.oldSequence)]

theorem marked_iff : marked e = true ↔ ∃ k, k ∈ kinds e := by
  simp [marked,kinds]

theorem candidate_iff : candidate e = true ↔ e.1.edit.deleted = false ∧
    target e.1 = 97 ∧ (marked e = true ∨ e.2.sequence = 0) := by
  simp [candidate,and_assoc]

theorem nonempty (ok : valid e = true) : marked e = true := by
  have size := (valid_iff.mp ok).1
  apply marked_iff.mpr
  cases h : kinds e with
  | nil => simp [h] at size
  | cons x xs => exact ⟨x,List.mem_cons_self ..⟩

theorem positive (ok : check r v es = true) (active : enforce r = true)
    (mem : e ∈ es) (alive : e.1.edit.deleted = false)
    (root : target e.1 = 97) (unmarked : marked e = false) : 0 < e.2.sequence := by
  apply Nat.pos_of_ne_zero
  intro zero
  have candidateE := candidate_iff.mpr ⟨alive,root,.inr (by omega)⟩
  have yes := nonempty ((check_iff.mp ok).1 active e mem candidateE)
  simp [unmarked] at yes

theorem linked_iff {p : Nat × Nat} : linked v p = true ↔
    ∀ a, v.account p.1 = some a → a.pseudo = true →
      ∃ o, v.entry p.2 = some o ∧ owned v a o = true := by
  cases h : v.account p.1 with
  | none => simp [linked,h]
  | some a =>
    cases mark : a.pseudo <;> cases item : v.entry p.2 <;> simp [linked,h,mark,item]

theorem index_iff : k ∈ newIndexes e ↔ k ∈ e.2.indexes ∧
    (e.1.edit.before.isSome = true → k ∉ e.2.oldIndexes) := by
  cases h : e.1.edit.before <;> simp [newIndexes,h]

theorem added_iff : (owner,k) ∈ additions e ↔
    e.1.edit.deleted = false ∧ target e.1 = 100 ∧ e.2.owner = some owner ∧
    k ∈ e.2.indexes ∧ (e.1.edit.before.isSome = true → k ∉ e.2.oldIndexes) := by
  cases d : e.1.edit.deleted <;> by_cases t : target e.1 = 100 <;>
    cases h : e.2.owner <;> simp [additions,d,directory,t,h,index_iff,and_comm]
  constructor
  · rintro ⟨_,⟨eq,rfl⟩,rest⟩
    exact ⟨eq,rest⟩
  exact fun h => ⟨k,⟨h.1,rfl⟩,h.2⟩

theorem newly_owned (ok : check r v es = true) (onMode : ownership r = true)
    (mem : e ∈ es) (page : e.1.edit.deleted = false) (tag : target e.1 = 100)
    (byOwner : e.2.owner = some owner) (added : k ∈ e.2.indexes)
    (fresh : e.1.edit.before.isSome = true → k ∉ e.2.oldIndexes)
    (root : v.account owner = some a) (isPseudo : a.pseudo = true) :
    ∃ o, v.entry k = some o ∧ owned v a o = true := by
  have pairMem : (owner,k) ∈ links es :=
    List.mem_flatMap.mpr ⟨e,mem,added_iff.mpr ⟨page,tag,byOwner,added,fresh⟩⟩
  exact linked_iff.mp ((check_iff.mp ok).2 onMode _ pairMem) a root isPseudo

/-- Pointwise contents of the visitor's per-owner vectors, including
    duplicates and the order of appearances on distinct pages. -/
def addPage (table : Nat → List Nat) (e : Row) (id : Nat) :=
  if directory e && e.2.owner == some id then table id ++ newIndexes e else table id

def bucket (id : Nat) (ps : List (Nat × Nat)) :=
  ps.filterMap fun p => if p.1 == id then some p.2 else none

theorem one_page (table : Nat → List Nat) (e : Row) (id : Nat) :
    addPage table e id = table id ++ bucket id (additions e) := by
  cases d : directory e <;> cases own : e.2.owner <;> simp [addPage,d,own,bucket,additions]
  rename_i a
  by_cases eq : a = id <;> simp [List.filterMap_map,Function.comp_def,eq]

theorem grouped (es : List Row) (table : Nat → List Nat) (id : Nat) :
    es.foldl addPage table id = table id ++ bucket id (links es) := by
  induction es generalizing table with
  | nil => simp [links,bucket]
  | cons a as ih =>
    rw [List.foldl_cons,ih,one_page]
    simp [links,bucket,List.append_assoc]

theorem member_bucket : k ∈ bucket owner (links es) ↔ (owner,k) ∈ links es := by
  simp only [bucket,List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b⟩,mem,h⟩
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact mem
  intro mem
  exact ⟨(owner,k),mem,by simp⟩

theorem directory_iff :
    (links es).all (linked v) = true ↔
      ∀ id, ∀ index ∈ es.foldl addPage (fun _ => []) id, linked v (id,index) = true := by
  rw [List.all_eq_true]
  simp only [grouped,List.nil_append,member_bucket]
  constructor
  · exact fun h id index mem => h (id,index) mem
  rintro h ⟨id,index⟩ mem
  exact h id index mem

theorem holding_iff {o : Entry} {id : Nat} {t : Asset} :
    holding v id o t = true ↔
      (∃ issuer currency lo hi, t = .issued issuer currency ∧ o.data = .line lo hi ∧
        o.key = v.trustLine id issuer currency) ∨
      (∃ issuance, t = .mpt issuance ∧ o.data = .token ∧ o.key = v.token issuance id) := by
  cases t <;> cases d : o.data <;> simp [holding,d,and_assoc]

theorem pool_iff {o : Entry} {id : Nat} :
    poolLink v id o k = true ↔
      (∃ p, o.data = .amm p ∧ o.key = k) ∨
      (∃ p, typed v k = some (.amm p) ∧
        (holding v id o p.first = true ∨ holding v id o p.second = true ∨
          ∃ lo hi, o.data = .line lo hi ∧ (lo = id ∨ hi = id) ∧
            o.key = v.trustLine lo hi p.lpCurrency)) := by
  cases t : typed v k with
  | none => cases d : o.data <;> simp [poolLink,d,t]
  | some data =>
    cases data <;> cases d : o.data <;>
      simp [poolLink,d,t,holding_iff,liquidity,or_assoc,and_assoc]

theorem vault_iff {o : Entry} {id : Nat} :
    vaultLink v id o k = true ↔
      o.data = .broker k ∨
      (∃ t, typed v k = some (.vault t) ∧
        ((o.data = .issuance ∧ o.key = v.issuance t.share) ∨
          holding v id o t.asset = true)) := by
  cases t : typed v k with
  | none => cases d : o.data <;> simp [vaultLink,d,t]
  | some data =>
    cases data <;> cases d : o.data <;> simp [vaultLink,d,t,holding_iff,share]

theorem from_vault {o : Entry} {id : Nat} :
    (match typed v k with
    | some (.vault t) => holding v id o t.asset
    | _ => false) = true ↔
      ∃ t, typed v k = some (.vault t) ∧ holding v id o t.asset = true := by
  cases h : typed v k with
  | none => simp
  | some data => cases data <;> simp

theorem broker_iff {o : Entry} {id : Nat} :
    brokerLink v id o k = true ↔
      o.data = .loan k ∨
      (∃ vault t, typed v k = some (.broker vault) ∧ typed v vault = some (.vault t) ∧
          holding v id o t.asset = true) := by
  cases t : typed v k with
  | none => cases d : o.data <;> simp [brokerLink,d,t]
  | some data =>
    cases data <;> cases d : o.data <;> simp [brokerLink,d,t,from_vault,holding_iff]

theorem owned_iff {o : Entry} :
    owned v a o = true ↔
      (∃ id, a.amm = some id ∧ poolLink v a.account o id = true) ∨
      (a.amm = none ∧ ∃ id, a.vault = some id ∧ vaultLink v a.account o id = true) ∨
      (a.amm = none ∧ a.vault = none ∧
        ∃ id, a.broker = some id ∧ brokerLink v a.account o id = true) := by
  cases p : a.amm <;> cases b : a.vault <;> cases c : a.broker <;> simp [owned,p,b,c]

theorem unique_kind (ok : valid e = true) :
    ∃ m, e.1.facts.present m = true ∧ ∀ j, e.1.facts.present j = true → j = m := by
  have len := (valid_iff.mp ok).1
  obtain ⟨m,one⟩ := List.length_eq_one_iff.mp len
  have inside : m ∈ kinds e := by rw [one]; simp
  refine ⟨m,(List.mem_filter.mp inside).2,?_⟩
  intro j yes
  have avail : j ∈ InvariantCleanup.pseudo := by cases j <;> decide
  have mem : j ∈ kinds e := List.mem_filter.mpr ⟨avail,yes⟩
  simpa [one] using mem

theorem root_fields (ok : check r v es = true) (active : enforce r = true)
    (mem : e ∈ es) (alive : e.1.edit.deleted = false)
    (root : target e.1 = 97) (mark : marked e = true) :
    (kinds e).length = 1 ∧ (e.2.flags &&& mask) = mask ∧
      e.2.regularKey = false ∧ noSponsor e.1.facts = true := by
  have h := (check_iff.mp ok).1 active e mem (candidate_iff.mpr ⟨alive,root,.inl mark⟩)
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem new_zero_iff {tx height : Nat} {rc : Int}
    (size : es.length < 2^32) (creation : InvariantCreation.check r tx height rc es = true)
    (ok : check r v es = true) (active : enforce r = true)
    (mem : e ∈ es) (new : InvariantCreation.created e = true)
    (alive : e.1.edit.deleted = false) :
    e.2.sequence = 0 ↔ marked e = true := by
  have root := (beq_iff_eq ..).mp (Bool.and_eq_true .. |>.mp new).2
  constructor
  · intro z
    exact nonempty ((check_iff.mp ok).1 active e mem (candidate_iff.mpr ⟨alive,root,.inr z⟩))
  intro mark
  have enabled : InvariantCreation.mode r = true := Bool.or_eq_true_iff.mpr (.inl active)
  exact (InvariantCreation.special_required size creation mem new mark enabled).2.2.1

theorem combined {tx height : Nat} {rc : Int}
    (size : es.length < 2^32) (creation : InvariantCreation.check r tx height rc es = true)
    (ok : check r v es = true) (active : enforce r = true)
    (mem : e ∈ es) (new : InvariantCreation.created e = true)
    (alive : e.1.edit.deleted = false) (mark : marked e = true) :
    rc = 0 ∧ tx ∈ InvariantCreation.pseudo ∧ e.2.sequence = 0 ∧
    e.2.flags = mask ∧ (kinds e).length = 1 ∧ e.2.regularKey = false ∧
    noSponsor e.1.facts = true := by
  have root := (beq_iff_eq ..).mp (Bool.and_eq_true .. |>.mp new).2
  have enabled : InvariantCreation.mode r = true := Bool.or_eq_true_iff.mpr (.inl active)
  obtain ⟨a,b,c,d⟩ := InvariantCreation.special_required size creation mem new mark enabled
  obtain ⟨f,_,g,h⟩ := root_fields ok active mem alive root mark
  exact ⟨a,b,c,d,f,g,h⟩

/-- Two complementary post-state guarantees at the independent gates. -/
theorem deleted_both (forward : deleted r v es = true)
    (back : InvariantCleanup.cleanup r (es.map Prod.fst) = true)
    (active : removal r = true) (reverseActive : InvariantCleanup.enforce r = true) :
    (∀ e ∈ es, killed e = true →
      ∃ id, e.2.formerAccount = some id ∧ v.existsAccount id = false) ∧
    (∀ e ∈ es, InvariantCleanup.removed e.1 = true →
       ∀ k, e.1.facts.present k = true → e.1.facts.linked k = false) := by
  refine ⟨deleted_iff.mp forward active,?_⟩
  intro e mem del
  exact (InvariantCleanup.absent_objects reverseActive back (List.mem_map_of_mem mem)
    del).2.2.2.2.2

theorem local_only (offMode : ownership r = false) (active : enforce r = true) :
    check r v es = true ↔ ∀ e ∈ es, candidate e = true → valid e = true := by
  rw [check_iff]
  simp only [offMode,active,Bool.false_eq_true,false_implies,true_implies,and_true]

theorem directory_only (active : ownership r = true) (offMode : enforce r = false) :
    check r v es = true ↔
      ∀ id, ∀ k ∈ es.foldl addPage (fun _ => []) id,
        ∀ a, v.account id = some a → a.pseudo = true →
          ∃ o, v.entry k = some o ∧ owned v a o = true := by
  rw [check,Bool.and_eq_true]
  simp only [offMode,active,Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,
    true_and,directory_iff,linked_iff]

theorem all_reordered {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Bool) :
    xs.all f = ys.all f := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  exact ⟨fun h e m => h e (p.mem_iff.mpr m),fun h e m => h e (p.mem_iff.mp m)⟩

theorem order_independent {other : List Row} (p : es.Perm other) :
    check r v es = check r v other ∧ deleted r v es = deleted r v other := by
  unfold check deleted links
  rw [all_reordered (p.filter candidate),all_reordered (p.filter killed),
      all_reordered (p.flatMap_right additions)]
  exact ⟨rfl,rfl⟩

/-- Optional instantiation of the three key functions by an abstract
    SHA-512Half, returning the big-endian value of the 256-bit digest. -/
abbrev Hash := List Nat → Fin (256^32)

open NativeWire (putBE getBE getBE_roundtrip)

def lineInput (x y currency : Nat) :=
  [0,114] ++ putBE 20 (min x y) ++ putBE 20 (max x y) ++ putBE 20 currency

def issuanceInput (id : Nat) := [0,126] ++ putBE 24 id

def tokenInput (issuanceKey holder : Nat) :=
  [0,116] ++ putBE 32 issuanceKey ++ putBE 20 holder

def withKeys (v : View) (h : Hash) : View :=
  {v with
    trustLine := fun x y c => (h (lineInput x y c)).val
    issuance := fun id => (h (issuanceInput id)).val
    token := fun id a => (h (tokenInput (h (issuanceInput id)).val a)).val}

theorem key_lengths (x y c : Nat) :
    (lineInput x y c).length = 62 ∧ (issuanceInput x).length = 26 ∧
    (tokenInput x y).length = 54 := by
  simp [lineInput,issuanceInput,tokenInput]

theorem cut {n x y : Nat} {as bs : List Nat} (hx : x < 256^n) (hy : y < 256^n) :
    putBE n x ++ as = putBE n y ++ bs ↔ x = y ∧ as = bs := by
  constructor
  · intro h
    have same := congrArg (getBE n) h
    simpa [getBE_roundtrip n x hx,getBE_roundtrip n y hy] using same
  rintro ⟨rfl,rfl⟩
  rfl

theorem key_segment {n x y : Nat} (hx : x < 256^n) (hy : y < 256^n) :
    putBE n x = putBE n y ↔ x = y := by
  simpa using cut (as := []) (bs := []) hx hy

theorem line_exact {x y c u w d : Nat}
    (xw : x < 256^20) (yw : y < 256^20) (cw : c < 256^20)
    (uw : u < 256^20) (ww : w < 256^20) (dw : d < 256^20) :
    lineInput x y c = lineInput u w d ↔
      ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) ∧ c = d := by
  simp only [lineInput,List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,true_and]
  rw [cut (show min x y < 256^20 by omega) (show min u w < 256^20 by omega),
    cut (show max x y < 256^20 by omega) (show max u w < 256^20 by omega),
    key_segment cw dw]
  omega

theorem issuance_exact {x y : Nat} (hx : x < 256^24) (hy : y < 256^24) :
    issuanceInput x = issuanceInput y ↔ x = y := by
  simp [issuanceInput,key_segment hx hy]

theorem token_exact {x y u w : Nat}
    (xw : x < 256^32) (yw : y < 256^20) (uw : u < 256^32) (ww : w < 256^20) :
    tokenInput x y = tokenInput u w ↔ x = u ∧ y = w := by
  simp [tokenInput,List.append_assoc,cut xw uw,key_segment yw ww]

theorem line_symmetric (v : View) (h : Hash) (x y c : Nat) :
    (withKeys v h).trustLine x y c = (withKeys v h).trustLine y x c := by
  simp [withKeys,lineInput,Nat.min_comm x y,Nat.max_comm x y]

end XRPL.InvariantPseudo
