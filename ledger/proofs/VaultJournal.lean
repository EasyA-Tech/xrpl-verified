import VaultData

/-! Ordered vault and share snapshots, plus the key-indexed delta map.
    A positive sign means the outstanding liability decreases. -/
namespace XRPL.VaultJournal
open VaultMath VaultData
open SHAMap (Key)
open TreeUpdate (sameKey sameKey_iff)

structure Delta where
  value : Int := 0
  scale : Option Int := none
  deriving DecidableEq, Repr

structure Record where
  amount : Int
  exponent : Int
  liability : Bool
  trust : Bool
  deriving DecidableEq, Repr

def observe (m : Math) (kind : Option Nat) (v : TokenProjection.Image) (e : Accounting.Entry) :
    Option Record :=
  match kind with
  | some 126 => some ⟨v.side.outstanding.toInt,0,true,false⟩
  | some 127 => some ⟨v.side.amount.toInt,0,false,false⟩
  | some 97 => some ⟨Accounting.held e,0,false,false⟩
  | some 114 => some ⟨line m v.line,v.line.exponent,false,true⟩
  | _ => none

def before (m : Math) (x : Row) :=
  observe m (prior x) x.2.2.2.old (x.2.1.edit.before.getD .other)
def after (m : Math) (x : Row) := observe m (post x) x.2.2.2.new x.2.1.edit.after

def incoming (r : Option Record) := (r.map Record.amount).getD 0

def put (m : Math) (a b : Option Record) : Option Delta :=
  let init := incoming a
  match b with
  | some v =>
    let scale := if v.trust then max ((a.map Record.exponent).getD v.exponent) v.exponent else 0
    let diff := m.sub init v.amount
    some ⟨if v.liability then diff else -diff,some scale⟩
  | none => a.map fun u => ⟨if u.liability then init else -init,some u.exponent⟩

def effect (m : Math) (x : Row) := put m (before m x) (after m x)

theorem recorded (m : Math) (a b : Option Record) :
    (put m a b).isSome = true ↔ a.isSome = true ∨ b.isSome = true := by
  cases a <;> cases b <;> simp [put]

theorem initialized {m : Math} {a b : Option Record} {d : Delta} (hit : put m a b = some d) :
    d.scale.isSome = true := by
  cases a <;> cases b <;> simp [put] at hit <;> subst d <;> rfl

theorem exact (m : Math) (a b : Option Record) (d : Delta)
    (ok : put m a b = some d) (sub : ∀ u v, m.sub u v = u-v) :
    d.value = if ((b.or a).any Record.liability) then incoming a - incoming b
      else incoming b - incoming a := by
  cases a <;> cases b <;> simp [put] at ok <;> subst d <;>
    simp [incoming,sub,Option.or] <;> split <;> omega

theorem unchanged (m : Math) (s : Int) (v : Record) (zero : m.sub v.amount v.amount = 0)
    (size : s = (if v.trust then v.exponent else 0)) :
    put m (some v) (some v) = some ⟨0,some s⟩ := by
  simp [put,incoming,zero,size]

theorem trust {a b : Record} (h : b.trust = true) (m : Math) :
    ((put m a b).bind Delta.scale) = some (max a.exponent b.exponent) := by simp [put,h]

theorem erased {x : Row} (m : Math) (h : x.2.1.edit.deleted = true) :
    after m x = none := by simp [after,post,h,observe]

structure Scan where
  oldV : List Vault := []
  newV : List Vault := []
  oldS : List Shares := []
  newS : List Shares := []
  changes : Key → Option Delta := fun _ => none

def append {α} (xs : List α) (o : Option α) := xs ++ o.toList

def assign (m : Math) (k : Key) (x : Row) :=
  if sameKey x.1 k then effect m x else none

def visit (e : Env) (s : Scan) (x : Row) : Scan :=
  ⟨append s.oldV (oldVault e x),append s.newV (newVault e x),
   append s.oldS (oldShares x),append s.newS (newShares x),
   fun k => (assign e.math k x).or (s.changes k)⟩

def scan (e : Env) (rs : List Row) := rs.foldl (visit e) {}

theorem running (e : Env) (rs : List Row) (s : Scan) :
    let t := rs.foldl (visit e) s
    t.oldV = s.oldV ++ rs.filterMap (oldVault e) ∧
    t.newV = s.newV ++ rs.filterMap (newVault e) ∧
    t.oldS = s.oldS ++ rs.filterMap oldShares ∧
    t.newS = s.newS ++ rs.filterMap newShares ∧
    ∀ k, t.changes k = (rs.reverse.findSome? (assign e.math k)).or (s.changes k) := by
  induction rs generalizing s with
  | nil => simp [Option.or]
  | cons x rs ih =>
    have f {α : Type} (g : Row → Option α) :
        (x :: rs).filterMap g = (g x).toList ++ rs.filterMap g := by
      cases h : g x <;> simp [h]
    obtain ⟨a,b,c,d,q⟩ := ih (visit e s x)
    simp only [List.foldl_cons,a,b,c,d,f]
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try simp only [visit,append,List.append_assoc]
    intro k
    change (rs.foldl (visit e) (visit e s x)).changes k = _
    rw [q,List.reverse_cons,List.findSome?_append]
    cases r : rs.reverse.findSome? (assign e.math k) <;> cases hx : assign e.math k x <;>
      simp [visit,Option.or,List.findSome?,hx]

theorem scanned (e : Env) (rs : List Row) :
    let s := scan e rs
    s.oldV = rs.filterMap (oldVault e) ∧ s.newV = rs.filterMap (newVault e) ∧
    s.oldS = rs.filterMap oldShares ∧ s.newS = rs.filterMap newShares ∧
    ∀ k, s.changes k = rs.reverse.findSome? (assign e.math k) := by
  simpa [scan] using running e rs {}

theorem absent (e : Env) (rs : List Row) (k : Key) :
    (scan e rs).changes k = none ↔ ∀ x ∈ rs, x.1 = k → effect e.math x = none := by
  rw [(scanned e rs).2.2.2.2]
  simp [List.findSome?_eq_none_iff,assign,sameKey_iff]

theorem last (e : Env) (xs ys : List Row) (x : Row) (d : Delta)
    (hit : effect e.math x = some d) (later : ∀ z ∈ ys, z.1 ≠ x.1) :
    (scan e (xs ++ x::ys)).changes x.1 = some d := by
  have no := (absent e ys x.1).mpr fun z mem k => (later z mem k).elim
  rw [(scanned e ys).2.2.2.2] at no
  rw [(scanned e _).2.2.2.2,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.findSome?_append,no]
  simp [assign,sameKey_iff,hit]

end XRPL.VaultJournal
