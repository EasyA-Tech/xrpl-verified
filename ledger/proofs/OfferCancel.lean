import Std

/-! Cancellation and the ordered directory calls in offerDelete.
    A failed result exposes the attempted prefix, with no retained edit. -/
namespace XRPL.OfferCancel

abbrev Key := Nat × Nat

structure Packet where
  account : Nat
  offerSequence : Nat
  deriving DecidableEq, Repr

def key (x : Packet) : Key := (x.account,x.offerSequence)

structure Book where
  directory : Nat
  page : Nat
  deriving DecidableEq, Repr

structure Row where
  index : Nat
  account : Nat
  sequence : Nat
  ownerPage : Nat
  book : Book
  additional : Option (List Book) := none
  hybrid : Bool := false
  domain : Option Nat := none
  sponsor : Option Nat := none
  deriving DecidableEq, Repr

inductive Ref where
  | owner (account page : Nat)
  | book (directory page : Nat)
  deriving DecidableEq, Repr

def bookRef (b : Book) : Ref := .book b.directory b.page

def refs (r : Row) : List Ref :=
  .owner r.account r.ownerPage :: bookRef r.book :: (r.additional.getD []).map bookRef

def AtKey (k : Key) (old : Option Row) := ∀ r, old = some r → (r.account,r.sequence) = k

def Hybrid (r : Row) := r.additional.isSome = true → r.hybrid = true ∧ r.domain.isSome = true

structure Result where
  code : Int
  row : Option Row
  attempts : List Ref
  delta : Int
  deriving DecidableEq, Repr

def flight (x : Packet) : Int := if x.offerSequence = 0 then -283 else 0

def claim (x : Packet) (sequence : Option Nat) : Int :=
  match sequence with
  | none => -96
  | some n => if n ≤ x.offerSequence then -283 else 0

def walk : List Ref → List Bool → Bool × List Ref
  | [], _ => (true,[])
  | p::ps, true::tail =>
    let later := walk ps tail
    (later.1,p::later.2)
  | p::_, _ => (false,[p])

def fail (old : Option Row) (code : Int) : Result := ⟨code,old,[],0⟩

def offerDelete (old : Option Row) (success : List Bool) : Result :=
  match old with
  | none => ⟨0,none,[],0⟩
  | some r =>
    let calls := walk (refs r) success
    if calls.1 then ⟨0,none,calls.2,-1⟩ else ⟨-195,old,calls.2,0⟩

def apply (accountExists : Bool) (old : Option Row) (success : List Bool) : Result :=
  if accountExists then offerDelete old success else fail old (-192)

def execute (x : Packet) (sequence : Option Nat) (accountExists : Bool)
    (old : Option Row) (success : List Bool) : Result :=
  if flight x ≠ 0 then fail old (flight x)
  else if claim x sequence ≠ 0 then fail old (claim x sequence)
  else apply accountExists old success

def Ready (ps : List Ref) (bits : List Bool) :=
  ∃ tail, bits = List.replicate ps.length true ++ tail

def Removable (old : Option Row) (bits : List Bool) :=
  ∀ r, old = some r → Ready (refs r) bits

variable {ps : List Ref} {bits : List Bool} {x : Packet} {n : Nat}
  {old : Option Row} {r : Row} {sequence : Option Nat} {existsNow : Bool}

theorem refs_length (r : Row) :
    (refs r).length = (r.additional.getD []).length + 2 := by simp [refs]

theorem contains {p : Ref} : p ∈ refs r ↔
    p = .owner r.account r.ownerPage ∨ p = bookRef r.book ∨
    ∃ b ∈ r.additional.getD [], bookRef b = p := by simp [refs]

theorem owner_iff {a page : Nat} : Ref.owner a page ∈ refs r ↔ a = r.account ∧ page = r.ownerPage := by
  simp [refs,bookRef]

theorem book_iff {b : Book} : bookRef b ∈ refs r ↔ b = r.book ∨ b ∈ r.additional.getD [] := by
  have eq (a d : Book) : bookRef a = bookRef d ↔ a = d := by
    cases a; cases d; simp [bookRef]
  rw [contains]
  simp only [eq]
  simp [bookRef]

theorem walk_iff : (walk ps bits).1 = true ↔ Ready ps bits := by
  induction ps generalizing bits with
  | nil => simp [Ready,walk]
  | cons p ps ih =>
    cases bits with
    | nil => simp [Ready,walk,List.replicate_succ]
    | cons b bs =>
      cases b <;> simp [walk,Ready,List.replicate_succ,ih]

theorem walk_done (ok : Ready ps bits) : walk ps bits = (true,ps) := by
  obtain ⟨tail,rfl⟩ := ok
  induction ps <;> simp [walk,List.replicate_succ, *]

theorem failed_at {prior rest : List Ref} {p : Ref} {tail : List Bool}
    (stop : tail.head? ≠ some true) :
    walk (prior ++ p::rest) (List.replicate prior.length true ++ tail) =
      (false,prior ++ [p]) := by
  induction prior with
  | nil =>
    cases tail with
    | nil => rfl
    | cons b _ => cases b <;> simp_all [walk]
  | cons a as ih => simp [walk,List.replicate_succ,ih]

theorem first_failure (no : (walk ps bits).1 = false) :
    ∃ prior p rest tail, ps = prior ++ p::rest ∧
      bits = List.replicate prior.length true ++ tail ∧ tail.head? ≠ some true ∧
      (walk ps bits).2 = prior ++ [p] := by
  induction ps generalizing bits with
  | nil => contradiction
  | cons p ps ih =>
    cases bits with
    | nil => exact ⟨[],p,ps,[],rfl,rfl,by decide,rfl⟩
    | cons b bs =>
      cases b with
      | false => exact ⟨[],p,ps,false::bs,rfl,rfl,by simp,rfl⟩
      | true =>
        obtain ⟨prior,a,rest,tail,hps,hbs,stop,attempts⟩ := ih no
        exact ⟨p::prior,a,rest,tail,by simp [hps],by simp [List.replicate_succ,hbs],
          stop,by simp [walk,attempts]⟩

theorem flight_iff : flight x = 0 ↔ 0 < x.offerSequence := by
  unfold flight
  split <;> omega

theorem claim_iff : claim x sequence = 0 ↔ ∃ n, sequence = some n ∧ x.offerSequence < n := by
  cases sequence <;> simp [claim]

theorem delete_iff : (offerDelete old bits).code = 0 ↔ Removable old bits := by
  cases old <;> simp [offerDelete,Removable,walk_iff]
  split <;> simp_all [walk_iff]

theorem delete_some : (offerDelete (some r) bits).code = 0 ↔ Ready (refs r) bits := by
  simp [delete_iff,Removable]

theorem removed (ok : Ready (refs r) bits) :
    offerDelete (some r) bits = ⟨0,none,refs r,-1⟩ := by
  simp [offerDelete,walk_done ok]

theorem missing (bits : List Bool) : offerDelete none bits = ⟨0,none,[],0⟩ := rfl

theorem blocked (no : ¬Ready (refs r) bits) :
    offerDelete (some r) bits = ⟨-195,some r,(walk (refs r) bits).2,0⟩ := by
  simp [offerDelete,walk_iff,no]

theorem failed_delete (err : (offerDelete old bits).code ≠ 0) :
    ∃ row, old = some row ∧ (offerDelete old bits).code = -195 ∧
      (offerDelete old bits).row = old ∧ (offerDelete old bits).delta = 0 ∧
      ∃ prior p rest tail, refs row = prior ++ p::rest ∧
        bits = List.replicate prior.length true ++ tail ∧ tail.head? ≠ some true ∧
        (offerDelete old bits).attempts = prior ++ [p] := by
  cases old with
  | none => exact (err rfl).elim
  | some a =>
    have h : ¬Ready (refs a) bits := fun ready => err (delete_some.mpr ready)
    rw [blocked h]
    exact ⟨a,rfl,rfl,rfl,rfl,first_failure (Bool.eq_false_iff.mpr (mt walk_iff.mp h))⟩

theorem apply_iff : (apply existsNow old bits).code = 0 ↔
    existsNow = true ∧ Removable old bits := by
  cases existsNow <;> simp [apply,fail,delete_iff]

theorem execute_iff : (execute x sequence existsNow old bits).code = 0 ↔
    0 < x.offerSequence ∧ (∃ n, sequence = some n ∧ x.offerSequence < n) ∧
      existsNow = true ∧ Removable old bits := by
  rw [← flight_iff,← claim_iff,← apply_iff]
  by_cases a : flight x = 0 <;> by_cases b : claim x sequence = 0 <;>
    simp [execute,a,b,fail]

theorem applied (ok : (execute x sequence existsNow old bits).code = 0) :
    execute x sequence existsNow old bits = offerDelete old bits := by
  obtain ⟨f,c,existsNow,_⟩ := execute_iff.mp ok
  simp [execute,flight_iff.mpr f,claim_iff.mpr c,apply,existsNow]

theorem failed (err : (execute x sequence existsNow old bits).code ≠ 0) :
    (execute x sequence existsNow old bits).row = old ∧
    (execute x sequence existsNow old bits).delta = 0 := by
  by_cases f : flight x = 0
  · by_cases c : claim x sequence = 0
    · cases existsNow with
      | false => simp [execute,f,c,apply,fail]
      | true =>
        simp only [execute,f,c,ne_eq,not_true_eq_false,if_false,apply,if_true] at err ⊢
        obtain ⟨_,_,_,held,delta,_⟩ := failed_delete err
        exact ⟨held,delta⟩
    simp [execute,f,c,fail]
  simp [execute,f,fail]

def Effect (old : Option Row) (res : Result) :=
  (res.code ≠ 0 → res.row = old ∧ res.delta = 0) ∧
  (res.code = 0 → res.row = none ∧
    res.attempts = (old.map refs).getD [] ∧ res.delta = (if old.isSome then -1 else 0))

theorem delete_effect : Effect old (offerDelete old bits) := by
  constructor
  · intro err
    obtain ⟨_,_,_,hr,hd,_⟩ := failed_delete err
    exact ⟨hr,hd⟩
  intro pass
  cases old with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some a =>
    rw [removed (delete_some.mp pass)]
    exact ⟨rfl,rfl,rfl⟩

theorem effect : Effect old (execute x sequence existsNow old bits) := by
  refine ⟨failed,fun ok => ?_⟩
  rw [applied ok]
  exact delete_effect.2 (delete_iff.mpr (execute_iff.mp ok).2.2.2)

theorem row_eq {res : Result} (h : Effect old res) :
    res.row = if res.code = 0 then none else old := by
  split
  · next ok => exact (h.2 ok).1
  next bad => exact (h.1 bad).1

theorem delta_eq {res : Result} (h : Effect old res) :
    res.delta = if res.code = 0 ∧ old.isSome then -1 else 0 := by
  by_cases ok : res.code = 0
  · simp [ok,(h.2 ok).2.2]
  simp [ok,(h.1 ok).2]

theorem keyed {res : Result} {k : Key} (h : Effect old res) (valid : AtKey k old) :
    AtKey k res.row := by
  rw [row_eq h]
  split
  · simp [AtKey]
  exact valid

theorem repeat_empty (ok : (execute x sequence existsNow old bits).code = 0)
    (later : List Bool) :
    execute x sequence existsNow (execute x sequence existsNow old bits).row later =
    ⟨0,none,[],0⟩ := by
  obtain ⟨f,c,existsNow,_⟩ := execute_iff.mp ok
  rw [(effect.2 ok).1]
  simp [execute,flight_iff.mpr f,claim_iff.mpr c,apply,existsNow,missing]

theorem silent (early : flight x ≠ 0 ∨ claim x sequence ≠ 0 ∨ existsNow = false) :
    (execute x sequence existsNow old bits).attempts = [] := by
  by_cases f : flight x = 0 <;> by_cases c : claim x sequence = 0 <;>
    simp [execute,fail,apply,f,c] at early ⊢
  simp [early,fail]

theorem code : (execute x sequence existsNow old bits).code =
    if x.offerSequence = 0 then -283
    else match sequence with
      | none => -96
      | some n => if n ≤ x.offerSequence then -283
        else if !existsNow then -192 else (offerDelete old bits).code := by
  cases sequence <;> cases existsNow <;> simp [execute,flight,claim,apply,fail]
  all_goals repeat' first | rfl | split | contradiction | decide

end XRPL.OfferCancel
