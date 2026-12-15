import DelegateSet
import CommonStages

/-! Ordered return codes and exact creation, revision, removal criteria. -/
namespace XRPL.DelegateCases
open DelegateSet
open Activation (Rules)
open CommonStages (ite_eq_iff)

variable {r : Rules} {x : Packet} {old : Option Row} {a : Row} {f : Facts}

def scan (r : Rules) (seen : List Nat) : List Nat → Bool
  | [] => true
  | v :: vs =>
    if v ∈ seen then false else if !DelegateRegistry.delegable r v then false
    else scan r (v :: seen) vs

theorem scan_iff (seen rest : List Nat) : scan r seen rest = true ↔
    rest.Nodup ∧ ∀ v ∈ rest, v ∉ seen ∧ DelegateRegistry.delegable r v = true := by
  induction rest generalizing seen with
  | nil => simp [scan]
  | cons v vs ih =>
    simp only [scan,ite_eq_iff,ih,List.nodup_cons,List.mem_cons]
    constructor
    · simp only [Bool.false_eq_true,false_and,and_false,false_or,Bool.not_eq_true,
        Bool.not_eq_false, forall_eq_or_imp]
      rintro ⟨fresh,valid,unique,every⟩
      refine ⟨⟨fun h => (every v h).1 (.inl rfl),unique⟩,⟨fresh,by simpa using valid⟩,?_⟩
      exact fun w h => ⟨fun old => (every w h).1 (.inr old),(every w h).2⟩
    · rintro ⟨⟨fresh,unique⟩,all⟩
      have h := all v (.inl rfl)
      simp only [h,h.1,h.2,Bool.not_true,Bool.false_eq_true,false_and,false_or,
        not_false_eq_true,true_and,unique]
      intro w hw
      have hd := all w (.inr hw)
      exact ⟨fun q => q.elim (fun eq => fresh (eq ▸ hw)) hd.1,hd.2⟩

theorem flight_scan : flight r x =
    if x.permissions.length > 10 then -252 else
    if x.account = x.authorize then -299 else
    if scan r [] x.permissions then 0 else -299 := by
  simp [flight,scan_iff,List.all_eq_true]

theorem too_large : flight r x = -252 ↔ 10 < x.permissions.length := by
  simp [flight,ite_eq_iff]

theorem malformed : flight r x = -299 ↔ x.permissions.length ≤ 10 ∧
    (x.account = x.authorize ∨ ¬x.permissions.Nodup ∨
     ∃ v ∈ x.permissions, DelegateRegistry.delegable r v = false) := by
  simp [flight,ite_eq_iff,List.all_eq_true,Nat.not_lt]
  by_cases a : x.account = x.authorize <;> by_cases b : x.permissions.Nodup <;> simp [a,b]

theorem no_owner : claim x old f = -96 ↔ f.ownerExists = false := by
  simp [claim,ite_eq_iff]

theorem no_target : claim x old f = 138 ↔
    f.ownerExists = true ∧ f.targetExists = false := by
  simp [claim,ite_eq_iff]

theorem pseudo : claim x old f = 196 ↔
    f.ownerExists = true ∧ f.targetExists = true ∧ f.pseudo = true := by
  simp [claim,ite_eq_iff]

theorem missing : claim x old f = 140 ↔
    f.ownerExists = true ∧ f.targetExists = true ∧ f.pseudo = false ∧
    x.permissions = [] ∧ old = none := by
  simp [claim,ite_eq_iff]

def Removable (a : Row) (f : Facts) : Prop :=
  f.removeOwner = true ∧ (a.destinationPage ≠ none → f.removeDestination = true)

theorem removed : (deleteDelegate old f).code = 0 ↔
    ∃ b, old = some b ∧ Removable b f ∧ f.ownerExists = true := by
  cases old with
  | none => simp [deleteDelegate,fail]
  | some b =>
    cases p : b.destinationPage <;> cases ho : f.removeOwner <;>
      cases hd : f.removeDestination <;> cases hr : f.ownerExists <;>
      simp [deleteDelegate,Removable,fail,p,ho,hd,hr]

theorem bad_ledger : (deleteDelegate old f).code = -195 ↔
    ∃ b, old = some b ∧ ¬Removable b f := by
  cases old with
  | none => simp [deleteDelegate,fail]
  | some b =>
    cases p : b.destinationPage <;> cases ho : f.removeOwner <;>
      cases hd : f.removeDestination <;> cases hr : f.ownerExists <;>
      simp [deleteDelegate,Removable,fail,p,ho,hd,hr]

theorem delete_internal : (deleteDelegate old f).code = 144 ↔
    old = none ∨ (∃ b, old = some b ∧ Removable b f ∧ f.ownerExists = false) := by
  cases old with
  | none => simp [deleteDelegate,fail]
  | some b =>
    cases p : b.destinationPage <;> cases ho : f.removeOwner <;>
      cases hd : f.removeDestination <;> cases hr : f.ownerExists <;>
      simp [deleteDelegate,Removable,fail,p,ho,hd,hr]

theorem create_iff : (apply x none f).code = 0 ↔
    f.ownerExists = true ∧ x.permissions ≠ [] ∧ f.reserve = 0 ∧
    f.ownerPage ≠ none ∧ f.destinationPage ≠ none := by
  cases ho : f.ownerExists <;> by_cases empty : x.permissions = [] <;>
    by_cases bal : f.reserve = 0 <;> cases p : f.ownerPage <;> cases q : f.destinationPage <;>
    simp [apply,ho,empty,bal,p,q,fail]

theorem existing_iff : (apply x (some a) f).code = 0 ↔
    f.ownerExists = true ∧ (x.permissions = [] → Removable a f) := by
  cases ho : f.ownerExists <;> by_cases empty : x.permissions = [] <;>
    simp [apply,ho,empty,fail,removed]

theorem success : (execute r x old f).code = 0 ↔
    flight r x = 0 ∧ f.ownerExists = true ∧ f.targetExists = true ∧ f.pseudo = false ∧
    (match old with
    | none => x.permissions ≠ [] ∧ f.reserve = 0 ∧ f.ownerPage ≠ none ∧ f.destinationPage ≠ none
    | some b => x.permissions = [] → Removable b f) := by
  cases old <;> simp [execute_iff,claim_iff,existing_iff,create_iff,and_assoc,and_comm,and_left_comm]

theorem reserve_error (ho : f.ownerExists = true) (nonempty : x.permissions ≠ [])
    (bad : f.reserve ≠ 0) : apply x none f = fail none f.reserve := by
  simp [apply,ho,nonempty,bad]

theorem directory_full (ho : f.ownerExists = true) (nonempty : x.permissions ≠ [])
    (balance : f.reserve = 0) : (apply x none f).code = 121 ↔
    f.ownerPage = none ∨ f.destinationPage = none := by
  cases p : f.ownerPage <;> cases q : f.destinationPage <;>
    simp [apply,ho,nonempty,balance,p,q,fail]

theorem rewrite (ho : f.ownerExists = true) (nonempty : x.permissions ≠ []) :
    apply x (some a) f = ⟨0,some {a with permissions := x.permissions},0⟩ := by
  simp [apply,ho,nonempty]

theorem erased (ok : (execute r x old f).code = 0) :
    (execute r x old f).row = none ↔ x.permissions = [] := by
  rw [executed ok]
  have h := (success.mp ok).2
  cases old with
  | none =>
    have born := create_iff.mp (execute_iff.mp ok).2.2
    cases p : f.ownerPage <;> cases q : f.destinationPage <;>
      simp [p,q,apply,born.1,born.2.1,born.2.2.1] at born ⊢
  | some a =>
    by_cases hz : x.permissions = []
    · have can : Removable a f := h.2.2.2 hz
      cases p : a.destinationPage <;> simp [Removable,p] at can <;>
        simp [apply,deleteDelegate,h.1,hz,p] <;> simp_all
    · simp [apply,h.1,hz]


end XRPL.DelegateCases
