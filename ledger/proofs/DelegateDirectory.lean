import DelegateCases
import DeleteDirectory

/-! Project the directory links for a delegate and the AccountDelete callback. -/
namespace XRPL.DelegateDirectory
open DelegateSet
open DeleteDirectory (Entry Erasable clean handler)

abbrev Link := Nat × Nat

def links : Option Row → List Link
  | none => []
  | some a => (a.account,a.ownerPage) ::
      ((a.destinationPage.map (fun p => (a.authorize,p))).toList)

def callback (id : BitVec 256) (i : Nat) (a : Row) (f : Facts) : Entry :=
  ⟨id,some 0x0083,(deleteDelegate (some a) f).code,i⟩

variable {a : Row} {f : Facts} {i : Nat} {id : BitVec 256}
    {old : Option Row} {z : Result} {x : Packet}

theorem handler_correct : handler 0x0083 = some .delegate := by decide

theorem callback_iff : Erasable (callback id i a f) ↔
    DelegateCases.Removable a f ∧ f.ownerExists = true ∧ 0 < i := by
  have ok : DeleteDirectory.Removable (callback id i a f) := ⟨_,_,rfl,handler_correct⟩
  rw [Erasable,and_iff_right ok]
  simp [callback,DelegateCases.removed,and_assoc]

theorem clean_iff {prior rest : List Entry} (before : ∀ e ∈ prior, Erasable e) :
    clean (prior ++ callback id i a f :: rest) = 0 ↔
    DelegateCases.Removable a f ∧ f.ownerExists = true ∧ 0 < i ∧ clean rest = 0 := by
  simp only [DeleteDirectory.clean_iff,List.forall_mem_append,List.forall_mem_cons,
    callback_iff,and_assoc]
  exact and_iff_right before

theorem erased : (deleteDelegate (some a) f).code = 0 ↔
    deleteDelegate (some a) f = ⟨0,none,-1⟩ := by
  constructor
  · intro ok
    obtain ⟨b,eq,⟨owner,dest⟩,existsOwner⟩ := DelegateCases.removed.mp ok
    have h := Option.some.inj eq
    subst b
    cases p : a.destinationPage with
    | none => simp [deleteDelegate,p,owner,existsOwner]
    | some q =>
      have rem := dest (by simp [p])
      simp [deleteDelegate,p,owner,existsOwner,rem]
  · intro ok
    rw [ok]

theorem direct_failure (notok : (deleteDelegate old f).code ≠ 0) :
    (deleteDelegate old f).row = old ∧ (deleteDelegate old f).delta = 0 := by
  cases old with
  | none => exact ⟨rfl,rfl⟩
  | some b =>
    cases own : f.removeOwner <;> cases p : b.destinationPage <;>
      cases dest : f.removeDestination <;> cases haveRoot : f.ownerExists <;>
      simp [deleteDelegate,own,p,dest,haveRoot,fail] at notok ⊢

theorem created (h : Effect x f old z) (added : z.delta = 1) :
    old = none ∧ ∃ p q, f.ownerPage = some p ∧ f.destinationPage = some q ∧
    links z.row = [(x.account,p),(x.authorize,q)] ∧ z.row = some (create x f p q) := by
  cases h with
  | created p q _ pair _ => exact ⟨rfl,p,q,pair.1,pair.2,rfl,rfl⟩
  | failed | updated | deleted => simp [fail] at added

theorem unchanged (h : Effect x f old z) (same : z.delta = 0) :
    links z.row = links old ∧ z.row.bind Row.sponsor = old.bind Row.sponsor := by
  cases h <;> simp [fail,links] at same ⊢

theorem removed (h : Effect x f old z) (gone : z.delta = -1) :
    links z.row = [] ∧ ∃ a, old = some a ∧ DelegateCases.Removable a f := by
  cases h with
  | deleted a _ removed => exact ⟨rfl,_,rfl,removed⟩
  | failed | updated | created => simp [fail] at gone


end XRPL.DelegateDirectory
