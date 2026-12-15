import ProposalCreate

/-! Candidate row effects after the duplicate check has proved the slot vacant. -/
namespace XRPL.ProposalApply
open ProposalHelpers ProposalCreate

structure Facts where
  found : Bool
  reserve : Int
  page : Option Nat
  sponsor : Option Nat
  deriving DecidableEq, Repr

def stop (code : Int) : DeleteResult := ⟨code, none, 0⟩

def newRow (x : Packet) (f : Facts) (page : Nat) : Row :=
  ⟨x.account,x.tx,some x.expiration,page,f.sponsor⟩

def apply (x : Packet) (f : Facts) : DeleteResult :=
  if !f.found then stop (-192)
  else if f.reserve ≠ 0 then stop f.reserve
  else match f.page with
    | none => stop 121
    | some page => ⟨0,some (newRow x f page),proposalOwnerCount x.tx⟩

def execute (x : Packet) (inner : Option Int) (localOK : Bool) (v : View) (f : Facts) :
    DeleteResult :=
  if flight x inner localOK ≠ 0 then stop (flight x inner localOK)
  else if claim x v ≠ 0 then stop (claim x v)
  else apply x f

variable {x : Packet} {inner : Option Int} {localOK : Bool} {v : View} {f : Facts} {p : Nat}

theorem apply_iff : (apply x f).code = 0 ↔
    f.found = true ∧ f.reserve = 0 ∧ f.page ≠ none := by
  cases ha : f.found <;> by_cases hr : f.reserve = 0 <;> cases hp : f.page <;>
    simp [apply,stop,ha,hr,hp]

theorem execute_iff : (execute x inner localOK v f).code = 0 ↔
    flight x inner localOK = 0 ∧ claim x v = 0 ∧ (apply x f).code = 0 := by
  by_cases a : flight x inner localOK = 0 <;> by_cases b : claim x v = 0 <;>
    simp [execute,stop,a,b]

theorem effect (h : (execute x inner localOK v f).code = 0) :
    ∃ page, f.page = some page ∧
      execute x inner localOK v f = ⟨0,some (newRow x f page),proposalOwnerCount x.tx⟩ := by
  obtain ⟨a,b,c⟩ := execute_iff.mp h
  obtain ⟨g,r,present⟩ := apply_iff.mp c
  obtain ⟨page, eq⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr present)
  exact ⟨page,eq,by simp [execute,apply,a,b,g,r,eq]⟩

theorem apply_failed (bad : (apply x f).code ≠ 0) :
    (apply x f).row = none ∧ (apply x f).delta = 0 := by
  cases ha : f.found <;> by_cases hr : f.reserve = 0 <;> cases hp : f.page <;>
    simp_all [apply,stop]

theorem rollback (bad : (execute x inner localOK v f).code ≠ 0) :
    (execute x inner localOK v f).row = none ∧ (execute x inner localOK v f).delta = 0 := by
  unfold execute at *
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  simp_all only
  exact apply_failed bad

theorem launch (h : (execute x inner localOK v f).code = 0) :
    proxy x.tx = some (key x) ∧
    x.ticket.map (fun n => (x.account,n)) ≠ some (key x) ∧
    isTerminal v.close (v.seq+1) (some x.expiration) x.tx = false ∧
    (execute x inner localOK v f).delta ∈ ([5,10] : List Int) := by
  obtain ⟨a,b,_⟩ := execute_iff.mp h
  obtain ⟨_,_,eq⟩ := effect h
  refine ⟨(proxy_key a).1,ticket_distinct a,live_next b,?_⟩
  rcases ownerCount x.tx with l | l <;> simp [eq,l]

end XRPL.ProposalApply
