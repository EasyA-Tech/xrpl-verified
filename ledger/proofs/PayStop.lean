import PayPath
import PayWindow

/-! A precise stopping condition for a history with consistent LedgerHashes
    rows. Keep all executed prefixes and the first failed gate explicit. -/
namespace XRPL.PayStop
open PayPath PayWindow
open SHAMap (Tree)
open SHAHalf (hash)
open ValidatedClose (profile)

def coherent (s : State) := Mutation.canonical s.tree ∧ ∃ chain, Window chain s.header.seq.val s.tree

def select (sys : System) (s : State) (i : Input) :=
  Validation.select (profile sys.network) (cfg sys s i) s.header s.tree i.bytes

def Stopped (sys : System) (s : State) (is : List Input) :=
  ∃ pre i rest ds u, is = pre ++ i::rest ∧ Trace sys s pre ds u ∧ select sys u i = none

variable {sys : System} {s u v : State} {i : Input} {d : Child}
  {is js : List Input} {ds es : List Child}

theorem advance (spaces : Spaces) (ready : coherent s) (h : Step sys s i d) :
    coherent (after d) := by
  obtain ⟨_,chain,win⟩ := ready
  exact ⟨canonical h,_,PayWindow.advance spaces win h.certified⟩

theorem preserved (spaces : Spaces) (ready : coherent s) (tr : Trace sys s is ds v) :
    coherent v := by
  induction tr with
  | nil => exact ready
  | cons h _ ih => exact ih (advance spaces ready h)

theorem proceeds (sep : Separate) (spaces : Spaces) (ready : coherent s) :
    (∃ d, next sys s i = some d) ↔ ∃ p, select sys s i = some p := by
  have apart := sep s.header.seq.val s.header.seq.isLt
  constructor
  · rintro ⟨d,hit⟩
    have step := (step_iff sep ready.1).mp hit
    obtain ⟨_,_,_,_,_,_,ok,_⟩ := step.read
    exact ⟨_,PaySigned.select_iff.mpr ⟨ok,step.eligible⟩⟩
  rintro ⟨⟨f,p,x,y⟩,sel⟩
  obtain ⟨can,chain,win⟩ := ready
  obtain ⟨old,hist,rows⟩ := PayWindow.loaded spaces win
  obtain ⟨ok,eligible⟩ := PaySigned.select_iff.mp sel
  obtain ⟨fees,rd,_⟩ := Validation.fee_iff.mp ok.fee
  obtain ⟨ms,b,done⟩ := (PaySigned.exists_iff (clock := i.timing) can apart).mpr
    ⟨old,hist,f,p,x,y,rows,ok,eligible⟩
  exact ⟨⟨p,fees,ms,b⟩,by rw [next,PaySigned.decoded ok,rd,done]; rfl⟩

theorem stops (sep : Separate) (spaces : Spaces) (ready : coherent s) :
    next sys s i = none ↔ select sys s i = none := by
  have iff := proceeds (sys := sys) (i := i) sep spaces ready
  cases a : next sys s i <;> cases b : select sys s i <;> simp [a,b] at iff ⊢

theorem first (sep : Separate) (spaces : Spaces) (ready : coherent s)
    (fail : run sys s is = none) : Stopped sys s is := by
  induction is generalizing s with
  | nil => contradiction
  | cons i is ih =>
    cases hit : next sys s i with
    | none => exact ⟨[],i,is,[],s,rfl,.nil _,(stops sep spaces ready).mp hit⟩
    | some d =>
      have h := (step_iff sep ready.1).mp hit
      have tail : run sys (after d) is = none := by
        cases eq : run sys (after d) is with
        | none => rfl
        | some pair => simp [run,hit,eq] at fail
      obtain ⟨pre,j,rest,ds,u,rfl,tr,stuck⟩ := ih (advance spaces ready h) tail
      exact ⟨i::pre,j,rest,d::ds,u,rfl,.cons h tr,stuck⟩

theorem unsatisfied (tr : Trace sys s is ds u) (stop : select sys u i = none)
    (sep : Separate) (spaces : Spaces) (ready : coherent s) :
    run sys s (is ++ i::js) = none := by
  induction tr with
  | nil => simp [run,(stops sep spaces ready).mpr stop]
  | cons h _ ih =>
    have go := (step_iff sep ready.1).mpr h
    simp [run,go,ih stop (advance spaces ready h)]

theorem rejected (sep : Separate) (spaces : Spaces) (ready : coherent s) :
    run sys s is = none ↔ Stopped sys s is := by
  refine ⟨first sep spaces ready,?_⟩
  rintro ⟨pre,i,rest,ds,u,rfl,tr,stop⟩
  exact unsatisfied tr stop sep spaces ready

theorem reachable (sep : Separate) (spaces : Spaces) (ready : coherent s) :
    (∃ ds v, Trace sys s is ds v) ↔
    ∀ pre i rest ds u, is = pre ++ i::rest → Trace sys s pre ds u → select sys u i ≠ none := by
  constructor
  · rintro ⟨ds,v,tr⟩ pre i rest es u rfl trace stop
    have done := (run_iff sep ready.1).mpr tr
    rw [unsatisfied trace stop sep spaces ready] at done
    contradiction
  intro all
  cases go : run sys s is with
  | none =>
    obtain ⟨pre,i,rest,ds,u,eq,tr,stop⟩ := first sep spaces ready go
    exact (all _ _ _ _ _ eq tr stop).elim
  | some pair =>
    obtain ⟨ds,v⟩ := pair
    exact ⟨ds,v,(run_iff sep ready.1).mp go⟩
end XRPL.PayStop
