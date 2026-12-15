import BridgeLock

/-! Source-chain commitment trace for a fixed native bridge. Emit the
    original source fields only when the actual projected transfer succeeds. -/
namespace XRPL.BridgeCommitments
open BridgeTransfer (Accounts Env total)
open BridgeSetup (Spec Row Store read side door)
open BridgeLock (spend)

structure Tx where
  id : Nat
  src : Nat
  dst : Option Nat
  amount : Int
  before : Int
  env : Env
  store : Store

structure Event where
  id : Nat
  source : Nat
  dst : Option Nat
  amount : Int
  locking : Bool
  deriving DecidableEq, Repr

def request (b : Spec) (x : Tx) : BridgeLock.Request := ⟨b,x.src,x.amount⟩

def result (b : Spec) (s : Accounts) (x : Tx) :=
  BridgeLock.run x.env s x.before x.store (request b x)

def entry (x : Tx) (lock : Bool) : Event := ⟨x.id,x.src,x.dst,x.amount,lock⟩

def emitted (b : Spec) (s : Accounts) (x : Tx) : Option Event := do
  if (result b s x).code ≠ 0 then none else
  let r ← read x.store b
  let l ← side b r.account
  some (entry x l)

def run (b : Spec) (s : Accounts) : List Tx → List Event × Accounts
  | [] => ([],s)
  | x::xs =>
    let (es,u) := run b (result b s x).accounts xs
    ((emitted b s x).toList ++ es,u)

def Transfer (b : Spec) (s t : Accounts) (e : Event) : Prop :=
  let k := door b e.locking
  0 < e.amount ∧ e.amount ≤ 10^17 ∧ e.source ≠ k ∧
  ∃ a d, s e.source = some a ∧ s k = some d ∧
    t e.source = some {a with balance := a.balance - e.amount} ∧
    t k = some {d with balance := d.balance + e.amount} ∧
    ∀ k', k' ≠ e.source → k' ≠ k → t k' = s k'

variable {b : Spec} {s t : Accounts} {x : Tx} {e : Event} {xs : List Tx} {es : List Event}

theorem emitted_iff : emitted b s x = some e ↔
    (result b s x).code = 0 ∧ ∃ r l, read x.store b = some r ∧
    side b r.account = some l ∧ e = entry x l := by
  by_cases ok : (result b s x).code = 0
  · simp only [emitted,ok,ne_eq,not_true,if_false,Option.bind_eq_bind,Option.bind_eq_some,
      Option.some.injEq,true_and]
    constructor
    · rintro ⟨r,h,l,f,rfl⟩; exact ⟨r,l,h,f,rfl⟩
    rintro ⟨r,l,h,f,rfl⟩; exact ⟨r,h,l,f,rfl⟩
  simp [emitted,ok]

theorem accepted : (emitted b s x).isSome = true ↔ (result b s x).code = 0 := by
  constructor
  · intro h
    obtain ⟨e,eq⟩ := Option.isSome_iff_exists.mp h
    exact (emitted_iff.mp eq).1
  intro ok
  obtain ⟨r,_,_,hit,ready,_⟩ := BridgeLock.run_iff.mp ok
  obtain ⟨l,localSide,_⟩ := ready.2.2.2
  exact Option.isSome_iff_exists.mpr ⟨_,emitted_iff.mpr ⟨ok,r,l,hit,localSide,rfl⟩⟩

theorem transfer (hit : emitted b s x = some e) :
    Transfer b s (result b s x).accounts e := by
  obtain ⟨ok,r,l,found,direction,rfl⟩ := emitted_iff.mp hit
  obtain ⟨row,a,d,stored,_,ready,src,dst,sent,got,frame⟩ := BridgeLock.effect ok
  obtain rfl := Option.some.inj (found.symm.trans stored)
  have eq : spend (request b x) = x.amount := if_pos ready.1
  rw [eq] at sent got
  simp only [Transfer,entry,BridgeSetup.side_door direction]
  exact ⟨ready.1,ready.2.1,Ne.symm ready.2.2.1,a,d,src,dst,sent,got,frame⟩

theorem occurrence (h : run b s xs = (es,t)) (inside : e ∈ es) :
    ∃ pre x rest earlier u later, xs = pre ++ x::rest ∧
      run b s pre = (earlier,u) ∧ emitted b u x = some e ∧
      Transfer b u (result b u x).accounts e ∧
      run b (result b u x).accounts rest = (later,t) ∧ es = earlier ++ e::later := by
  induction xs generalizing s es with
  | nil => cases h; contradiction
  | cons x xs ih =>
    cases ht : run b (result b s x).accounts xs with
    | mk out v =>
      simp only [run,ht] at h
      cases h
      rcases List.mem_append.mp inside with first|more
      · have he := Option.mem_toList.mp first
        exact ⟨[],x,xs,[],s,out,rfl,rfl,he,transfer he,ht,by rw [he]; rfl⟩
      obtain ⟨pre,y,rest,earlier,u,later,rfl,first,hit,paid,last,rfl⟩ := ih ht more
      refine ⟨x::pre,y,rest,(emitted b s x).toList ++ earlier,u,later,rfl,?_,hit,paid,last,?_⟩
      · simp only [run,first]
      rw [List.append_assoc]

theorem conserved {ks : List Nat} (h : run b s xs = (es,t)) (nd : ks.Nodup)
    (cover : ∀ x ∈ xs, BridgeLock.Covers ks x.store (request b x)) :
    total t ks = total s ks := by
  induction xs generalizing s es with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases ht : run b (result b s x).accounts xs with
    | mk out v =>
      simp only [run,ht] at h
      cases h
      exact (ih ht (fun y hy => cover _ (List.mem_cons_of_mem _ hy))).trans
        (BridgeLock.conserved x.env s x.before nd (cover x List.mem_cons_self))

end XRPL.BridgeCommitments
