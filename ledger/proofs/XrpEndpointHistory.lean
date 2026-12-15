import XrpEndpointSend
import Accounting

/-! Repeated endpoint movements at one real account in a single
PaymentSandbox layer. Incoming credits stay unavailable for reuse. -/
namespace XRPL.XrpEndpointHistory
open XrpEndpoint (Step)
open XrpEndpointHook (Delta hook record)
open XrpEndpointSend (State modify send run view)
open XrpEndpointLiquid (drops)

def entry (u : State) : Delta := u.top.getD ⟨u.row.balance,0,0⟩

def Balanced (u : State) : Prop :=
  u.parents = [] ∧ u.row.balance + (entry u).debits = (entry u).original + (entry u).credits

def free (u : State) := (entry u).original - (entry u).debits

def spent (s : Step) (n : Nat) := if s.last then 0 else n

variable {u : State} {s : Step} {n : Nat} {cache : Option Nat}

theorem fresh (top : u.top = none) (root : u.parents = []) : Balanced u := by
  simp [Balanced,entry,root,top]

theorem available (h : Balanced u) : (view u).balance = free u := by
  obtain ⟨root,balance⟩ := h
  change hook u.row.balance (u.top.toList ++ u.parents) = _
  cases eq : u.top with
  | none => simp [free,entry,root,eq,XrpEndpointHook.without]
  | some d =>
    simp [free,entry,root,eq,XrpEndpointHook.single] at balance ⊢
    omega

theorem safe (h : Balanced u) : drops (view u) s n ≤ free u ∨ s.last = true := by
  cases dir : s.last
  · exact Or.inl (Nat.le_trans (XrpEndpointLiquid.limited dir).1 (Nat.le_of_eq (available h)))
  exact Or.inr rfl

theorem changed (h : Balanced u) (s : Step)
    (limit : n ≤ free u ∨ s.last = true) :
    Balanced (modify u s.last n) ∧ free (modify u s.last n) + spent s n = free u := by
  obtain ⟨root,balance⟩ := h
  unfold free at limit
  cases dir : s.last <;>
    simp [Balanced,free,entry,XrpEndpointSend.modify,record,spent,dir,root] at balance limit ⊢ <;> omega

theorem step (h : Balanced u) (key : s.account ≠ 0) :
    let z := run u s n cache
    Balanced z.update.state ∧ free z.update.state + spent s z.amount = free u := by
  rw [XrpEndpointSend.calculated]
  simp only
  by_cases absent : drops (view u) s n = 0 ∨ s.account = 0 ∨ u.row.present = false
  · rw [XrpEndpointSend.no_op absent]
    rcases absent with empty | zero | miss
    · simp [spent,empty,h]
    · contradiction
    · cases dir : s.last <;>
        simp [spent,drops,XrpEndpoint.amount,dir,XrpEndpointLiquid.liquid,view,
          XrpEndpointHook.snapshot,miss,h]
  have le := safe (s := s) (n := n) h
  have yes := changed h s le
  have cap := XrpEndpointSend.sufficient (u := u) (s := s)
  have keep : send u s (drops (view u) s n) = ⟨0,modify u s.last (drops (view u) s n)⟩ := by
    rw [send,if_neg absent]
    cases dir : s.last
    · have lt : ¬u.row.balance < drops (view u) s n := by
        rw [← XrpEndpointSend.clip,XrpEndpoint.amount,if_neg (by simp [dir])]
        omega
      simp [lt]
    rfl
  rw [keep]
  exact yes

structure Action where
  endpoint : Step
  request : Nat
  prior : Option Nat

def replay (u : State) : List Action → State × Nat
  | [] => (u,0)
  | a :: xs =>
    let z := run u a.endpoint a.request a.prior
    let result := replay z.update.state xs
    (result.1,spent a.endpoint z.amount + result.2)

theorem history {xs : List Action} {id : Nat} (h : Balanced u) (key : id ≠ 0)
    (same : ∀ a ∈ xs, a.endpoint.account = id) :
    Balanced (replay u xs).1 ∧ free (replay u xs).1 + (replay u xs).2 = free u := by
  induction xs generalizing u with
  | nil => exact ⟨h,rfl⟩
  | cons a xs ih =>
    have ok : a.endpoint.account ≠ 0 := by rw [same a (List.mem_cons_self ..)];exact key
    obtain ⟨good,first⟩ := step (n := a.request) (cache := a.prior) h ok
    obtain ⟨final,total⟩ := ih good (fun y hy => same y (List.mem_cons_of_mem _ hy))
    simp only [replay]
    exact ⟨final,by omega⟩

theorem no_reuse {xs : List Action} {id : Nat} (top : u.top = none) (root : u.parents = [])
    (key : id ≠ 0) (same : ∀ a ∈ xs, a.endpoint.account = id) :
    (replay u xs).2 + (view (replay u xs).1).balance = u.row.balance := by
  obtain ⟨balanced,total⟩ := history (fresh top root) key same
  rw [available balanced,Nat.add_comm,total]
  simp [free,entry,top]

/-- Matching a source debit to a destination credit yields a neutral
two-account change. Separate fee changes can be combined via Accounting. -/
theorem paired {v : State} {t : Step} {other : Option Nat}
    (key : s.account ≠ 0) (dst : t.account ≠ 0)
    (row : u.row.present = true) (receiving : v.row.present = true)
    (source : s.last = false) (target : t.last = true) :
    let a := run u s n cache
    let b := run v t a.amount other
    a.amount = b.amount ∧
      a.update.state.row.balance + b.update.state.row.balance = u.row.balance + v.row.balance := by
  let a := run u s n cache
  obtain ⟨eq,add,_⟩ := XrpEndpointSend.credit (n := a.amount) (cache := other) dst receiving target
  have sub := (XrpEndpointSend.debit (n := n) (cache := cache) key row source).1
  exact ⟨eq.symm,by rw [add];unfold a at *;omega⟩

theorem fees {v : State} {charges : List Accounting.Change} {fee authorized : Int}
    (paid : Accounting.accepts charges fee authorized = true)
    (key : s.account ≠ 0) (row : u.row.present = true) (source : s.last = false)
    (positive : 0 < (run u s n cache).amount)
    (supply : (u.row.balance : Int) + v.row.balance ≤ Accounting.cap) :
    Accounting.accepts (charges ++ Accounting.direct u.row.balance v.row.balance
      (run u s n cache).amount 0) fee authorized = true := by
  have sub := (XrpEndpointSend.debit (n := n) (cache := cache) key row source).1
  exact (Accounting.payment_separate_payer (reserve := 0) paid
    (by omega) (by omega) (by decide) (Int.ofNat_nonneg _) supply).1

end XRPL.XrpEndpointHistory
