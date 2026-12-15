import XrpEndpointHook

/-! XRP branch of accountSendIOU for an endpoint paired with xrpAccount.
The projected row tracks the real account and the sandbox debit table. -/
namespace XRPL.XrpEndpointSend
open XrpEndpoint (Step amount move)
open XrpEndpointLiquid (View drops reserve)
open XrpEndpointHook (Delta snapshot record)

structure State where
  row : View
  top : Option Delta
  parents : List Delta
  counts : List Nat
  isOpen : Bool
  deriving DecidableEq, Repr

structure Update where
  code : Int
  state : State
  deriving DecidableEq, Repr

structure Result where
  amount : Nat
  cache : Option Nat
  update : Update
  deriving DecidableEq, Repr

def view (u : State) := snapshot u.row (u.top.toList ++ u.parents) u.counts

def modify (u : State) (incoming : Bool) (n : Nat) : State :=
  let x := u.row.balance
  let balance := if incoming then x+n else x-n
  {u with row := {u.row with balance},top := some (record incoming n x u.top)}

def send (u : State) (s : Step) (n : Nat) : Update :=
  if n = 0 ∨ s.account = 0 ∨ u.row.present = false then ⟨0,u⟩
  else if s.last then ⟨0,modify u true n⟩
  else if u.row.balance < n then ⟨if u.isOpen then -395 else 105,u⟩
  else ⟨0,modify u false n⟩

def balance (u : State) (s : Step) := XrpEndpointLiquid.liquid (view u) s.adjustment

def run (u : State) (s : Step) (request : Nat) (cache : Option Nat) : Result :=
  let b := balance u s
  let z := send u s (amount s b request)
  let r := move s b request (z.code == 0) cache
  ⟨r.1,r.2,z⟩

variable {u : State} {s : Step} {n : Nat} {cache : Option Nat}

theorem sufficient : balance u s ≤ u.row.balance := XrpEndpointHook.spendable .. 

theorem send_error : (send u s n).code ≠ 0 ↔
    s.account ≠ 0 ∧ u.row.present = true ∧ s.last = false ∧ u.row.balance < n := by
  unfold send
  by_cases zero : n = 0
  · simp [zero]
  by_cases root : s.account = 0
  · simp [root]
  cases row : u.row.present <;> cases endp : s.last <;>
    simp [zero,root,row,endp]
  split <;> cases u.isOpen <;> simp_all

theorem failed (off : (send u s n).code ≠ 0) :
    send u s n = ⟨if u.isOpen then -395 else 105,u⟩ := by
  obtain ⟨a,b,c,d⟩ := send_error.mp off
  exact if_neg (by simp [a,b,show n ≠ 0 by omega]) |>.trans (by simp [c,d])

theorem clip : amount s (balance u s) n = drops (view u) s n := rfl

theorem success : (send u s (amount s (balance u s) n)).code = 0 := by
  by_cases h : (send u s (amount s (balance u s) n)).code = 0
  · exact h
  obtain ⟨_,_,src,bad⟩ := send_error.mp h
  have le := sufficient (u := u) (s := s)
  rw [amount,if_neg (by simp [src])] at bad
  omega

theorem calculated :
    run u s n cache =
      ⟨drops (view u) s n,some (drops (view u) s n),send u s (drops (view u) s n)⟩ := by
  simp only [run,move,success,beq_self_eq_true,if_true]
  rfl

theorem no_op (zero : n = 0 ∨ s.account = 0 ∨ u.row.present = false) :
    send u s n = ⟨0,u⟩ := by rw [send,if_pos zero]

theorem debit (key : s.account ≠ 0) (row : u.row.present = true) (src : s.last = false) :
    let z := run u s n cache
    z.update.state.row.balance + z.amount = u.row.balance ∧
    (0 < z.amount → z.update.state.top =
      some (record false z.amount u.row.balance u.top)) := by
  rw [calculated]
  simp only
  have le : drops (view u) s n ≤ u.row.balance := by
    have inside := sufficient (u := u) (s := s)
    rw [← clip,amount,if_neg (by simp [src])]
    omega
  by_cases gone : drops (view u) s n = 0
  · simp [gone,send]
  simp [send,gone,key,row,src,Nat.not_lt.mpr le,modify,Nat.sub_add_cancel le]

theorem credit (key : s.account ≠ 0) (row : u.row.present = true) (dst : s.last = true) :
    let z := run u s n cache
    z.amount = n ∧ z.update.state.row.balance = u.row.balance + n ∧
    (0 < n → z.update.state.top = some (record true n u.row.balance u.top)) := by
  rw [calculated]
  by_cases zero : n = 0 <;> simp [drops,amount,dst,send,zero,key,row,modify]

theorem no_fee (u : State) (s : Step) (n : Nat) (cache : Option Nat) :
    let z := run u s n cache
    z.update.code = 0 ∧ z.cache = some z.amount ∧ z.amount ≤ n := by
  rw [calculated]
  exact ⟨success,rfl,XrpEndpoint.amount_le ..⟩

theorem reserve_held (key : s.account ≠ 0) (row : u.row.present = true) (src : s.last = false) :
    min u.row.balance (reserve (view u) s.adjustment) ≤
      (run u s n cache).update.state.row.balance := by
  have h := (debit (n := n) (cache := cache) key row src).1
  have le := XrpEndpointHook.bound u.row.balance (u.top.toList ++ u.parents)
  change (view u).balance ≤ u.row.balance at le
  rw [calculated] at h ⊢
  have present : (view u).present = true := row
  have max := (XrpEndpointLiquid.maximal (v := view u) (n := n) present src).1
  have enough := (XrpEndpointLiquid.limited (v := view u) (n := n) src).1
  simp only at h ⊢
  omega

end XRPL.XrpEndpointSend
