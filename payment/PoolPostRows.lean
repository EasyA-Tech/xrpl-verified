import PoolFillPublish
import XrpEndpointSend

namespace XRPL.PoolPostRows
open PoolSwapSequence (Reserves)
open PoolFillReplay (Market)
open XrpEndpointSend (State)

structure Rows where
  payer : State
  pool : State
  tokens : MptEndpointLedger.State
  receiver : Nat
  deriving DecidableEq, Repr

def reserves (r : Rows) : Reserves := ⟨r.pool.row.balance,r.tokens.balance.getD 0⟩

def post (m : Market) (r : Rows) (x y : Nat) : Option Rows := do
  if m.pool.ki != .xrp || m.pool.ko != .mpt then none else
  if m.account = 0 ∨ m.pool.owner = 0 ∨ m.account = m.pool.owner ∨
      r.payer.row.present = false ∨ r.pool.row.present = false then none else
  let a := XrpEndpointSend.run r.payer ⟨m.account,false,false,0⟩ x none
  if a.amount ≠ x then none else
  let b := XrpEndpointSend.run r.pool ⟨m.pool.owner,true,false,0⟩ x none
  let d := MptEndpointLedger.send true true r.tokens y
  if d.code ≠ 0 then none else
  let c := MptEndpointLedger.send true false {d.state with balance := some r.receiver} y
  if c.code ≠ 0 then none else
  return ⟨a.update.state,b.update.state,{d.state with outstanding := c.state.outstanding},
    c.state.balance.getD 0⟩

def Exact (r v : Rows) (x y : Nat) : Prop :=
  v.payer.row.balance + x = r.payer.row.balance ∧
  v.pool.row.balance = r.pool.row.balance + x ∧
  (reserves v).b + y = (reserves r).b ∧
  v.receiver = r.receiver + y ∧
  v.tokens.outstanding = r.tokens.outstanding ∧
  v.tokens.maximum = r.tokens.maximum

variable {m : Market} {r v : Rows} {x y : Nat}

theorem exact (h : post m r x y = some v) : Exact r v x y := by
  unfold post at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  next valid =>
    simp only [not_or,Bool.not_eq_false] at valid
    obtain ⟨payer,pool,_,present,existsPool⟩ := valid
    split at h
    · contradiction
    next actual =>
      have debit := (XrpEndpointSend.debit (u := r.payer)
        (s := ⟨m.account,false,false,0⟩) (n := x) (cache := none) payer present rfl).1
      have credit := (XrpEndpointSend.credit (u := r.pool)
        (s := ⟨m.pool.owner,true,false,0⟩) (n := x) (cache := none) pool existsPool rfl).2.1
      rw [Decidable.of_not_not actual] at debit
      split at h
      · contradiction
      next redeemed =>
        obtain ⟨b,bal,lo,out,d⟩ := MptEndpointLedger.debit (Decidable.of_not_not redeemed)
        split at h
        · contradiction
        next issued =>
          obtain ⟨a,eq,c⟩ := MptEndpointLedger.credit (Decidable.of_not_not issued)
          change some r.receiver = some a at eq
          cases eq
          rw [c,d] at h
          cases h
          exact ⟨debit,credit,by simp [reserves,bal,Nat.sub_add_cancel lo],rfl,
            Nat.sub_add_cancel out,rfl⟩

def Conserved (r v : Rows) :=
  v.payer.row.balance + v.pool.row.balance = r.payer.row.balance + r.pool.row.balance ∧
  (reserves v).b + v.receiver = (reserves r).b + r.receiver ∧
  v.tokens.outstanding = r.tokens.outstanding ∧ v.tokens.maximum = r.tokens.maximum

theorem conserved (h : Exact r v x y) : Conserved r v := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨by omega,by omega,e,f⟩

end XRPL.PoolPostRows
