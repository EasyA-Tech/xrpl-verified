import PoolRVPath

namespace XRPL.PoolRVBranches
open PoolRV PoolRVPath Op
set_option maxRecDepth 4096

theorem zero (a : W) :
    eval addFits a 0 = some 1 ∧ eval addValue a 0 = some (a+0) ∧
    eval subFits a 0 = some 1 ∧ eval subValue a 0 = some (a-0) := by
  rw [eval,eval,eval,eval,decoded.1,decoded.2.1,decoded.2.2.1,decoded.2.2.2,
    BitVec.add_comm a 0]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem goA (last : Op) (r : Reg) :
    run (addCode last) 11 4 r =
    run (addCode last) 10 (if (r 10).toInt ≤ (r 12).toInt then 13 else 5) r := by
  rw [run]; rfl

theorem goB (last : Op) (t : Reg) :
    let v := t 12 - t 11
    let r := write (write t 12 v) 12 (v+1)
    run (addCode last) 11 8 t =
    run (addCode last) 8 (if (v+1).toInt ≤ (t 10).toInt then 13 else 11) r := by
  rfl

theorem goC (last : Op) (d : Nat) (t : Reg) (ht : d = 11 ∨ d = 12) :
    let v := t 11 + t 12
    run (subCode d last) 11 9 t =
    run (subCode d last) 9 (if (t 10).toInt ≤ v.toInt then 13 else 11) (write t d v) := by
  rcases ht with rfl|rfl <;> rfl

theorem addPos (a b : W) (p : 0 < b.toInt) :
    (eval addFits a b,eval addValue a b) =
      if a.toInt ≤ (bound-b).toInt then (some 1,some (a+b)) else (some 0,some 0) := by
  rw [eval,eval,decoded.1,decoded.2.1]
  change (run (addCode (addi 10 0 1)) 12 (if b.toInt ≤ 0 then 7 else 3) (ready a b),
    run (addCode (add 10 11 10)) 12 (if b.toInt ≤ 0 then 7 else 3) (ready a b)) = _
  rw [if_neg (Int.not_le.mpr p),prepared,difference,difference]
  let t := write (write (start a b) 12 (-1)) 12 bound
  let r := write t 12 (t 12-t 11)
  rw [goA,goA]
  have k : (r 10).toInt ≤ (r 12).toInt ↔ a.toInt ≤ (bound-b).toInt := Iff.rfl
  by_cases z : a.toInt ≤ (bound-b).toInt
  · rw [if_pos (k.mpr z),if_pos z,BitVec.add_comm a b]; rfl
  · rw [if_neg (mt k.mp z),if_neg z]; rfl

theorem subPos (a b : W) (p : 0 < b.toInt) :
    (eval subFits a b,eval subValue a b) =
      if (bound+b+1).toInt ≤ a.toInt then (some 1,some (a-b)) else (some 0,some 0) := by
  rw [eval,eval,decoded.2.2.1,decoded.2.2.2]
  change (run (subCode 11 (addi 10 0 1)) 12 (if b.toInt ≤ 0 then 8 else 3) (ready a b),
    run (subCode 12 (sub 10 10 11)) 12 (if b.toInt ≤ 0 then 8 else 3) (ready a b)) = _
  rw [if_neg (Int.not_le.mpr p),prepared]
  let r := fun d => write (write (write (write (start a b) 12 (-1)) 12 bound) d (bound+b)) d (bound+b+1)
  change (run (subCode 11 (addi 10 0 1)) 9 (if (bound+b+1).toInt ≤ a.toInt then 13 else 6) (r 11),
    run (subCode 12 (sub 10 10 11)) 9 (if (bound+b+1).toInt ≤ a.toInt then 13 else 6) (r 12)) = _
  split <;> rfl

theorem addNeg (a b : W) (p : b.toInt < 0) :
    (eval addFits a b,eval addValue a b) =
      if (bound-b+1).toInt ≤ a.toInt then (some 1,some (a+b)) else (some 0,some 0) := by
  have ne : b ≠ 0 := by intro h; subst b; exact Int.lt_irrefl _ p
  rw [eval,eval,decoded.1,decoded.2.1]
  change (run (addCode (addi 10 0 1)) 12 (if b.toInt ≤ 0 then 7 else 3) (ready a b),
    run (addCode (add 10 11 10)) 12 (if b.toInt ≤ 0 then 7 else 3) (ready a b)) = _
  rw [if_pos (Int.le_of_lt p),prepared]
  let t := write (write (start a b) 12 (-1)) 12 bound
  change (run (addCode (addi 10 0 1)) 11 (if b = 0 then 13 else 8) t,
    run (addCode (add 10 11 10)) 11 (if b = 0 then 13 else 8) t) = _
  rw [if_neg ne]
  rw [goB,goB]
  let r := write (write t 12 (bound-b)) 12 (bound-b+1)
  change (run (addCode (addi 10 0 1)) 8 (if (bound-b+1).toInt ≤ a.toInt then 13 else 11) r,
    run (addCode (add 10 11 10)) 8 (if (bound-b+1).toInt ≤ a.toInt then 13 else 11) r) = _
  rw [BitVec.add_comm a b]
  split <;> rfl

theorem subNeg (a b : W) (p : b.toInt < 0) :
    (eval subFits a b,eval subValue a b) =
      if a.toInt ≤ (b+bound).toInt then (some 1,some (a-b)) else (some 0,some 0) := by
  have ne : b ≠ 0 := by intro h; subst b; exact Int.lt_irrefl _ p
  rw [eval,eval,decoded.2.2.1,decoded.2.2.2]
  change (run (subCode 11 (addi 10 0 1)) 12 (if b.toInt ≤ 0 then 8 else 3) (ready a b),
    run (subCode 12 (sub 10 10 11)) 12 (if b.toInt ≤ 0 then 8 else 3) (ready a b)) = _
  rw [if_pos (Int.le_of_lt p),prepared]
  let t := write (write (start a b) 12 (-1)) 12 bound
  change (run (subCode 11 (addi 10 0 1)) 11 (if b = 0 then 13 else 9) t,
    run (subCode 12 (sub 10 10 11)) 11 (if b = 0 then 13 else 9) t) = _
  rw [if_neg ne]
  rw [goC _ 11 t (Or.inl rfl),goC _ 12 t (Or.inr rfl)]
  let r := fun d => write t d (b+bound)
  change (run (subCode 11 (addi 10 0 1)) 9 (if a.toInt ≤ (b+bound).toInt then 13 else 11) (r 11),
    run (subCode 12 (sub 10 10 11)) 9 (if a.toInt ≤ (b+bound).toInt then 13 else 11) (r 12)) = _
  split <;> rfl

end XRPL.PoolRVBranches
