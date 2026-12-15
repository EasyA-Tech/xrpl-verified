import PoolRV

namespace XRPL.PoolRVPath
open PoolRV

open Op
def addCode (last : Op) := [addi 12 0 (-1),srli 12 12 1,bge 0 11 5,sub 12 12 11,
  bge 12 10 9,addi 10 0 0,ret,beq 11 0 6,sub 12 12 11,addi 12 12 1,bge 10 12 3,
  addi 10 0 0,ret,last,ret]

def subCode (d : Nat) (last : Op) := [addi 12 0 (-1),srli 12 12 1,bge 0 11 6,add d 12 11,
  addi d d 1,bge 10 d 8,addi 10 0 0,ret,beq 11 0 5,add d 11 12,bge d 10 3,
  addi 10 0 0,ret,last,ret]

theorem decoded :
    addFits.map decode = addCode (addi 10 0 1) ∧
    addValue.map decode = addCode (add 10 11 10) ∧
    subFits.map decode = subCode 11 (addi 10 0 1) ∧
    subValue.map decode = subCode 12 (sub 10 10 11) := by decide +kernel

def ready (a b : W) :=
  let s := start a b
  let t := write s 12 (s 0 + -1)
  write t 12 (t 12 >>> (1:Nat))

set_option maxRecDepth 4096

theorem prepared (a b : W) : ready a b = write (write (start a b) 12 (-1)) 12 bound := by
  have z : start a b 0 = 0 := rfl
  rw [ready,z]
  have i : (0 : W) + -1 = -1 := by decide
  have k : ((-1 : W) >>> (1:Nat)) = bound := by decide
  rw [i]
  exact congrArg (write (write (start a b) 12 (-1)) 12) k

theorem difference (last : Op) (r : Reg) :
    run (addCode last) 12 3 r =
    run (addCode last) 11 4 (write r 12 (r 12 - r 11)) := by
  rw [run]; rfl

theorem branch (last : Op) (r : Reg) (take : (r 10).toInt ≤ (r 12).toInt) :
    run (addCode last) 11 4 r = run (addCode last) 10 13 r := by
  rw [run]
  change run (addCode last) 10 (if (r 10).toInt ≤ (r 12).toInt then 13 else 5) r = _
  rw [if_pos take]

theorem add_path (a b : W) (p : 0 ≤ b.toInt) (q : a.toInt ≤ (bound-b).toInt) :
    eval addFits a b = some 1 ∧ eval addValue a b = some (a+b) := by
  rw [eval,eval,decoded.1,decoded.2.1]
  change run (addCode (addi 10 0 1)) 12 (if b.toInt ≤ 0 then 7 else 3) (ready a b) = some 1 ∧
    run (addCode (add 10 11 10)) 12 (if b.toInt ≤ 0 then 7 else 3) (ready a b) = some (a+b)
  split
  next z =>
    have eq : b = 0 := by
      apply BitVec.eq_of_toInt_eq
      change b.toInt = 0
      omega
    subst b
    exact ⟨rfl,by rw [BitVec.add_comm a]; rfl⟩
  · rw [prepared]
    let t := write (write (start a b) 12 (-1)) 12 bound
    let r := write t 12 (t 12-t 11)
    have h : (r 10).toInt ≤ (r 12).toInt := q
    rw [difference,difference,branch _ r h,branch _ r h,BitVec.add_comm a b]
    exact ⟨rfl,rfl⟩

theorem sub_path (a b : W) (p : 0 ≤ b.toInt) (q : (bound+b+1).toInt ≤ a.toInt) :
    eval subFits a b = some 1 ∧ eval subValue a b = some (a-b) := by
  rw [eval,eval,decoded.2.2.1,decoded.2.2.2]
  change run (subCode 11 (addi 10 0 1)) 12 (if b.toInt ≤ 0 then 8 else 3) (ready a b) = some 1 ∧
    run (subCode 12 (sub 10 10 11)) 12 (if b.toInt ≤ 0 then 8 else 3) (ready a b) = some (a-b)
  split
  next z =>
    have eq : b = 0 := by
      apply BitVec.eq_of_toInt_eq
      change b.toInt = 0
      omega
    subst b
    exact ⟨rfl,rfl⟩
  · rw [prepared]
    let r := fun d => write (write (write (write (start a b) 12 (-1)) 12 bound) d (bound+b)) d (bound+b+1)
    change run (subCode 11 (addi 10 0 1)) 9 (if (bound+b+1).toInt ≤ a.toInt then 13 else 6) (r 11) = some 1 ∧
      run (subCode 12 (sub 10 10 11)) 9 (if (bound+b+1).toInt ≤ a.toInt then 13 else 6) (r 12) = some (a-b)
    rw [if_pos q]
    exact ⟨rfl,rfl⟩

end XRPL.PoolRVPath
