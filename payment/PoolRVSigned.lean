import PoolRVLimits

namespace XRPL.PoolRVSigned
open PoolRV PoolRVLimits

def spec (n : Int) : Option W × Option W :=
  if fits n then (some 1,some (BitVec.ofInt 64 n)) else (some 0,some 0)

theorem add (a b : W) :
    (eval addFits a b,eval addValue a b) = spec (a.toInt+b.toInt) := by
  have ha := range a
  unfold fits at ha
  have eq : BitVec.ofInt 64 (a.toInt+b.toInt) = a+b := by
    rw [BitVec.ofInt_add,BitVec.ofInt_toInt,BitVec.ofInt_toInt]
  rw [spec,eq]
  rcases Int.lt_trichotomy b.toInt 0 with neg|z|pos
  · rw [PoolRVBranches.addNeg a b neg,loNeg b neg]
    have h : -(2^63)-b.toInt ≤ a.toInt ↔ fits (a.toInt+b.toInt) := by unfold fits; omega
    simp only [h]
  · have bz : b = 0 := BitVec.eq_of_toInt_eq z
    subst b
    rw [if_pos (by unfold fits; omega)]
    exact Prod.ext (PoolRVBranches.zero a).1 (PoolRVBranches.zero a).2.1
  · rw [PoolRVBranches.addPos a b pos,hiPos b pos]
    have h : a.toInt ≤ 2^63-1-b.toInt ↔ fits (a.toInt+b.toInt) := by unfold fits; omega
    simp only [h]

theorem sub (a b : W) :
    (eval subFits a b,eval subValue a b) = spec (a.toInt-b.toInt) := by
  have ha := range a
  unfold fits at ha
  have eq (f : fits (a.toInt-b.toInt)) : BitVec.ofInt 64 (a.toInt-b.toInt) = a-b := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt,BitVec.toInt_sub]
  rw [spec]
  rcases Int.lt_trichotomy b.toInt 0 with neg|z|pos
  · rw [PoolRVBranches.subNeg a b neg,hiNeg b neg]
    have h : a.toInt ≤ b.toInt+(2^63-1) ↔ fits (a.toInt-b.toInt) := by unfold fits; omega
    simp only [h]
    split
    next f => rw [eq f]
    · rfl
  · have bz : b = 0 := BitVec.eq_of_toInt_eq z
    subst b
    have f : fits (a.toInt-(0:W).toInt) := by unfold fits; omega
    rw [if_pos f,eq f]
    exact Prod.ext (PoolRVBranches.zero a).2.2.1 (PoolRVBranches.zero a).2.2.2
  · rw [PoolRVBranches.subPos a b pos,loPos b pos]
    have h : -(2^63)+b.toInt ≤ a.toInt ↔ fits (a.toInt-b.toInt) := by unfold fits; omega
    simp only [h]
    split
    next f => rw [eq f]
    · rfl

theorem contract {flag result : Option W} {n : Int} (ok : (flag,result) = spec n) :
    (fits n ↔ flag = some 1) ∧ (¬fits n ↔ flag = some 0) ∧
    (fits n → ∃ w, result = some w ∧ w.toInt = n) ∧ (¬fits n → result = some 0) := by
  unfold spec at ok
  split at ok
  next f =>
    cases ok
    refine ⟨iff_of_true f rfl,iff_of_false (by simp [f]) (by decide),?_,fun h => False.elim (h f)⟩
    exact fun _ => ⟨_,rfl,by rw [BitVec.toInt_ofInt,reduce f]⟩
  next no =>
    cases ok
    exact ⟨iff_of_false no (by decide),iff_of_true no rfl,fun h => False.elim (no h),fun _ => rfl⟩

end XRPL.PoolRVSigned
