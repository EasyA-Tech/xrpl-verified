import SandboxMerge

namespace XRPL.SandboxRecord
open Sandbox SandboxMerge
variable {a b c d e f n m k : Nat} {x y : Int} {t u : Token}

theorem sender :
    adjust (record (.iou a b c n x)) a b c = some ⟨n,x⟩ := by
  by_cases h : a < b <;> simp [record,adjust,atKey,h]

theorem receiver (distinct : a ≠ b) :
    adjust (record (.iou a b c n x)) b a c = some ⟨0,-x⟩ := by
  rw [adjust,record,exchanged b a]
  rcases Nat.lt_or_gt_of_ne distinct with h|h
  · simp [h,Nat.not_lt_of_ge (Nat.le_of_lt h),atKey]
  · simp [h,Nat.not_lt_of_ge (Nat.le_of_lt h),atKey]

theorem key_iff : key a b c = key d e f ↔
    c = f ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  unfold key
  (repeat' split) <;> simp only [Pair.mk.injEq] <;> omega

theorem absent (h : key d e f ≠ key a b c) :
    adjust (record (.iou a b c n x)) d e f = none := by simp [adjust,record,atKey,h]

theorem both (h : a ≠ b) :
    let s := layer [.iou a b c n x,.iou b a c m y]
    adjust s a b c = some ⟨n,x⟩ ∧ adjust s b a c = some ⟨m,-x⟩ := by
  have split : layer [.iou a b c n x,.iou b a c m y] =
      combine (record (.iou a b c n x)) (record (.iou b a c m y)) := rfl
  dsimp only
  rw [split]
  constructor
  · change (fun s => adjust s a b c) _ = _
    rw [lines a b c _ _]
    simp [sender,receiver (Ne.symm h),lift,holder]
  · change (fun s => adjust s b a c) _ = _
    rw [lines b a c _ _]
    simp [sender,receiver h,lift,holder]

theorem issue (h : b ≠ t.issuer) :
    let s := record (.mpt t.issuer b t n k x)
    token s b t = some ⟨0,k⟩ ∧ token s t.issuer t = some ⟨n,x⟩ ∧
      selfIssue s t = some ⟨0,x⟩ := by
  simp [record,token,selfIssue,posting,atKey,h]

theorem redeem (h : a ≠ t.issuer) :
    let s := record (.mpt a b t n k x)
    token s a t = some ⟨n,k⟩ ∧ token s t.issuer t = some ⟨0,x⟩ ∧
      selfIssue s t = some ⟨0,x⟩ := by
  simp [record,token,selfIssue,posting,atKey,h]

theorem uninvolved (h : d ≠ t.issuer) (ha : d ≠ a) (hb : d ≠ b) :
    token (record (.mpt a b t n k x)) d t = none := by
  by_cases hh : a = t.issuer <;> simp [record,token,posting,atKey,h,ha,hb,hh]

theorem different (h : u ≠ t) : token (record (.mpt a b t n k x)) d u = none := by
  simp [record,token,atKey,h]

theorem own_issue (h : a ≠ t.issuer) :
    let s := record (.self t n x)
    token s t.issuer t = some ⟨0,x⟩ ∧ token s a t = none ∧
      selfIssue s t = some ⟨n,x⟩ := by
  simp [record,token,selfIssue,atKey,h]

theorem owner_change (u v : Counts) :
    (record (.owner a u v)).counts a = some (top u v) := by
  simp [record,atKey]

theorem append {q : Table → Option Adjustment} (h : projects q) (xs : List Event)
    (e : Event) : q (layer (xs ++ [e])) = lift holder (q (layer xs)) (q (record e)) := by
  rw [split_layer,h,one]

theorem preserve {q : Table → Option Adjustment} (h : projects q) (xs : List Event)
    (e : Event) (miss : q (record e) = none) : q (layer (xs ++ [e])) = q (layer xs) := by
  rw [append h,miss,right_none]

end XRPL.SandboxRecord
