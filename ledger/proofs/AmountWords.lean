import AmountWalk
import FieldTerms

/-! Compose one-call machine formulas through every node of a decoded tree. -/
namespace XRPL.AmountWords
open AmountWalk (Tree root amount next invalid bad Row collect)
open CommonFlight (Amount amountOK)
open Nested (Node)
open Template (Field)
open FieldTerms (amount_scalar amount_node)

structure Args where
  native : Bool
  mpt : Bool
  neg : Bool
  scale : BitVec 32
  value : BitVec 64

/-- The out-of-domain sentinel is above both tested maxima. -/
def narrow (n : Nat) : BitVec 64 := if n < 2^64 then BitVec.ofNat 64 n else -1

def args : Amount → Args
  | .xrp n => ⟨true,false,decide (n < 0),0,narrow n.natAbs⟩
  | .mpt neg exponent n => ⟨false,true,neg,if exponent = 0 then 0 else 1,narrow n⟩
  | .other => ⟨false,false,false,0,0⟩

def legal (v : Args) := amount_scalar v.native v.mpt v.neg v.scale v.value == 1

theorem narrow_exact {n : Nat} (fit : n < 2^64) : (narrow n).toNat = n := by
  simp [narrow,fit,Nat.mod_eq_of_lt fit]

theorem limits (n : Nat) :
    ((100000000000000000#64).ult (narrow n) = false ↔ n ≤ 10^17) ∧
    ((9223372036854775807#64).ult (narrow n) = false ↔ n ≤ 2^63-1) := by
  by_cases h : n < 2^64
  · simp [BitVec.ult,narrow_exact h] <;> omega
  · simp [narrow,h,BitVec.ult] <;> omega

theorem scalar (a : Amount) : legal (args a) = amountOK a := by
  apply Bool.eq_iff_iff.mpr
  cases a with
  | other => decide
  | xrp n => simp [amountOK,legal,args,amount_scalar,(limits _).1]
  | mpt b e n =>
    by_cases h : e = 0 <;> simp [amountOK,legal,args,amount_scalar,(limits _).2,h]

def invoke (tag : BitVec 32) (depth : Nat) (v : Args) (children : Bool) :=
  amount_node tag (BitVec.ofNat 32 depth) v.native v.mpt v.neg v.scale v.value children == 1

theorem dispatch (tag : BitVec 32) (depth : Nat) (v : Args) (children : Bool)
    (limit : depth ≤ 11) :
    invoke tag depth v children =
      (decide (10 < depth) || (tag == 6 && !legal v) ||
        ((tag == 14 || tag == 15 || tag == 10001 || tag == 10002) && children)) := by
  have depthEq : BitVec.slt 10#32 (BitVec.ofNat 32 depth) = decide (10 < depth) := by
    apply Bool.eq_iff_iff.mpr
    have val : (BitVec.ofNat 32 depth).toInt = depth := by
      rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rw [BitVec.slt_iff_toInt_lt,val,decide_eq_true_eq]
    rw [show (10#32).toInt = 10 by decide]
    omega
  have flag (b : Bool) : ((if b then 1#64 else 0#64) == 1) = b := by cases b <;> decide
  simp only [invoke,amount_node,legal,amount_scalar,flag,depthEq]
  rfl

theorem congruent (v w : Args) (same : legal v = legal w)
    {d : Nat} (h : d ≤ 11) (k : BitVec 32) (children : Bool) :
    invoke k d v children = invoke k d w children := by
  rw [dispatch _ _ _ _ h,dispatch _ _ _ _ h,same]

def tag : Node → BitVec 32
  | .object .. => 14
  | .array .. => 15
  | .scalar f => if f.code / 65536 == 6 then 6 else 0

def visit (read : Field → Amount) (depth : Nat) (x : Node) : Bool :=
  let kids := if depth ≤ 10 then
    (next x).attach.any fun c => visit read (depth+1) c.val
    else false
  invoke (tag x) depth (args (amount read x)) kids
termination_by sizeOf x
decreasing_by exact AmountWalk.below c.property

theorem compose (read : Field → Amount) (d : Nat) (x : Node) (limit : d ≤ 11) :
    visit read d x = bad read d x := by
  rw [visit,bad,dispatch _ _ _ _ limit,scalar]
  by_cases h : d ≤ 10
  · have step : ((next x).attach.any fun c => visit read (d+1) c.val) =
        ((next x).attach.any fun c => bad read (d+1) c.val) := by
      congr 1
      funext c
      exact compose read (d+1) c.val (by omega)
    rw [if_pos h,step,if_neg (by omega)]
    cases x with
    | scalar f =>
      cases eq : f.code / 65536 == 6 <;>
        simp [tag,amount,next,eq,amountOK,Nat.not_lt.mpr h]
    | object | array => simp [tag,amount,amountOK,Nat.not_lt.mpr h]
  simp [h,Nat.lt_of_not_le h]
termination_by sizeOf x
decreasing_by exact AmountWalk.below c.property

def entry (t : Tree) := invoke 10002 0 (args .other)
  (t.fields.any (visit t.decode 1))

theorem object (t : Tree) (k : BitVec 32) (typed : k = 10001 ∨ k = 10002) :
    invoke k 0 (args .other) (t.fields.any (visit t.decode 1)) = invalid t := by
  have children : t.fields.any (visit t.decode 1) =
      (next (root t)).attach.any (fun c => bad t.decode 1 c.val) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,root,next,compose _ 1 _ (by decide)]
  rw [dispatch _ _ _ _ (by decide),children,invalid,bad]
  rcases typed with rfl|rfl <;> simp [root,amount,amountOK]

def check (r : Activation.Rules) (rows : List Row) :=
  !((collect rows).any entry) || !AmountWalk.enforce r

theorem equivalent (r : Activation.Rules) (rows : List Row) :
    check r rows = AmountWalk.check r rows := by
  rw [check,AmountWalk.check,show entry = invalid from funext fun t => object t _ (.inr rfl)]

theorem preflight (t : Tree) (tx : CommonFlight.Tx) (ctx : CommonFlight.Context) :
    CommonFlight.preflightUniversal ctx (AmountWalk.load tx t) =
    if ctx.cleanup32 && invoke 10001 0 (args .other) (t.fields.any (visit t.decode 1))
    then -298 else 0 := by
  rw [AmountWalk.preflight,object t _ (.inl rfl)]

end XRPL.AmountWords
