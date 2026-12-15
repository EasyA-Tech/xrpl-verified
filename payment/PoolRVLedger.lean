import PoolRVBounds
import PoolPostSeries

namespace XRPL.PoolRVLedger
open PoolRV PoolRVBounds PoolPostWords PoolPostRows PoolPostSeries
open MptEndpoint (ceiling)

def Verified (r v : Rows) (x y : Nat) : Prop :=
  ok subFits subValue r.payer.row.balance x v.payer.row.balance ∧
  ok addFits addValue r.pool.row.balance x v.pool.row.balance ∧
  ok subFits subValue (reserves r).b y (reserves v).b ∧
  ok addFits addValue r.receiver y v.receiver ∧
  ok subFits subValue r.tokens.outstanding y (r.tokens.outstanding-y) ∧
  ok addFits addValue (r.tokens.outstanding-y) y v.tokens.outstanding

theorem payment {r v : Rows} {x y : Nat} (h : Bounded r) (eq : Exact r v x y) :
    Verified r v x y := by
  obtain ⟨_,_,pool,receiver,bound⟩ := amounts h eq
  obtain ⟨debit,credit,give,take,out,_⟩ := eq
  unfold Bounded at h
  have size : nativeLimit ≤ ceiling := by decide
  exact ⟨checked_sub debit (by omega),checked_add credit.symm (by omega),
    checked_sub give (by omega),checked_add take.symm receiver,
    checked_sub (Nat.sub_add_cancel bound) (by omega),
    checked_add ((Nat.sub_add_cancel bound).trans out.symm) (by omega)⟩

def All (r : Rows) : List Payment → Prop
  | [] => True
  | p :: ps => Verified r (step p r) (amount p r).pay (amount p r).get ∧ All (step p r) ps

theorem every (ps : List Payment) {r : Rows} (h : Bounded r)
    (l : PoolSwapSequence.live (reserves r)) : All r ps := by
  induction ps generalizing r with
  | nil => exact True.intro
  | cons p ps ih =>
    have ⟨e,live,_,_⟩ := one p l
    exact ⟨payment h e,ih (preserve h (PoolPostRows.conserved e)) live⟩

theorem aggregate (ps : List Payment) {r : Rows} (h : Bounded r)
    (l : PoolSwapSequence.live (reserves r)) :
    Verified r (finish r ps) (net r ps).pay (net r ps).get :=
  payment h (series ps h l).1

end XRPL.PoolRVLedger
