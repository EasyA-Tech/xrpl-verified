import OracleBytes
import OracleVectors

/-! The validity and zero-ID observations here are synthetic. -/
namespace XRPL.OracleExample

open OracleBytes OracleLedger OracleCounters OracleStore OracleHistory
open AmendmentTable OracleVectors

def start : World := ⟨fun _ => none, fun _ => none, fun _ => {owner := 0}⟩
def scope : Scope := ⟨fun a => if a = owner then [759] else [], by intro a; by_cases g : a = owner <;> simp [g]⟩
def rules : Activation.Rules :=
  ⟨[featurePriceOracle.id,fixIncludeKeyletFields.id],[]⟩
def ctx : Context :=
  ⟨rules,⟨{},0,false,0,false,false,false⟩,.valid,753315200,⟨100,10⟩,
    some 120,some 7,true,true,true⟩
def info (n : Nat) (keep := true) : Info :=
  ⟨{ctx with keep},⟨0,90000+n,n⟩,fun _ _ _ => .valid,fun _ => false⟩
def pair (n : Nat) : OracleSeries.Entry := ⟨0,n,some (100+n),some 2⟩
def add (n tm : Nat) (ds : List OracleSeries.Entry) : Input :=
  .set ⟨{auth with seq := n},⟨owner,759,tm,some [70],none,some [65],ds⟩⟩
def drop (n : Nat) : Input := .delete ⟨{auth with seq := n},owner,759⟩
def first := add 1 1700000000 [pair 2,pair 3,pair 4,pair 5,pair 6]
def expand := add 2 1700000010 [pair 1]
def stale := add 3 1700000010 [pair 1]
def reset := add 6 1699999990 [pair 3]
def one := event (info 1) first
def two := event (info 2) expand
def three := event (info 3) stale
def four := event (info 4 false) (drop 4)
def five := event (info 5) (drop 5)
def six := event (info 6) reset
def key : Slot := (owner,759)
def trace := [(first, info 1), (expand, info 2), (stale, info 3), (drop 4, info 4 false),
  (drop 5, info 5), (reset, info 6)]
def raw := trace.map (fun y => (y.1.encoding,y.2))
def created := step start one
def grown := step created two
def deleted := step grown five
def recreated := step deleted six

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem created_ok : Kept start one ∧ change start one = 1 := by decide

def batch := [pair 2,pair 3,pair 4,pair 5,pair 6]
def x := show OracleCheck.Packet from
  ⟨owner,759,1700000010,some [70],none,some [65],[pair 1]⟩
def initRow : OracleCheck.Row := ⟨owner,some 759,1700000000,[70],none,[65],batch,7⟩
def cleared := pair 1 :: batch.map OracleSeries.clear
def afterRow : OracleCheck.Row := {initRow with time := 1700000010, data := cleared}

theorem sorted : OracleSeries.update batch [pair 1] = cleared := by
  apply List.Perm.eq_of_sorted (fun _ _ _ _ h k => by omega)
    (OracleSeries.update_order _ _) (show OracleSeries.Ordered cleared by
      unfold OracleSeries.Ordered; decide)
  exact OracleSeries.sort_perm cleared

theorem kept_two : Kept created two := by
  refine ⟨rfl,rfl,trial_iff.mpr ⟨by decide,?_⟩⟩
  change (OracleExec.set x (some initRow) (env created two)).code = 0
  exact OracleExec.set_iff.mpr ⟨rfl, by decide, by decide, OracleApply.change_iff.mpr (.inr rfl)⟩

theorem new_state :
    (attempt created two) = ⟨0,some afterRow,1⟩ := by
  rw [(specialized kept_two).2]
  change OracleExec.set x (some initRow) (env created two) = _
  have ok : (OracleExec.set x (some initRow) (env created two)).code = 0 :=
    (specialized kept_two).1
  rw [OracleExec.set_changed ok]
  simp only [OracleApply.changed,OracleApply.adjustment,x,initRow,sorted]
  rfl

theorem grew : Kept created two ∧ change created two = 1 := by
  exact ⟨kept_two, by rw [change, if_pos kept_two, new_state]⟩

def fixed : World :=
  ⟨fun k => if k = key then some afterRow else none, fun k => if k = key then some 7 else none,
    fun a => if a = owner then {owner := 2} else {owner := 0}⟩

theorem grown_fixed : grown = fixed := by
  unfold grown step fixed
  rw [row, if_pos kept_two, new_state, grew.2]
  change World.mk (fun k => if k = key then some afterRow else created.rows k)
      (fun k => if k = key then page created two else created.pages k)
      (fun a => if a = owner then (created.counts a).move 1 else created.counts a) = _
  congr 1
  · funext k
    by_cases h : k = key
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact (frame (e := one) (s := start) h).1
  · funext k
    by_cases h : k = key
    · rw [if_pos h, if_pos h, page, if_pos kept_two]
      rfl
    · rw [if_neg h, if_neg h]
      exact (frame (e := one) (s := start) h).2
  · funext a
    by_cases h : a = owner
    · rw [if_pos h, if_pos h, h]
      rfl
    · rw [if_neg h, if_neg h]
      exact count_frame (e := one) (s := start) h

theorem same_time : (attempt grown three).code = 188 := by rw [grown_fixed]; decide
theorem outer_rollback : (attempt grown four).code = 0 ∧ ¬Kept grown four := by
  rw [grown_fixed]; decide
theorem removed : Kept grown five ∧ change grown five = -2 := by rw [grown_fixed]; decide
theorem reset_ok : Kept deleted six ∧ change deleted six = 1 := by
  rw [deleted, grown_fixed]; decide

theorem final_state : finish start (events trace) = recreated := by
  have staleFail : ¬Kept grown three := fun h => by
    have eq := h.2.2
    rw [same_time] at eq
    contradiction
  change step (step (step (step grown three) four) five) six = _
  rw [discarded staleFail, discarded outer_rollback.2]
  rfl

theorem outcome :
    ((finish start (events trace)).counts owner).owner = 1 ∧
    ((finish start (events trace)).rows key).map OracleCheck.Row.time = some 1699999990 ∧
    (grown.rows key).map OracleCheck.Row.time = some 1700000010 ∧
    (grown.counts owner).owner = 2 ∧ deleted.rows key = none := by
  rw [final_state, recreated, deleted, grown_fixed]; decide

theorem packets : parse raw = some trace := by
  apply parse_iff.mpr
  refine ⟨?_, rfl⟩
  simp only [trace,List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true]
  simp only [first,expand,stale,reset,drop,add,Input.valid]
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem ready : ∀ y ∈ trace, Ready scope y := by
  simp only [trace,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  simp [Ready,Covered,scope,info,ctx,OracleWidths.Meta.Valid,slot,index,event,Input.op,first,expand,
    stale,drop,reset,add]

theorem initial : Coherent start ∧ Room scope start := by
  refine ⟨fun _ => ⟨OracleRow.none_ok,rfl⟩,?_⟩
  intro a
  by_cases g : a = owner <;>
    simp [scope, g, start, other, total, OracleExec.units, OracleReserve.Counts.Valid,Arithmetic.max32]

theorem separated (h : SHAMap.Hash) : Separate h (ScopeOf scope) := by
  have only : ∀ k, ScopeOf scope k → k = key := by
    rintro ⟨a,d⟩ mem
    by_cases g : a = owner <;> simp [ScopeOf, scope, g, key] at *
    exact mem
  exact fun i j hi hj _ => (only i hi).trans (only j hj).symm

theorem example_run (h : SHAMap.Hash) :
    Final scope h start .empty trace :=
  (combined initial.1 initial.2 (empty _ _ _ (fun _ => rfl)) (separated h) packets ready).2

end XRPL.OracleExample
