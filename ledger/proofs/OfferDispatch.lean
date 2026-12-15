import OfferAdmission
import DelegateGrant

/-! OfferCreate common dispatch, extra features and delegation. -/
namespace XRPL.OfferDispatch
open OfferCreate
open GateDispatch (Calls Request context check)
open Activation (Rules Active enabled)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)
open AmendmentTable (featurePermissionedDEX fixCleanup3_2_0 featurePermissionDelegationV1_1)

def inspect (a : Amount) : CommonFlight.Amount :=
  if a.asset.native then
    .xrp (if a.negative then -Int.ofNat a.mantissa else Int.ofNat a.mantissa)
  else if a.asset.token then .mpt a.negative a.exponent a.mantissa else .other

def request (q : Request) (x : Packet) : Request :=
  {q with tx := {q.tx with
    kind := 7, src := x.account, flags := x.flags,
    inspected := (1,inspect x.pays) :: (1,inspect x.gets) :: q.tx.inspected}}

def calls (r : Rules) (v : Validity) (x : Packet) : Calls :=
  {extra := extra r x, mask := mask r, delegable := true,
   granular := false, validity := v, specific := flight r x, post := 0, threw := false}

def run (r : Rules) (q : Request) (v : Validity) (x : Packet) : Int :=
  check r (request q x) (calls r v x)

def common (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  context r (request q x) (calls r v x)

def Common (r : Rules) (q : Request) (v : Validity) (x : Packet) : Prop :=
  (q.proposal = true → q.dry = true) ∧
  preflight1 (common r q v x) (request q x).tx = 0 ∧
  preflightUniversal (common r q v x) (request q x).tx = 0 ∧
  preflight2 (common r q v x) (request q x).tx = 0

def permission (t : DelegateGrant.Table) (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  DelegateGrant.check t r (request q x) (calls r v x)

variable {x : Packet} {r : Rules} {q : Request} {v : Validity}
    {t : DelegateGrant.Table} {a : Nat}

theorem gate (r : Rules) : Activation.typeGate r 7 = some true :=
  Activation.ungated (by decide) r

theorem settings (r : Rules) : DelegateRegistry.delegable r 8 = true ∧
    DelegateRegistry.hasGranular 7 = false ∧ Activation.change 7 = false :=
  ⟨(DelegateRegistry.whole_iff (k := 7) (by decide)).mpr ⟨by decide,gate r⟩,by decide⟩

theorem run_iff : run r q v x = 0 ↔
    extra r x = true ∧ flight r x = 0 ∧ Common r q v x := by
  rw [run,GateDispatch.check_iff]
  rw [GateDispatch.generic,CommonFlight.invoke_iff]
  constructor
  · rintro ⟨proposal,_,sys | ⟨_,_,feature,_,_,one,universal,specific,two,_⟩⟩
    · exact (Bool.false_ne_true sys.1).elim
    · exact ⟨feature,specific,proposal,one,universal,two⟩
  · rintro ⟨feature,specific,proposal,one,universal,two⟩
    exact ⟨proposal,rfl,.inr ⟨rfl,gate r,feature,rfl,feature,one,universal,specific,two,rfl⟩⟩

theorem ordered : run r q v x =
    CommonFlight.first [if q.proposal && !q.dry then -193 else 0,
      if extra r x then 0 else -273,
      preflight1 (common r q v x) (request q x).tx,
      preflightUniversal (common r q v x) (request q x).tx,flight r x,
      preflight2 (common r q v x) (request q x).tx] := by
  cases features : extra r x <;>
    by_cases bad : (q.proposal && !q.dry) = true <;>
      simp only [run,check,Activation.dispatch,request,calls,gate,features,
        (settings r).2.2,bad,GateDispatch.generic,CommonFlight.invoke,CommonFlight.stages,
        CommonFlight.first,common,context,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true]
  all_goals simp

theorem flags (pass : run r q v x = 0) :
    x.flags &&& mask r = 0 ∧ CommonFlight.inner x.flags = q.parent := by
  have h := (CommonFlight.preflight1_iff _ _).mp (run_iff.mp pass).2.2.2.1
  exact ⟨((CommonFlight.zero_iff _ _ _ _ _ _).mp h.2.1).2.2.2,h.2.2.2.2.2.2.2.1⟩

theorem checked (pass : run r q v x = 0) (active : Active r fixCleanup3_2_0.id)
    (b : Amount) (side : b = x.pays ∨ b = x.gets) : CommonFlight.amountOK (inspect b) = true := by
  have h := (CommonFlight.universal_iff _ _).mp (run_iff.mp pass).2.2.2.2.1
  exact (h (Activation.enabled_iff.mpr active) (1,inspect b)
    (by rcases side with rfl|rfl <;> simp [request])).2

theorem tokens (pass : run r q v x = 0) (active : Active r fixCleanup3_2_0.id)
    (b : Amount) (side : b = x.pays ∨ b = x.gets) (mpt : b.asset.token = true) :
    b.negative = false ∧ b.exponent = 0 ∧ b.mantissa < 2^63 := by
  have h := (CommonFlight.amount_iff _).mp (checked pass active b side)
  cases e : b.asset <;> simp [inspect,e,Asset.native,Asset.token] at mpt h
  exact h

theorem permission_iff : permission t r q v x = 0 ↔
    run r q v x = 0 ∧ DelegateGrant.allows t x.account q.tx.delegate 7 :=
  DelegateGrant.check_iff (settings r).2.1

theorem delegated (who : q.tx.delegate = some a) (ok : permission t r q v x = 0) :
    Active r featurePermissionDelegationV1_1.id ∧ a ≠ x.account ∧
    ∃ row, t x.account a = some row ∧ 8 ∈ row.permissions :=
  DelegateGrant.delegated (q := request q x) (c := calls r v x) (r := r)
    (settings r).2.1 (settings r).2.2 who ok


end XRPL.OfferDispatch
