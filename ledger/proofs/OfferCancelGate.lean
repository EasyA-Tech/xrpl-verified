import OfferCancel
import DelegateGrant

/-! Dispatch, delegation and the local cancellation result. -/
namespace XRPL.OfferCancelGate
open OfferCancel
open GateDispatch (Request Calls context)
open CommonFlight (Validity preflight1 preflightUniversal preflight2)
open Activation (Rules)
open DelegateGrant (Table allows)

def request (q : Request) (x : Packet) : Request :=
  {q with tx := {q.tx with kind := 8,src := x.account}}

def calls (v : Validity) (x : Packet) : Calls :=
  ⟨true,0x3fffffff,true,false,v,flight x,0,false⟩

def run (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  GateDispatch.check r (request q x) (calls v x)

def Common (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  let tx := (request q x).tx
  let ctx := context r (request q x) (calls v x)
  (q.proposal = true → q.dry = true) ∧
    preflight1 ctx tx = 0 ∧ preflightUniversal ctx tx = 0 ∧ preflight2 ctx tx = 0

def check (t : Table) (r : Rules) (q : Request) (v : Validity) (x : Packet) :=
  DelegateGrant.check t r (request q x) (calls v x)

def evaluate (t : Table) (r : Rules) (q : Request) (v : Validity)
    (x : Packet) (sequence : Option Nat) (existsNow : Bool)
    (old : Option Row) (bits : List Bool) : Result :=
  if check t r q v x = 0 then execute x sequence existsNow old bits
  else fail old (check t r q v x)

variable {t : Table} {r : Rules} {q : Request} {v : Validity} {x : Packet}
  {sequence : Option Nat} {old : Option Row} {existsNow : Bool} {bits : List Bool}

theorem declarations : Activation.gate 8 = some 0 ∧ Activation.change 8 = false ∧
    8 ∈ DelegateRegistry.full ∧ DelegateRegistry.hasGranular 8 = false ∧
    8 ∉ CommonFlight.reserveKinds := by decide

theorem run_iff : run r q v x = 0 ↔ Common r q v x ∧ 0 < x.offerSequence := by
  rw [run,GateDispatch.check_iff,GateDispatch.generic,CommonFlight.invoke_iff]
  simp only [request,calls,Common,context,declarations.2.1,
    Activation.ungated declarations.1,flight_iff,Bool.false_eq_true,false_and,false_or,
    true_and,and_true,and_assoc,and_left_comm,and_comm]

theorem flags (ok : run r q v x = 0) :
    q.tx.flags &&& 0x3fffffff = 0 ∧
      ∀ w, q.tx.sponsorFlags = some w → w &&& 2 = 0 := by
  have one := (run_iff.mp ok).1.2.1
  obtain ⟨_,pre,_,_,_,_,_,_,sponsor,_⟩ := (CommonFlight.preflight1_iff ..).mp one
  have mask := (CommonFlight.first_iff _).mp pre _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  change (if q.tx.flags &&& 0x3fffffff != 0 then (-276 : Int) else 0) = 0 at mask
  refine ⟨by simpa using mask,?_⟩
  intro w eq
  rcases sponsor with ⟨_,absent,_⟩ | ⟨_,f,_,word,_,_,valid,_⟩
  · exact (Option.noConfusion (absent.symm.trans eq))
  have same : f = w := Option.some.inj (word.symm.trans eq)
  subst f
  exact Decidable.not_not.mp (fun bad => declarations.2.2.2.2 (valid bad))

theorem check_iff : check t r q v x = 0 ↔
    Common r q v x ∧ 0 < x.offerSequence ∧ allows t x.account q.tx.delegate 8 := by
  have only : DelegateRegistry.hasGranular (request q x).tx.kind = false :=
    declarations.2.2.2.1
  rw [check,DelegateGrant.check_iff only]
  change run r q v x = 0 ∧ _ ↔ _
  rw [run_iff,and_assoc]
  rfl

theorem delegated {d : Nat} (sent : q.tx.delegate = some d) (pass : check t r q v x = 0) :
    Activation.Active r AmendmentTable.featurePermissionDelegationV1_1.id ∧
    d ≠ x.account ∧ ∃ row, t x.account d = some row ∧ 9 ∈ row.permissions :=
  DelegateGrant.delegated (q := request q x) (c := calls v x)
    declarations.2.2.2.1 declarations.2.1 sent pass

theorem evaluate_iff : (evaluate t r q v x sequence existsNow old bits).code = 0 ↔
    check t r q v x = 0 ∧ (execute x sequence existsNow old bits).code = 0 := by
  by_cases h : check t r q v x = 0 <;> simp [evaluate,h,fail]

theorem all_iff : (evaluate t r q v x sequence existsNow old bits).code = 0 ↔
    Common r q v x ∧ allows t x.account q.tx.delegate 8 ∧
      0 < x.offerSequence ∧ (∃ n, sequence = some n ∧ x.offerSequence < n) ∧
        existsNow = true ∧ Removable old bits := by
  simp only [evaluate_iff,check_iff,execute_iff,and_comm,and_assoc,and_left_comm,and_self,
    and_self_left]

theorem effect : Effect old (evaluate t r q v x sequence existsNow old bits) := by
  unfold evaluate
  split
  · exact OfferCancel.effect
  next err => simp [Effect,fail,err]

theorem held {d : Nat} (sent : q.tx.delegate = some d)
    (pass : (evaluate t r q v x sequence existsNow (some a) bits).code = 0)
    (keyed : AtKey (key x) (some a)) :
    a.account = x.account ∧ a.sequence = x.offerSequence ∧ d ≠ a.account ∧
    (∃ row, t a.account d = some row ∧ 9 ∈ row.permissions) ∧
    (evaluate t r q v x sequence existsNow (some a) bits).attempts = refs a := by
  have pair := keyed a rfl
  have owner : a.account = x.account := congrArg Prod.fst pair
  have number : a.sequence = x.offerSequence := congrArg Prod.snd pair
  obtain ⟨_,other,h⟩ := delegated sent (evaluate_iff.mp pass).1
  exact ⟨owner,number,by rwa [owner],by rwa [owner],(effect.2 pass).2.1⟩

end XRPL.OfferCancelGate
