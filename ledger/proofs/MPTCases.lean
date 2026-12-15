import MPTPolicy
import SHAHalf

/-! Synthetic callback examples. They test only the public MPT invariant. -/
namespace XRPL.MPTCases
open InvariantMPTBalance
open MPTArithmetic (finite)
open MPTConservation (preimage)
open SHAMap (Hash Key)
open Activation (Rules)
open AmendmentTable (fixCleanup3_4_0 featureMPTokensV2)

def active : Rules := ⟨[],[fixCleanup3_4_0.id]⟩
def v2 : Rules := ⟨[featureMPTokensV2.id],[]⟩
def token : Side := {sequence := 1, issuer := 17}
def id : ID := makeID token

def issue (h : Hash) (out limit : Word) : Row :=
  (h (preimage id),⟨⟨some .other,.other,false⟩,{oldOther := 126,newOther := 126}⟩,
    ⟨{token with outstanding := 20},{token with outstanding := out,maximum := some limit}⟩)

def holder (h : Hash) (account : Nat) (a b locked : Word) (erase : Bool := false) : Row :=
  (h ([0,0x74] ++ List.ofFn (h (preimage id)) ++ (RootCodec.word 20 account).toList),
    ⟨⟨some .other,.other,erase⟩,{oldOther := 127,newOther := 127}⟩,
    ⟨{issuanceID := id,amount := a},{issuanceID := id,amount := b,locked := some locked}⟩)

def mint (h : Hash) (out limit : Word) :=
  [issue h out limit,holder h 1 20 11 3,holder h 2 0 10 0]

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

def h : Hash := SHAHalf.hash

theorem funded :
    check active 0 0 (mint h 24 24) = true ∧
    finite active 0 0 (mint h 24 24) = some true ∧
    net id (items (mint h 24 24)) = 4 ∧
    MPTConservation.Erased (mint h 24 24) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  simp [MPTConservation.Erased,mint,issue,holder]

theorem guards :
    check active 0 0 (mint h 24 23) = false ∧
    check active 0 0 (mint h 23 24) = false ∧
    check active 0 147 (mint h 24 24) = false ∧
    check v2 0 147 (mint h 24 24) = true ∧
    check v2 0 0 (mint h 23 24) = false ∧
    check ⟨[],[]⟩ 0 0 (mint h 23 24) = true ∧
    check active 88 0 (mint h 23 24) = true := by
  decide

theorem lock_and_erase :
    check active 0 0 [holder h 1 20 15 5] = true ∧
    check active 0 0 [holder h 1 20 15 4] = false ∧
    check active 0 0 [holder h 1 20 0 0 true,holder h 2 0 20 0] = true ∧
    check active 0 0 [holder h 1 20 0 0 true] = false := by
  decide

theorem near_cap :
    finite active 0 0 [holder h 1 top (top-1) 1] = some true ∧
    finite active 0 0 [holder h 1 top top 1] = some false ∧
    finite active 0 0 [holder h 1 (top+1) 0 0] = some false := by
  decide

end XRPL.MPTCases
