import MPTCombined

/-! Synthetic typed observations. The concrete interest here is a
    nontrivial confidential conversion and ordinary issuance paths. -/
namespace XRPL.JointMPTCases
open Activation (Rules)
open AmendmentTable
open MPTFacts
open MPTIndex (Issue)
open MPTCombined (Journal Sound Applied)
open JointMPT (confidential)
open InvariantMPTBalance (Word)
open SHAMap (Key)

def current : Rules :=
  ⟨[],[fixCleanup3_2_0.id,fixCleanup3_4_0.id,fixCleanup3_5_0.id,featureLendingProtocol.id]⟩
def oldRules : Rules := ⟨[],[]⟩
def v2 : Rules := ⟨[],[featureMPTokensV2.id]⟩
def issueSide : InvariantMPTBalance.Side := {sequence := 1, issuer := 17, outstanding := 20}
def j : Issue := InvariantMPTBalance.makeID issueSide
def issueKey : Key := SHAHalf.hash (MPTIndex.issueInput j)
def holderKey (a : FreezeLines.ID) := MPTIndex.index SHAHalf.hash j a

def issuance (prior terminal : Side) : Row :=
  (issueKey,⟨⟨some .other,.other,false⟩,{oldOther := 126,newOther := 126}⟩,
    ⟨{side := issueSide},{side := issueSide},false⟩,{previous := prior,terminal := terminal})

def issued (ref : Option (BitVec 256) := none) : Row :=
  (issueKey,⟨⟨none,.other,false⟩,{newOther := 126}⟩,
    {new := {side := {issueSide with outstanding := 0}}},{terminal := {reference := ref}})

def token (account : FreezeLines.ID) (n : Word) : TokenProjection.Image :=
  {side := {issuanceID := j,amount := n},holder := account}

def added (account : FreezeLines.ID) : Row :=
  (holderKey account,⟨⟨none,.other,false⟩,{newOther := 127}⟩,
    {new := token account 0},{})

def holder (a : FreezeLines.ID) (x y : Word) (u v : Cipher) (gone : Bool := false) : Row :=
  (holderKey a,⟨⟨some .other,.other,gone⟩,{oldOther := 127,newOther := 127}⟩,
    ⟨token a x,token a y,false⟩,{previous := {cipher := u},terminal := {cipher := v}})

def issuedCOA (n : Word) (permission : Bool := true) : Row :=
  let flags := if permission then 128 else 0
  issuance {flags := flags} {flags := flags,coa := some n}

def cipher : Cipher :=
  {inbox := some [1],spending := some [2],issuer := some [3],version := some 1}

def conversion : List Row := [holder 2 20 14 {} cipher,issuedCOA 6]

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem convert :
    JointMPT.issue current 85 0 {} conversion = true ∧
    confidential current 85 0 {} conversion = true ∧
    MPTSecretScan.net j .publicValue (MPTSecretScan.items conversion) = -6 ∧
    MPTSecretScan.net j .confidentialValue (MPTSecretScan.items conversion) = 6 ∧
    MPTSecretScan.net j .outstanding (MPTSecretScan.items conversion) = 0 := by decide

theorem guards :
    confidential current 85 0 {} [holder 2 20 14 {} cipher,issuedCOA 5] = false ∧
    confidential current 85 0 {} [holder 2 20 14 {} cipher,issuedCOA 6 false] = false ∧
    confidential current 85 0 {} [holder 2 20 14 {} {cipher with inbox := none},issuedCOA 6] =
      false ∧
    confidential current 85 147 {} [holder 2 20 14 {} cipher,issuedCOA 5] = true := by decide

def loaded : Env := {lookup := fun _ => some {flags := 128,coa := some 4}}

theorem version :
    confidential current 88 0 loaded [holder 2 14 14 cipher {cipher with spending := some [9]}] =
      false ∧
    confidential current 88 0 loaded [holder 2 14 14 cipher
      {cipher with spending := some [9],version := some 3}] = true ∧
    confidential current 88 0 {} [holder 2 14 14 cipher {cipher with spending := some [9]}] =
      true := by decide

theorem erase :
    JointMPT.issue current 0 0 {} [holder 2 6 6 {} {} true] = false ∧
    confidential oldRules 0 0 loaded [holder 2 6 0 {} {} true] = false ∧
    confidential current 0 0 loaded [holder 2 6 0 {} {} true] = true ∧
    confidential current 0 0 loaded [holder 2 0 0 cipher cipher true,
      holder 3 0 0 {} {} true] = false := by decide

theorem creation :
    JointMPT.issue current 54 0 {} [issued] = true ∧
    JointMPT.issue current 54 0 {} [issued (some 1)] = false ∧
    JointMPT.issue current 65 0 {} [issued (some 1)] = true ∧
    JointMPT.issue current 54 169 {} [issued] = false ∧
    JointMPT.issue v2 54 169 {} [issued] = true ∧
    JointMPT.issue current 57 0 {} [added 17] = false ∧
    JointMPT.issue current 57 0 {} [added 18] = true ∧
    JointMPT.issue current 57 0 {holder := true} [added 18] = false := by decide

theorem flags :
    JointMPT.issue current 0 0 {} [issuance {flags := 3} {flags := 2}] = true ∧
    JointMPT.issue current 0 0 {} [issuance {flags := 3} {flags := 1}] = false ∧
    JointMPT.issue current 0 0 {} [issuance {reference := some 2} {reference := some 3}] =
      false := by decide

theorem branch :
    JointMPT.issue current 2 0 {} [issued] = false ∧
    JointMPT.issue oldRules 2 0 {} [issued] = true ∧
    JointMPT.issue current 17 0 {} [added 3,added 4] = false ∧
    JointMPT.issue current 35 0 {} [added 3,added 4] = true ∧
    JointMPT.issue current 80 0 {} [added 3,added 4] = true ∧
    JointMPT.issue current 68 0 {} [added 3,added 4] = false ∧
    JointMPT.issue v2 37 0 {holder := true} [added 3] = false ∧
    JointMPT.issue v2 31 0 {holder := true} [added 3] = true := by decide

def frame : MPTCombined.State := ⟨⟨fun _ => 0,fun _ => 0⟩,fun _ => 0⟩
def exampleJournal : Journal := ⟨current,85,0,{},conversion,frame⟩

theorem observed : MPTCombined.Covers {} conversion := by
  intro k mem
  have eq : (MPTSecretScan.items conversion).map MPTSecretScan.id = [j,j,j,j] := rfl
  rw [eq] at mem
  have same : k = j := by simpa using mem
  subst k
  exact ⟨{flags := 128,coa := some 6},by decide⟩

theorem no_locks (k : Issue) : MPTRows.lockChange k (MPTSecretScan.items conversion) = 0 := by
  simp [MPTRows.lockChange,MPTRows.locks,MPTRows.locked,MPTSecretScan.items,conversion,
    MPTSecretScan.expand,MPTSecretScan.phases,MPTSecretScan.active,oldToken,newToken,
    oldIssue,newIssue,MPTRows.core,prior,post,publicData,MPTSecretScan.debit,issuance,
    issuedCOA,holder,token,issueSide,InvariantCleanup.source,InvariantCleanup.target,
    InvariantCleanup.tag]

theorem unique : MPTConservation.Unique (MPTRows.observations conversion) := by
  intro k t
  let h := (token 2 20).side
  let h' := (token 2 14).side
  have eq : MPTRows.observations conversion =
      [⟨j,false,false,h⟩,⟨j,true,false,h'⟩,⟨j,false,true,issueSide⟩,
       ⟨j,true,true,issueSide⟩] := rfl
  cases t <;> by_cases hit : j = k <;> simp [MPTConservation.writes,eq,
    InvariantMPTBalance.assignment,hit]

theorem admitted : Applied exampleJournal := by
  have cover : MPTCombined.Path current 85 0 {} conversion :=
    .confidential (by decide) rfl observed no_locks (by
      have a : (MPTRows.observations conversion).all InvariantMPTBalance.valid = true := by decide
      exact fun i m => (InvariantMPTBalance.valid_iff i).mp ((List.all_eq_true.mp a) i m))
  have bounded : MPTCombined.FitsCOA (MPTSecretScan.items exampleJournal.entries) := by
    have a : (MPTSecretScan.items exampleJournal.entries).all (fun i =>
        decide ((MPTSecretScan.field i .confidentialValue).toNat ≤ InvariantMPTBalance.cap)) =
          true := by decide
    exact fun i m => of_decide_eq_true ((List.all_eq_true.mp a) i m)
  refine ⟨by decide,by decide,convert.1,convert.2.1,by decide,cover,
    unique,⟨fun _ => by exact Int.le_refl _,fun _ _ => rfl⟩,fun _ => Int.le_refl _,
    bounded,?_,?_,?_⟩ <;>
    simp [exampleJournal,conversion,holder,issuedCOA,issuance,deleted]

theorem initial (k : Issue) :
    let s := MPTCombined.before exampleJournal
    s.values.holders k = (if j = k then 20 else 0) ∧
    s.values.outstanding k = (if j = k then 20 else 0) ∧ s.confidential k = 0 := by
  have pub : MPTConservation.live (conversion.map balance) = MPTRows.observations conversion := rfl
  have eq : MPTRows.observations conversion =
      [⟨j,false,false,(token 2 20).side⟩,⟨j,true,false,(token 2 14).side⟩,
       ⟨j,false,true,issueSide⟩,⟨j,true,true,issueSide⟩] := rfl
  have bounds : MPTCombined.FitsCOA (MPTSecretScan.items conversion) := admitted.coaFits
  have coa : MPTCombined.coa k true ((MPTSecretScan.items conversion).filter MPTCombined.visible)
      = 0 := by
    rw [show MPTCombined.coa k true ((MPTSecretScan.items conversion).filter MPTCombined.visible) =
          MPTCombined.coa k true (MPTSecretScan.items conversion) from
        MPTCombined.visible_coa admitted k true,← MPTCombined.coa_exact bounds]
    by_cases h : k = j
    · subst k; decide
    · have miss : k ∉ (MPTSecretScan.items conversion).map MPTSecretScan.id := by
        rw [show (MPTSecretScan.items conversion).map MPTSecretScan.id = [j,j,j,j] from rfl]
        simp [h]
      have sum_zero (xs : List Int) (z : ∀ y ∈ xs, y = 0) : xs.sum = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.forall_mem_cons] at z
          rw [List.sum_cons,z.1,ih z.2,Int.add_zero]
      apply sum_zero
      intro y mem
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp mem
      have no : MPTSecretScan.id i ≠ k := fun yes => miss (List.mem_map.mpr ⟨i,m,yes⟩)
      simp [MPTSecretArithmetic.weight,no]
  simp only [MPTCombined.before,MPTCombined.state,exampleJournal,MPTConservation.combined,frame,
    pub,eq,Bool.not_false,coa,Int.zero_add]
  by_cases hit : j = k <;>
    simp [InvariantMPTBalance.total,MPTConservation.supply,MPTConservation.writes,
      InvariantMPTBalance.assignment,InvariantMPTBalance.contribution,InvariantMPTBalance.amount,
      token,issueSide,hit]

theorem sound : Sound (MPTCombined.before exampleJournal) := by
  constructor
  · intro k
    obtain ⟨a,b,_⟩ := initial k
    rw [a,b]
    split <;> decide
  · intro k
    obtain ⟨a,b,c⟩ := initial k
    unfold MPTCombined.residual MPTConservation.gap
    rw [a,b,c]; simp

theorem full :
    Sound (MPTCombined.after exampleJournal) ∧ MPTCombined.Finite exampleJournal ∧
    ∀ k, MPTCombined.residual (MPTCombined.after exampleJournal) k = 0 := by
  refine ⟨MPTCombined.preserves admitted sound,MPTCombined.checked admitted sound,fun k => ?_⟩
  rw [MPTCombined.conserved admitted]
  obtain ⟨a,b,c⟩ := initial k
  unfold MPTCombined.residual MPTConservation.gap
  rw [a,b,c]; simp

end XRPL.JointMPTCases
