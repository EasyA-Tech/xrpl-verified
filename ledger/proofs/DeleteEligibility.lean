import DeleteDirectory
import Activation
import FlightKey
import CredentialPolicy
import AccountCreation

/-! AccountDelete preflight, read-only preclaim and separation from a
    recreated AccountRoot. The height tests use unsigned, 32-bit addition. -/
namespace XRPL.DeleteEligibility
open Activation (Rules enabled Active)
open AmendmentTable
open CommonFlight (first)
open CommonStages (ite_eq_iff)
open CredentialPolicy (Id IDs Row Shape Owned)

abbrev ID := BitVec 160
abbrev Word := BitVec 32
abbrev Directory := List DeleteDirectory.Entry

structure Tx where
  src : ID
  dst : ID
  flags : Word := 0
  tag : Option Word := none
  credentials : IDs := none

def fix34 (r : Rules) := enabled r fixCleanup3_4_0.id
def extra (r : Rules) (t : Tx) := t.credentials.isNone || enabled r featureCredentials.id

theorem activation (r : Rules) (t : Tx) :
    Activation.typeGate r 21 = some true ∧
    (extra r t = true ↔ (t.credentials.isSome = true → Active r featureCredentials.id)) ∧
    (fix34 r = true ↔ Active r fixCleanup3_4_0.id) := by
  refine ⟨Activation.ungated (by decide) r,?_,Activation.enabled_iff⟩
  cases h : t.credentials <;> simp [extra,h,Activation.enabled_iff]

def preflight (r : Rules) (t : Tx) : Int :=
  if t.src = t.dst then -279 else CredentialPolicy.fields (fix34 r) t.credentials

def WellFormed (r : Rules) (t : Tx) : Prop :=
  t.src ≠ t.dst ∧ ∀ ids, t.credentials = some ids → Shape (fix34 r) ids

theorem preflight_iff (r : Rules) (t : Tx) :
    preflight r t = 0 ↔ WellFormed r t := by
  cases h : t.credentials <;> simp [preflight,WellFormed,h,ite_eq_iff,
    CredentialPolicy.fields_iff,show CredentialPolicy.fields (fix34 r) none = 0 by rfl]

def flightContext (r : Rules) (t : Tx) (c : CommonFlight.Context) :=
  {c with mask := 0x3fffffff, txFeature := true, extraFeatures := extra r t
          permission := enabled r featurePermissionDelegationV1_1.id
          delegable := false, granular := false, sponsor := enabled r featureSponsor.id
          batch := enabled r featureBatchV1_1.id, cleanup32 := enabled r fixCleanup3_2_0.id
          cleanup35 := enabled r fixCleanup3_5_0.id, weak := FlightKey.weak}

def flightTx (t : Tx) (base : CommonFlight.Tx) :=
  {base with kind := 21, flags := t.flags.toNat, src := t.src.toNat}

def invoke (r : Rules) (t : Tx) (c : CommonFlight.Context) (base : CommonFlight.Tx) :=
  CommonFlight.invoke (flightContext r t c) (flightTx t base) (preflight r t)

theorem invoke_iff (r : Rules) (t : Tx) (c : CommonFlight.Context) (base : CommonFlight.Tx) :
    invoke r t c base = 0 ↔
    let ctx := flightContext r t c
    let tx := flightTx t base
    extra r t = true ∧ CommonFlight.preflight1 ctx tx = 0 ∧
    CommonFlight.preflightUniversal ctx tx = 0 ∧ WellFormed r t ∧ CommonFlight.preflight2 ctx tx = 0 := by
  simp [invoke,CommonFlight.invoke_iff,preflight_iff,flightContext]

theorem direct_only {r : Rules} {t : Tx} {c : CommonFlight.Context} {base : CommonFlight.Tx}
    (ok : invoke r t c base = 0) :
    base.delegate = none ∧ t.flags.toNat &&& 0x3fffffff = 0 ∧ t.src ≠ t.dst := by
  obtain ⟨_,one,_,wf,_⟩ := (invoke_iff ..).mp ok
  obtain ⟨d,z,_⟩ := (CommonFlight.preflight1_iff ..).mp one
  refine ⟨?_,((CommonFlight.zero_iff ..).mp z).2.2.2,wf.1⟩
  cases h : base.delegate
  · rfl
  · simp [CommonFlight.delegation_iff,flightContext,flightTx,h] at d

structure Counters where
  sequence : Word
  firstNFT : Option Word := none
  minted : Word := 0
  burned : Word := 0

def start (c : Counters) := c.firstNFT.getD 0

def age (c : Counters) (height : Word) : Int :=
  if c.sequence + 255 > height then 152
  else if start c + c.minted + 255 > height then 152 else 0

def Aged (c : Counters) (h : Word) :=
  (c.sequence.toNat + 255) % 2^32 ≤ h.toNat ∧
  ((start c).toNat + c.minted.toNat + 255) % 2^32 ≤ h.toNat

def NoWrap (c : Counters) :=
  c.sequence.toNat + 255 < 2^32 ∧ (start c).toNat + c.minted.toNat + 255 < 2^32

def threshold (c : Counters) : Nat :=
  max c.sequence.toNat ((start c).toNat + c.minted.toNat) + 255

theorem age_iff (c : Counters) (h : Word) : age c h = 0 ↔ Aged c h := by
  simp [age,Aged,ite_eq_iff,BitVec.le_def,BitVec.toNat_add,Nat.mod_add_mod]

theorem no_wrap_iff (c : Counters) (h : Word) (nw : NoWrap c) :
    age c h = 0 ↔ threshold c ≤ h.toNat := by
  rw [age_iff,Aged,Nat.mod_eq_of_lt nw.1,Nat.mod_eq_of_lt nw.2]
  unfold threshold
  omega

theorem too_soon_iff (c : Counters) (h : Word) (nw : NoWrap c) :
    age c h = 152 ↔ h.toNat < threshold c := by
  rw [← Nat.not_le,← no_wrap_iff c h nw]
  unfold age
  split <;> simp [ite_eq_iff]

theorem exact_age (c : Counters) (h : Word) (eq : h.toNat = threshold c) :
    age c h = 0 := by
  have bound := h.isLt
  have nw : NoWrap c := by unfold NoWrap; unfold threshold at eq; omega
  exact (no_wrap_iff _ _ nw).mpr (Nat.le_of_eq eq.symm)

/-- The NFT page bit is the observed result of the typed read after succ().
    Sponsor count bits encode physical presence, even for a zero field. -/
structure Source where
  present : Bool := true
  counters : Counters
  nftPage : Bool := false
  sponsor : Option ID := none
  sponsoringOwners : Bool := false
  sponsoringAccounts : Bool := false
  directory : Directory := []

structure Destination where
  present : Bool := true
  flags : Word := 0
  preauthorized : Bool := false

structure Snapshot where
  src : Source
  dst : Destination
  read : Id → Option Row
  height : Word

def tagged (d : Destination) := d.flags.getLsbD 17
def restricted (d : Destination) := d.flags.getLsbD 24

def destinationCode (r : Rules) (t : Tx) (v : Snapshot) : Int :=
  first [if !v.dst.present then 124 else 0,
    if tagged v.dst && t.tag.isNone then 143 else 0,
    CredentialPolicy.valid (fix34 r) t.src.toNat v.read t.credentials,
    if t.credentials.isNone && restricted v.dst && !v.dst.preauthorized then 139 else 0]

def DestinationOK (t : Tx) (v : Snapshot) : Prop :=
  v.dst.present = true ∧ (tagged v.dst = true → t.tag.isSome = true) ∧
  (∀ i ∈ t.credentials.getD [], Owned t.src.toNat v.read i) ∧
  (t.credentials = none → restricted v.dst = true → v.dst.preauthorized = true)

theorem valid_iff {r : Rules} {t : Tx} (wf : WellFormed r t) (v : Snapshot) :
    CredentialPolicy.valid (fix34 r) t.src.toNat v.read t.credentials = 0 ↔
      ∀ i ∈ t.credentials.getD [], Owned t.src.toNat v.read i := by
  cases h : t.credentials with
  | none => simp [CredentialPolicy.valid,CredentialPolicy.scan]
  | some ids => exact CredentialPolicy.valid_iff (CredentialPolicy.fields_iff.mpr (wf.2 ids h))

theorem destination_iff {r : Rules} {t : Tx} (wf : WellFormed r t) (v : Snapshot) :
    destinationCode r t v = 0 ↔ DestinationOK t v := by
  simp only [destinationCode,CommonFlight.first_cons,valid_iff wf v]
  cases cred : t.credentials <;> cases tag : t.tag <;>
    simp [DestinationOK,ite_eq_iff,cred,tag,first,and_assoc]

def sourceCode (t : Tx) (v : Snapshot) : Int :=
  let s := v.src
  first [if !s.present then -96 else 0,
    if s.counters.minted ≠ s.counters.burned then 151 else 0,
    if s.nftPage then 151 else 0,
    if s.sponsor.any (· != t.dst) then 200 else 0,
    if s.sponsoringOwners || s.sponsoringAccounts then 151 else 0,
    age s.counters v.height,
    DeleteDirectory.scan 0 s.directory]

def SourceOK (t : Tx) (v : Snapshot) : Prop :=
  v.src.present = true ∧ v.src.counters.minted = v.src.counters.burned ∧
  v.src.nftPage = false ∧ (∀ a, v.src.sponsor = some a → a = t.dst) ∧
  v.src.sponsoringOwners = false ∧ v.src.sponsoringAccounts = false ∧
  Aged v.src.counters v.height ∧ DeleteDirectory.Eligible v.src.directory

theorem source_iff (t : Tx) (v : Snapshot) : sourceCode t v = 0 ↔ SourceOK t v := by
  cases sponsor : v.src.sponsor <;>
    simp only [sourceCode,SourceOK,CommonFlight.first_cons,age_iff,DeleteDirectory.eligible_iff] <;>
    simp [sponsor,ite_eq_iff,first,and_assoc]

def preclaim (r : Rules) (t : Tx) (v : Snapshot) :=
  first [destinationCode r t v, sourceCode t v]

theorem preclaim_iff {r : Rules} {t : Tx} (wf : WellFormed r t) (v : Snapshot) :
    preclaim r t v = 0 ↔ DestinationOK t v ∧ SourceOK t v := by
  simp only [preclaim,CommonFlight.first_cons,destination_iff wf,source_iff]
  simp [first]

theorem priority (r : Rules) (t : Tx) (v : Snapshot) (bad : destinationCode r t v ≠ 0) :
    preclaim r t v = destinationCode r t v := by
  simp [preclaim,first,bad]

theorem accepted_age {r : Rules} {t : Tx} {v : Snapshot}
    (ok : preclaim r t v = 0) (nw : NoWrap v.src.counters) :
    threshold v.src.counters ≤ v.height.toNat := by
  have s := (source_iff t v).mp ((CommonFlight.first_cons ..).mp
    ((CommonFlight.first_cons ..).mp ok).2).1
  exact (no_wrap_iff _ _ nw).mp ((age_iff ..).mpr s.2.2.2.2.2.2.1)

/-- A later Payment creating the same account starts above the old sequence.
    The old ordinary sequence is rejected in the common sequence checker. -/
theorem recreated_rejects_prior {r : Rules} {t : Tx} {v : Snapshot}
    (ok : preclaim r t v = 0) (nw : NoWrap v.src.counters)
    (view : AccountCreation.View) (p : AccountCreation.Payment) (a : AccountCreation.Account)
    (same : p.dst = t.src.toNat) (later : v.height.toNat ≤ view.height)
    (old : Nat) (past : old ≤ v.src.counters.sequence.toNat) :
    let row := (AccountCreation.effect view p a).destination.row
    row.address = t.src.toNat ∧
    CommonStages.checkSeqProxy (some row.sequence) old none false false false = .pastSeq := by
  refine ⟨same,?_⟩
  change CommonStages.checkSeqProxy (some view.height) old none false false false = .pastSeq
  have bound := accepted_age ok nw
  unfold threshold at bound
  rw [CommonStages.seq_ordinary,if_neg (by omega),if_pos (by omega)]

theorem nft_separation {r : Rules} {t : Tx} {v : Snapshot}
    (ok : preclaim r t v = 0) (nw : NoWrap v.src.counters)
    (i newSeq : Nat) (issued : i < v.src.counters.minted.toNat)
    (later : v.height.toNat ≤ newSeq) :
    (start v.src.counters).toNat + i + 256 ≤ newSeq := by
  have bound := accepted_age ok nw
  unfold threshold at bound
  omega

end XRPL.DeleteEligibility

