import BridgeManual
import BridgeAttest

/-! Singleton ordinary attestation. Both issues are native in this
    specialization. Source, direction and claim id accompany the vote. -/
namespace XRPL.BridgeAuto
open BridgeManual (Context bind_ok)
open BridgeIDs (Claim State)
open BridgeSetup (read side)
open BridgeWitness (Env Vote add keyCode Eligible Quorum selected)

structure Request where
  id : Nat
  source : Nat
  signer : Nat
  key : Nat
  reward : Nat
  amount : Int
  locking : Bool
  dst : Option Nat
  deriving DecidableEq, Repr

def vote (x : Request) : Vote :=
  ⟨x.signer,x.key,x.reward,⟨x.amount,x.locking,x.dst,none,0,0⟩⟩

structure Proof where
  clean : Bool
  facts : BridgeAttest.Facts

structure Ready where
  row : Claim
  door : Nat
  update : BridgeWitness.Result
  deriving DecidableEq, Repr

def gate (e : Env) (x : Request) (s : State) (lock : Bool) : Except Int Claim :=
  match s.slots x.id with
  | none => .error 171
  | some a =>
    if (e.weight x.signer).isNone then .error 174
    else if x.source ≠ a.source then .error 179
    else if x.locking ≠ lock then .error 176
    else .ok a

def flight (p : Proof) (x : Request) :=
  BridgeAttest.preflight p.clean {p.facts with sourceAsset := 0} (vote x)

def authorize (c : Context) (s : State) (x : Request) (p : Proof) : Except Int Ready :=
  if flight p x ≠ 0 then .error (flight p x) else
  match read c.rows c.bridge with
  | none => .error 140
  | some r => c.signers r.account >>= fun e =>
    if keyCode e (vote x) ≠ 0 then .error (keyCode e (vote x)) else
    BridgeAttest.scope true true r.account c.bridge.locking c.bridge.issuing 0 >>= fun lock =>
      gate e x s lock >>= fun a =>
      .ok ⟨a,r.account,add e a.votes (vote x)⟩

def input (c : Context) (x : Request) (v : Ready) (dst : Nat) (rs : List Nat) :
    BridgeFinalize.Input :=
  { door := v.door, dst := dst, owner := v.row.owner, amount := x.amount,
    pool := v.row.reward, rewards := rs, share := c.divide v.row.reward rs.length,
    tag := false, bypass := false, dirOK := c.remove v.row.owner v.row.page x.id }

def attempt (c : Context) (x : Request) (v : Ready) : Option BridgeFinalize.Input := do
  let rs ← v.update.rewards
  let dst ← x.dst
  some (input c x v dst rs)

variable {c : Context} {s : State} {x : Request} {p : Proof} {v : Ready}
  {a : Claim} {e : Env} {lock : Bool} {i : BridgeFinalize.Input}

theorem flight_iff : flight p x = 0 ↔ BridgeAttest.WellFormed p.clean p.facts ∧
    p.facts.verified = true ∧ p.facts.sendingLegal = true ∧ 0 < x.amount := by
  simp [flight,BridgeAttest.preflight_iff,BridgeAttest.WellFormed,BridgeAttest.GoodProof,vote]

theorem gate_iff : gate e x s lock = .ok a ↔
    s.slots x.id = some a ∧ e.weight x.signer ≠ none ∧ x.source = a.source ∧ x.locking = lock := by
  cases hit : s.slots x.id with
  | none => simp [gate,hit]
  | some r =>
    simp only [gate,hit]
    by_cases w : e.weight x.signer = none
    · simp [w]
    by_cases source : x.source = r.source
    · by_cases dest : x.locking = lock
      · simp [w,source,dest]
        exact fun h => h ▸ rfl
      simp [w,source,dest]
    simp [w,source]
    rintro rfl h; exact (source h).elim

theorem direction {door : Nat} :
    BridgeAttest.scope true true door c.bridge.locking c.bridge.issuing 0 = .ok lock ↔
    side c.bridge door = some (!lock) := by
  by_cases eq : door = c.bridge.locking
  · cases lock <;> simp [BridgeAttest.scope,side,eq]
  by_cases alt : door = c.bridge.issuing
  · have ne : c.bridge.issuing ≠ c.bridge.locking := alt ▸ eq
    cases lock <;> simp [BridgeAttest.scope,side,alt,ne]
  cases lock <;> simp [BridgeAttest.scope,side,eq,alt]

def Allowed (c : Context) (s : State) (x : Request) (p : Proof) (v : Ready) : Prop :=
  flight p x = 0 ∧ ∃ r e, read c.rows c.bridge = some r ∧ c.signers r.account = .ok e ∧
    Eligible e (vote x) ∧ side c.bridge r.account = some (!x.locking) ∧
    s.slots x.id = some v.row ∧ x.source = v.row.source ∧
    v.door = r.account ∧ v.update = add e v.row.votes (vote x)

theorem authorize_iff : authorize c s x p = .ok v ↔ Allowed c s x p v := by
  constructor
  · intro h
    unfold authorize at h
    split at h
    · contradiction
    rename_i passed
    split at h
    · contradiction
    rename_i r readOk
    obtain ⟨e,signers,h⟩ := bind_ok.mp h
    split at h
    · contradiction
    rename_i good
    obtain ⟨lock,dir,h⟩ := bind_ok.mp h
    obtain ⟨a,hit,done⟩ := bind_ok.mp h
    obtain ⟨seen,_,src,rfl⟩ := gate_iff.mp hit
    cases done
    exact ⟨Decidable.of_not_not passed,r,e,readOk,signers,
      BridgeWitness.key_iff.mp (Decidable.of_not_not good),direction.mp dir,seen,src,rfl,rfl⟩
  rintro ⟨ok,r,e,hit,auth,eligible,dir,seen,src,door,upd⟩
  have key := BridgeWitness.key_iff.mpr eligible
  have someWeight : e.weight x.signer ≠ none := by
    obtain ⟨w,eq⟩ := eligible.1
    change e.weight x.signer = some w at eq
    simp [eq]
  simp only [authorize,ok,ne_eq,not_true,if_false,hit]
  refine bind_ok.mpr ⟨e,auth,?_⟩
  simp only [key,ne_eq,not_true,if_false]
  refine bind_ok.mpr ⟨_,direction.mpr dir,bind_ok.mpr
    ⟨_,gate_iff.mpr ⟨seen,someWeight,src,rfl⟩,?_⟩⟩
  cases v
  simp_all only

theorem accepted (ok : authorize c s x p = .ok v) :
    s.slots x.id = some v.row ∧ x.source = v.row.source ∧
    v.door = BridgeSetup.door c.bridge (!x.locking) ∧
    v.update.changed = true ∧ vote x ∈ v.update.votes ∧
    (BridgeWitness.Unique v.row.votes → BridgeWitness.Unique v.update.votes) := by
  obtain ⟨_,r,e,_,_,eligible,dir,seen,src,door,upd⟩ := authorize_iff.mp ok
  have h := BridgeWitness.key_iff.mpr eligible
  rw [door,upd]
  exact ⟨seen,src,(BridgeSetup.side_door dir).symm,BridgeWitness.add_changed.mpr h,
    BridgeWitness.add_mem h,BridgeWitness.add_unique e _⟩

theorem attempted (ok : authorize c s x p = .ok v) : attempt c x v = some i ↔
    ∃ e rs dst, c.signers v.door = .ok e ∧
      Quorum e (selected true (vote x).fields v.update.votes) rs ∧
      x.dst = some dst ∧ i = input c x v dst rs := by
  obtain ⟨_,r,e,_,auth,_,_,_,_,door,upd⟩ := authorize_iff.mp ok
  have rewards (rs : List Nat) : v.update.rewards = some rs ↔
      Quorum e (selected true (vote x).fields v.update.votes) rs := by
    rw [upd,BridgeWitness.add_iff]
  have hit : c.signers v.door = .ok e := by rw [door,auth]
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨rs,yes,dst,m,eq⟩
    exact ⟨e,rs,dst,hit,(rewards rs).mp yes,m,(Option.some.inj eq).symm⟩
  rintro ⟨e',rs,dst,good,q,m,rfl⟩
  cases hit.symm.trans good
  exact ⟨rs,(rewards rs).mpr q,dst,m,rfl⟩

theorem pending : attempt c x v = none ↔ v.update.rewards = none ∨ x.dst = none := by
  cases eq : v.update.rewards <;> cases dst : x.dst <;> simp [attempt,eq,dst]

end XRPL.BridgeAuto
