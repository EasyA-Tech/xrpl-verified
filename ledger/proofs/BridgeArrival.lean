import BridgeWindow
import BridgeAttest
import BridgeFinalize
import BridgeSetup

/-! Native single-vote account-creation attestation. Only a successful outer
    application publishes the new cursor, pending slots and account state. -/
namespace XRPL.BridgeArrival
open BridgeWindow (State Edit Step gate ready hold advance)
open BridgeTransfer (Accounts Account drops total)
open BridgeSetup (Spec Store Row read)
open BridgeWitness (Vote Eligible)

structure Request where
  spec : Spec
  count : Nat
  signer : Nat
  derived : Nat
  recipient : Nat
  locking : Bool
  destination : Nat
  amount : Int
  reward : Int

def vote (x : Request) : Vote :=
  ⟨x.signer,x.derived,x.recipient,
    {amount := x.amount,locking := x.locking,dst := some x.destination,
      createReward := some x.reward}⟩

structure Env where
  witnesses : BridgeWitness.Env
  transfer : BridgeTransfer.Env
  cleanup : Bool
  facts : BridgeAttest.Facts
  signerResult : Int
  reserve : Int
  insert : Option Nat
  remove : Nat → Bool
  split : Int → Nat → Int

structure World where
  window : State
  accounts : Accounts

abbrev Answer := Except Int (Edit × World)

/-- The fact supplied for source asset encoding is replaced by the bridge lookup. -/
def facts (e : Env) (x : Request) : BridgeAttest.Facts :=
  {e.facts with sourceAsset := (BridgeSetup.issue x.spec x.locking).currency}

def flight (e : Env) (x : Request) :=
  BridgeAttest.preflight e.cleanup (facts e x) (vote x)

def preclaim (e : Env) (x : Request) (row : Option Row) :=
  BridgeAttest.preclaim e.facts.parsed row.isSome e.signerResult e.witnesses (vote x)

def direction (e : Env) (x : Request) (r : Row) :=
  BridgeAttest.scope e.facts.parsed true r.account x.spec.locking x.spec.issuing e.signerResult

def reserve (e : Env) (s : World) (x : Request) (door : Nat) : Int :=
  if (s.window.slots x.count).isSome then 0
  else BridgeSetup.reserveCode ((s.accounts door).map Account.balance) e.reserve 144

def checks (e : Env) (s : World) (x : Request) (door : Nat) (lock : Bool) : Int :=
  let count := gate s.window.cursor x.count
  if count != 0 then count else
  if x.locking ≠ lock then 176 else
  let bal := reserve e s x door
  if bal != 0 then bal else
  if (e.witnesses.weight x.signer).isNone then 174 else 0

def recipients (e : Env) (s : World) (x : Request) :=
  ready s.window x.count e.witnesses (vote x)

def input (e : Env) (s : World) (x : Request) (door : Nat) (rs : List Nat) :
    BridgeFinalize.Input :=
  let pending := s.window.slots x.count
  {door,dst := x.destination,owner := door,amount := x.amount,
    pool := x.reward,rewards := rs,share := e.split x.reward rs.length,keep := false,
    claimPresent := pending.isSome,dirOK := pending.all (fun row => e.remove row.page)}

def final (e : Env) (s : World) (x : Request) (door : Nat) (rs : List Nat) :=
  BridgeFinalize.run e.transfer s.accounts (input e s x door rs)

def complete (e : Env) (s : World) (x : Request) (door : Nat) (rs : List Nat) : Answer :=
  let r := final e s x door rs
  let code := BridgeFinalize.creation r
  if code ≠ 0 then .error code
  else .ok (.consume x.count rs,⟨advance s.window x.count,r.accounts⟩)

def increment (accounts : Accounts) (door : Nat) : Accounts :=
  fun j => if j = door then (accounts j).map (fun a => {a with owners := a.owners+1})
           else accounts j

def park (e : Env) (s : World) (x : Request) (door : Nat) : Answer :=
  match s.window.slots x.count with
  | some row => .ok (.store x.count,⟨hold s.window x.count e.witnesses (vote x) row.page,s.accounts⟩)
  | none =>
    match e.insert with
    | none => .error 121
    | some p => .ok (.store x.count,⟨hold s.window x.count e.witnesses (vote x) p,
        increment s.accounts door⟩)

def post (e : Env) (s : World) (x : Request) (door : Nat) : Answer :=
  match recipients e s x with
  | none => park e s x door
  | some rs => complete e s x door rs

def apply (e : Env) (s : World) (x : Request) (r : Row) : Answer :=
  match direction e x r with
  | .error c => .error c
  | .ok lock =>
    let code := checks e s x r.account lock
    if code ≠ 0 then .error code else post e s x r.account

def attempt (e : Env) (store : Store) (s : World) (x : Request) : Answer :=
  if flight e x ≠ 0 then .error (flight e x) else
  let row := read store x.spec
  let code := preclaim e x row
  if code ≠ 0 then .error code else
  match row with
  | none => .error 140
  | some r => apply e s x r

def publish (s : World) : Answer → Edit × World
  | .ok z => z
  | .error _ => (.skip,s)

def run (e : Env) (store : Store) (s : World) (x : Request) :=
  publish s (attempt e store s x)

variable {e : Env} {s u : World} {x : Request} {r : Row} {store : Store} {door : Nat}
  {lock : Bool} {ev : Edit} {rs : List Nat} {k : Nat}

theorem checks_iff : checks e s x door lock = 0 ↔
    gate s.window.cursor x.count = 0 ∧ x.locking = lock ∧ reserve e s x door = 0 ∧
    (∃ w, e.witnesses.weight x.signer = some w) := by
  simp only [checks,BridgeSetup.chain_zero,BridgeSetup.test_zero (by decide : (176 : Int) ≠ 0),
    BridgeSetup.test_zero (by decide : (174 : Int) ≠ 0)]
  cases h : e.witnesses.weight x.signer <;> simp

theorem reserve_iff : reserve e s x door = 0 ↔
    (s.window.slots x.count = none → ∃ a, s.accounts door = some a ∧ e.reserve ≤ a.balance) := by
  cases h : s.window.slots x.count <;> cases z : s.accounts door <;>
    simp [reserve,h,z,BridgeSetup.reserveCode]

theorem complete_iff : complete e s x door rs = .ok (ev,u) ↔
    let r := final e s x door rs
    BridgeFinalize.creation r = 0 ∧ ev = .consume x.count rs ∧
      u = ⟨advance s.window x.count,r.accounts⟩ := by
  simp only [complete,BridgeSetup.check_ok,ne_eq,Decidable.not_not,Except.ok.injEq,Prod.mk.injEq]
  exact and_congr_right fun _ => and_congr eq_comm eq_comm

theorem park_iff : park e s x door = .ok (ev,u) ↔
    ev = .store x.count ∧
      ((∃ row, s.window.slots x.count = some row ∧
           u = ⟨hold s.window x.count e.witnesses (vote x) row.page,s.accounts⟩) ∨
       (s.window.slots x.count = none ∧ ∃ p, e.insert = some p ∧
           u = ⟨hold s.window x.count e.witnesses (vote x) p,increment s.accounts door⟩)) := by
  cases h : s.window.slots x.count <;> cases z : e.insert <;> simp [park,h,z,eq_comm]

theorem post_iff : post e s x door = .ok (ev,u) ↔
    (recipients e s x = none ∧ park e s x door = .ok (ev,u)) ∨
    ∃ rs, recipients e s x = some rs ∧ complete e s x door rs = .ok (ev,u) := by
  cases h : recipients e s x <;> simp [post,h]

theorem apply_iff : apply e s x r = .ok (ev,u) ↔
    ∃ lock, direction e x r = .ok lock ∧ checks e s x r.account lock = 0 ∧
      post e s x r.account = .ok (ev,u) := by
  cases h : direction e x r <;> simp only [apply,h,BridgeSetup.check_ok] <;> simp

theorem attempt_iff : attempt e store s x = .ok (ev,u) ↔
    flight e x = 0 ∧ ∃ row, read store x.spec = some row ∧ preclaim e x (some row) = 0 ∧
      apply e s x row = .ok (ev,u) := by
  cases h : read store x.spec <;> simp only [attempt,h,BridgeSetup.check_ok] <;> simp

structure Ready (e : Env) (store : Store) (s : World) (x : Request) (r : Row) : Prop where
  packet : BridgeAttest.WellFormed e.cleanup (facts e x)
  proof : BridgeAttest.GoodProof (facts e x) (vote x)
  found : read store x.spec = some r
  signers : e.signerResult = 0
  authorized : Eligible e.witnesses (vote x)
  source : BridgeSetup.side x.spec r.account = some (!x.locking)
  window : gate s.window.cursor x.count = 0
  funded : s.window.slots x.count = none →
    ∃ a, s.accounts r.account = some a ∧ e.reserve ≤ a.balance

theorem destination : direction e x r = .ok lock ↔
    e.facts.parsed = true ∧ e.signerResult = 0 ∧
    BridgeSetup.side x.spec r.account = some (!lock) := by
  rw [direction,BridgeAttest.scope_iff,BridgeSetup.side_iff]
  cases lock <;> simp

theorem certified : attempt e store s x = .ok (ev,u) ↔
    ∃ row, Ready e store s x row ∧ post e s x row.account = .ok (ev,u) := by
  rw [attempt_iff]
  constructor
  · rintro ⟨fl,row,hit,pc,ap⟩
    obtain ⟨wf,proof⟩ := BridgeAttest.preflight_iff.mp fl
    obtain ⟨_,_,signers,ok⟩ := BridgeAttest.preclaim_iff.mp pc
    obtain ⟨lock,dir,test,done⟩ := apply_iff.mp ap
    obtain ⟨window,rfl,res,_⟩ := checks_iff.mp test
    exact ⟨row,⟨wf,proof,hit,signers,ok,(destination.mp dir).2.2,window,
      reserve_iff.mp res⟩,done⟩
  rintro ⟨r,h,done⟩
  have parsed : e.facts.parsed = true := h.packet.2.2
  exact ⟨BridgeAttest.preflight_iff.mpr ⟨h.packet,h.proof⟩,r,h.found,
    BridgeAttest.preclaim_iff.mpr ⟨parsed,rfl,h.signers,h.authorized⟩,
    apply_iff.mpr ⟨x.locking,destination.mpr ⟨parsed,h.signers,h.source⟩,
      checks_iff.mpr ⟨h.window,rfl,reserve_iff.mpr h.funded,h.authorized.1⟩,done⟩⟩

theorem parked (h : Ready e store s x r) (wait : recipients e s x = none)
    (done : park e s x r.account = .ok (ev,u)) :
    Step s.window ev u.window ∧ drops u.accounts = drops s.accounts := by
  obtain ⟨rfl,hit⟩ := park_iff.mp done
  rcases hit with ⟨row,seen,rfl⟩|⟨empty,p,_,rfl⟩
  · exact ⟨.store _ _ _ _ _ h.window h.authorized wait
      (fun _ got => by cases Option.some.inj (seen.symm.trans got); rfl),rfl⟩
  refine ⟨.store _ _ _ _ _ h.window h.authorized wait (by simp [empty]),?_⟩
  funext j
  by_cases eq : j = r.account
  · subst j; cases z : s.accounts r.account <;> simp [drops,increment,z]
  simp [drops,increment,eq]

theorem transition (done : attempt e store s x = .ok (ev,u)) : Step s.window ev u.window := by
  obtain ⟨row,h,out⟩ := certified.mp done
  rcases post_iff.mp out with ⟨wait,parkedOK⟩|⟨rs,pay,finish⟩
  · exact (parked h wait parkedOK).1
  obtain ⟨_,rfl,rfl⟩ := complete_iff.mp finish
  exact .consume _ _ _ _ _ h.window h.authorized pay

theorem accepted : attempt e store s x = .ok (.consume k rs,u) ↔
    k = x.count ∧ ∃ row, Ready e store s x row ∧
      s.window.cursor+1 = x.count ∧
      BridgeWitness.Quorum e.witnesses
        (BridgeWitness.selected true (vote x).fields
          (BridgeWindow.collect s.window x.count e.witnesses (vote x)).votes) rs ∧
      BridgeFinalize.creation (final e s x row.account rs) = 0 ∧
      u = ⟨advance s.window x.count,(final e s x row.account rs).accounts⟩ := by
  rw [certified]
  constructor
  · rintro ⟨row,h,out⟩
    rcases post_iff.mp out with ⟨_,parkedOK⟩|⟨rcps,pay,finish⟩
    · cases (park_iff.mp parkedOK).1
    obtain ⟨keep,eq,rfl⟩ := complete_iff.mp finish
    cases eq
    obtain ⟨next,quorum⟩ := BridgeWindow.ready_iff.mp pay
    exact ⟨rfl,row,h,next,quorum,keep,rfl⟩
  rintro ⟨rfl,row,h,next,quorum,keep,rfl⟩
  exact ⟨row,h,post_iff.mpr (.inr ⟨rs,BridgeWindow.ready_iff.mpr ⟨next,quorum⟩,
    complete_iff.mpr ⟨keep,rfl,rfl⟩⟩)⟩

theorem rollback {err : Int} (failed : attempt e store s x = .error err) :
    run e store s x = (.skip,s) := by rw [run,failed]; rfl

theorem step (e : Env) (store : Store) (s : World) (x : Request) :
    Step s.window (run e store s x).1 (run e store s x).2.window := by
  cases eq : attempt e store s x with
  | error _ => rw [rollback eq]; exact .skip _
  | ok pair =>
    obtain ⟨ev,u⟩ := pair
    rw [run,eq]
    exact transition eq

theorem valid (e : Env) (store : Store) (x : Request) (ok : BridgeWindow.Valid s.window) :
    BridgeWindow.Valid (run e store s x).2.window :=
  BridgeWindow.step ok (step ..)

theorem exhausted (full : 2^64 ≤ s.window.cursor + 128)
    (e : Env) (store : Store) (x : Request) :
    run e store s x = (.skip,s) := by
  cases eq : attempt e store s x with
  | error _ => exact rollback eq
  | ok pair =>
    obtain ⟨ev,u⟩ := pair
    obtain ⟨_,h,_⟩ := certified.mp eq
    have room := (BridgeWindow.range_iff.mp h.window).1
    omega

end XRPL.BridgeArrival
