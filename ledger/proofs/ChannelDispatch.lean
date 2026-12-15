import ChannelHistory
import ApplySteps

/-! Connect the three local handlers to dispatch and the success path of
    ordinary common preclaim on a single consistent snapshot. -/
namespace XRPL.ChannelDispatch
open ChannelRules ChannelLedger ChannelAuthorization
open GateDispatch (Request Calls)
open SignedClose (Primitives)
open ApplySteps (Details Funded)

inductive Body where
  | create (o : Offer)
  | fund (f : Fund)
  | claim (c : Claim)

def kind : Body → Nat
  | .create _ => 13
  | .fund _ => 14
  | .claim _ => 15

def actor : Body → Nat
  | .create o => o.src
  | .fund f => f.actor
  | .claim c => c.actor

def request (base : Request) (b : Body) : Request :=
  {base with tx := {base.tx with kind := kind b,src := actor b}}

def mask : Body → Nat
  | .claim _ => 0x3ffcffff
  | _ => 0x3fffffff

def claimFields (flags : Nat) (c : Claim) : Claim :=
  {c with close := flags &&& 0x20000 != 0, renew := flags &&& 0x10000 != 0}

def callbacks (q : Primitives) (r : Rules) (status : CommonFlight.Validity)
    (flags : Nat) (b : Body) : Calls :=
  let (gate,special) := match b with
    | .create o => (true,createFlight r o)
    | .fund f => (true,fundFlight r f)
    | .claim c => (extra r c,flight q r (claimFields flags c))
  ⟨gate,mask b,true,false,status,special,0,false⟩

def claimTest (v : View) (s : Book) : Body → Int
  | .create o => createPre v o
  | .fund _ => 0
  | .claim c => preclaim v.r c (s.object.map fun l => l.offer.key) v.read

structure Env where
  crypto : Primitives
  snapshot : Activation.Rules
  valid : CommonFlight.Validity
  base : Request
  details : Details
  observed : View

def view (e : Env) : View := {e.observed with r := fromRules e.snapshot}
def calls (e : Env) (b : Body) :=
  callbacks e.crypto (view e).r e.valid e.base.tx.flags b

def check (e : Env) (b : Body) :=
  GateDispatch.check e.snapshot (request e.base b) (calls e b)

def pre (e : Env) (s : Book) (b : Body) :=
  ApplySteps.claim (check e b) (actor b) {e.details with specific := claimTest (view e) s b}

def localResult (e : Env) (s : Book) : Body → Int × Book
  | .create o => ChannelLedger.create (view e) s o
  | .fund f => topUp (view e) s f
  | .claim c => collect e.crypto (view e) s (claimFields e.base.tx.flags c)

/-- Only the success route. A nonzero preclaim does not model fee-only settlement. -/
def process (e : Env) (s : Book) (b : Body) :=
  if pre e s b = 0 then localResult e s b else (pre e s b,s)

variable {e : Env} {s : Book} {b : Body} {c : Claim} {l : Line} {n : Amount}

theorem registry (b : Body) :
    Activation.gate (kind b) = some 0 ∧ Activation.change (kind b) = false := by
  cases b <;> simp only [kind] <;> decide

theorem accepted :
    check e b = 0 ↔
      let ctx := GateDispatch.context e.snapshot (request e.base b) (calls e b)
      let tx := (request e.base b).tx
      (e.base.proposal = true → e.base.dry = true) ∧ (calls e b).extra = true ∧
      CommonFlight.preflight1 ctx tx = 0 ∧ CommonFlight.preflightUniversal ctx tx = 0 ∧
      (calls e b).specific = 0 ∧ CommonFlight.preflight2 ctx tx = 0 := by
  have gate := Activation.ungated (registry b).1 e.snapshot
  have ordinary := (registry b).2
  have noThrow : (calls e b).threw = false := by cases b <;> rfl
  have post : (calls e b).post = 0 := by cases b <;> rfl
  simp only [check,GateDispatch.check_iff,GateDispatch.generic,CommonFlight.invoke_iff]
  simp [request,gate,ordinary,noThrow,post,GateDispatch.context,and_assoc]

theorem nonzero (ok : check e b = 0) : actor b ≠ 0 := by
  have nz := GateDispatch.no_zero ok
  change actor b = 0 ↔ kind b ∈ [100,101,102] at nz
  rw [← Activation.change_iff,(registry b).2] at nz
  simp at nz
  exact nz

theorem pre_iff : pre e s b = 0 ↔ check e b = 0 ∧ e.details.threw = false ∧
    Funded e.details ∧ claimTest (view e) s b = 0 := by
  rw [pre,ApplySteps.claim_iff]
  by_cases h : check e b = 0
  · simp [h,nonzero h,Funded,ApplySteps.EarlyOK]
  simp [h]

theorem success_iff :
    (process e s b).1 = 0 ↔ check e b = 0 ∧ e.details.threw = false ∧
      Funded e.details ∧ claimTest (view e) s b = 0 ∧ (localResult e s b).1 = 0 := by
  by_cases h : pre e s b = 0
  · obtain ⟨a,d,g,t⟩ := pre_iff.mp h
    simp [process,h,a,d,g,t]
  · simp only [process,if_neg h]
    exact ⟨fun ok => (h ok).elim,fun ⟨a,d,g,t,_⟩ => pre_iff.mpr ⟨a,d,g,t⟩⟩

theorem enters (ok : (process e s b).1 = 0) : process e s b = localResult e s b := by
  obtain ⟨a,d,g,t,_⟩ := success_iff.mp ok
  simp [process,pre_iff.mpr (show check e b = 0 ∧ e.details.threw = false ∧
    Funded e.details ∧ claimTest (view e) s b = 0 from ⟨a,d,g,t⟩)]

theorem state (h : sound s)
    (fresh : ∀ o, b = .create o → s.object = none)
    (funds : ∀ o, b = .create o → createCode (view e) o = 0 → (o.amount.val : Int) ≤ s.owner) :
    preserves s (process e s b).2 := by
  unfold process
  split
  · cases b with
    | create o => exact create_sound h (fresh o rfl) (funds o rfl)
    | fund f => exact fund_sound _ _ h
    | claim c => exact claim_sound _ _ _ h
  · exact unchanged h

theorem withdrawal (ok : (process e s (.claim c)).1 = 0) (hit : s.object = some l)
    (live : ended (view e).r l (view e).now = false)
    (req : c.balance = some n) (who : c.actor = l.offer.dst)
    (bytes : ∀ z, c.signature = some z → FlightKey.Bytes z) :
    Funded e.details ∧ l.paid < n.val ∧ n.val ≤ l.funds ∧ n.val ≤ (allowance c n).val ∧
    (∃ sig, c.signature = some sig ∧ c.key = some l.offer.key ∧
      authorized e.crypto l.offer.key sig c.id (allowance c n)) ∧
    (process e s (.claim c)).2.dest - s.dest = (n.val : Int) - l.paid := by
  obtain ⟨_,_,common,_,localOK⟩ := success_iff.mp ok
  change claimCode e.crypto (view e) s.object (claimFields e.base.tx.flags c) = 0 at localOK
  rw [hit] at localOK
  obtain ⟨sig,present,key,_,amt,auth,inc,le⟩ :=
    signed_payment live localOK (b := n) req who bytes
  refine ⟨common,inc,le,amt,⟨sig,present,key,auth⟩,?_⟩
  rw [enters ok,localResult,(exact_delta hit live localOK).1]
  simp [requested,claimFields,req]
  omega

end XRPL.ChannelDispatch
