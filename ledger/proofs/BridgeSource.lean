import BridgeSignature
import BridgePost
import BridgeSigners

/-! An ordinary native witness packet through the automatic posting branch.
    The input already has parsed field types. The signing functions are external. -/
namespace XRPL.BridgeSource
open BridgeSetup (Spec)
open BridgeManual (Context)
open BridgePost (Ledger)
open BridgeSignature (Envelope Accepted)
open SignedClose (Primitives)
open BridgeWitness (Eligible Quorum selected)
open FlightKey (Bytes)

structure Packet where
  id : Nat
  source : Nat
  signer : Nat
  key : List Nat
  sig : List Nat
  reward : Nat
  amount : Int
  locking : Bool
  dst : Option Nat
  deriving DecidableEq, Repr

def envelope (b : Spec) (x : Packet) : Envelope :=
  ⟨⟨x.id,x.amount,.claim x.dst,⟨x.source,x.reward,x.locking,some b.locking,some b.issuing⟩⟩,
    x.signer,x.key,x.sig⟩

def request (q : Primitives) (x : Packet) : BridgeAuto.Request :=
  ⟨x.id,x.source,x.signer,q.account x.key,x.reward,x.amount,x.locking,x.dst⟩

def proof (clean : Bool) (q : Primitives) (b : Spec) (x : Packet) : BridgeAuto.Proof :=
  ⟨clean,BridgeSignature.facts q (envelope b x)⟩

def post (clean : Bool) (q : Primitives) (c : Context) (s : Ledger) (x : Packet) :=
  BridgePost.automatic c s (request q x) (proof clean q c.bridge x)

theorem source (b : Spec) (x : Packet) : (envelope b x).msg.shared.source = x.source := rfl

def message (b : Spec) (x : Packet) := BridgeMessage.wire (envelope b x).msg

def Native (b : Spec) : Prop :=
  b.lockIssue = ⟨0,0⟩ ∧ b.issueIssue = ⟨0,0⟩

def Width (b : Spec) (x : Packet) : Prop :=
  x.id < 2^64 ∧ x.source < 2^160 ∧ x.reward < 2^160 ∧ NativeWire.fitsAccount x.dst ∧
    b.locking < 2^160 ∧ b.issuing < 2^160

def Sender (q : Primitives) (b : Spec) (x : Packet) :=
  BridgeSignature.vote q (envelope b x)

variable {b d : Spec} {q : Primitives} {x y : Packet} {c : Context} {s : Ledger}
    {clean : Bool} {v : BridgeAuto.Ready} {i : BridgeFinalize.Input}

theorem exact_vote (q : Primitives) (b : Spec) (x : Packet) :
    BridgeAuto.vote (request q x) = Sender q b x := rfl

theorem check (clean : Bool) (q : Primitives) (b : Spec) (x : Packet) :
    BridgeAuto.flight (proof clean q b x) (request q x) =
      BridgeSignature.check clean q (envelope b x) := rfl

theorem flight_iff (key : Bytes x.key) (sig : Bytes x.sig) :
    BridgeAuto.flight (proof clean q b x) (request q x) = 0 ↔
      Accepted clean q (envelope b x) := by
  rw [check]
  exact BridgeSignature.check_iff key sig

theorem valid (width : Width b x)
    (ok : BridgeAuto.flight (proof clean q b x) (request q x) = 0) :
    BridgeMessage.Valid (envelope b x).msg := by
  rw [check] at ok
  obtain ⟨id,src,pay,dst,l,r⟩ := width
  exact ⟨id,(BridgeSignature.native_value ok).1,dst,src,pay,l,r⟩

theorem binding (nb : Native b) (nd : Native d)
    (vb : BridgeMessage.Valid (envelope b x).msg)
    (vd : BridgeMessage.Valid (envelope d y).msg) :
    message b x = message d y ↔ b = d ∧ x.id = y.id ∧ x.source = y.source ∧
      x.amount = y.amount ∧ x.reward = y.reward ∧ x.dst = y.dst ∧ x.locking = y.locking := by
  rw [message,message,BridgeMessage.binding vb vd]
  obtain ⟨a,i,l,r⟩ := b
  obtain ⟨a',i',l',r'⟩ := d
  simp only [Native] at nb nd
  obtain ⟨rfl,rfl⟩ := nb
  obtain ⟨rfl,rfl⟩ := nd
  simp only [envelope,BridgeMessage.Message.mk.injEq,BridgeMessage.Kind.claim.injEq,
    BridgeMessage.Tail.mk.injEq,Option.some.injEq,Spec.mk.injEq]
  simp only [and_assoc,and_left_comm,and_comm,true_and,and_true]

def Authorized (clean : Bool) (q : Primitives) (c : Context)
    (s : Ledger) (x : Packet) (v : BridgeAuto.Ready) :=
  Accepted clean q (envelope c.bridge x) ∧
    ∃ r e, BridgeSetup.read c.rows c.bridge = some r ∧ c.signers r.account = .ok e ∧
    Eligible e (Sender q c.bridge x) ∧ BridgeSetup.side c.bridge r.account = some (!x.locking) ∧
    s.ids.slots x.id = some v.row ∧ x.source = v.row.source ∧
    v.door = r.account ∧ v.update = BridgeWitness.add e v.row.votes (Sender q c.bridge x)

theorem authorize_iff (key : Bytes x.key) (sig : Bytes x.sig) :
    BridgeAuto.authorize c s.ids (request q x) (proof clean q c.bridge x) = .ok v ↔
    Authorized clean q c s x v := by
  rw [BridgeAuto.authorize_iff,BridgeAuto.Allowed,flight_iff key sig]
  rfl

theorem paid_iff (key : Bytes x.key) (sig : Bytes x.sig) :
    (post clean q c s x).paid = some i ↔
      ∃ v e rs dst, Authorized clean q c s x v ∧ c.signers v.door = .ok e ∧
        Quorum e (selected true (Sender q c.bridge x).fields v.update.votes) rs ∧
        x.dst = some dst ∧ i = BridgeAuto.input c (request q x) v dst rs ∧
        BridgeFinalize.ter (BridgeFinalize.run c.transfer s.balances i) = 0 := by
  rw [post,BridgePost.auto_paid]
  constructor
  · rintro ⟨v,ok,hit,applied⟩
    have auth := BridgeAuto.authorize_iff.mpr ok
    obtain ⟨e,rs,dst,read,quorum,dest,inp⟩ := (BridgeAuto.attempted auth).mp hit
    exact ⟨v,e,rs,dst,(authorize_iff key sig).mp auth,read,quorum,dest,inp,applied⟩
  rintro ⟨v,e,rs,dst,auth,read,quorum,dest,inp,applied⟩
  have ok := (authorize_iff key sig).mpr auth
  exact ⟨v,BridgeAuto.authorize_iff.mp ok,(BridgeAuto.attempted ok).mpr
    ⟨e,rs,dst,read,quorum,dest,inp⟩,applied⟩

theorem applied (key : Bytes x.key) (sig : Bytes x.sig) (width : Width c.bridge x)
    (good : BridgeIDs.Valid s.ids) (paid : (post clean q c s x).paid = some i) :
    BridgeMessage.Valid (envelope c.bridge x).msg ∧ Accepted clean q (envelope c.bridge x) ∧
    i.door = BridgeSetup.door c.bridge (!x.locking) ∧ i.amount = x.amount ∧
    x.dst = some i.dst ∧ x.reward ∈ i.rewards ∧
    ∃ row e vs, s.ids.slots x.id = some row ∧ x.source = row.source ∧ i.owner = row.owner ∧
      i.pool = row.reward ∧ c.signers i.door = .ok e ∧
      BridgeWitness.Unique vs ∧ Sender q c.bridge x ∈ vs ∧
      (∀ a ∈ vs, Eligible e a ∧ BridgeWitness.matchesFields true (Sender q c.bridge x).fields a = true) ∧
      Quorum e vs i.rewards := by
  obtain ⟨v,e,rs,dst,auth,read,quorum,dest,rfl,_⟩ := (paid_iff key sig).mp paid
  have admitted := (authorize_iff key sig).mpr auth
  obtain ⟨seen,src,door,_,mem,unique⟩ := BridgeAuto.accepted admitted
  have h := (good.2 _ _ seen).2.2
  let a := Sender q c.bridge x
  let vs := selected true a.fields v.update.votes
  have selectedSelf : a ∈ vs :=
    BridgeWitness.selected_mem.mpr ⟨mem,BridgeWitness.strict_match.mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  have reward : a.reward ∈ rs := by
    rw [quorum.2]
    exact List.mem_map_of_mem selectedSelf
  have validMessage := valid width ((flight_iff key sig).mpr auth.1)
  refine ⟨validMessage,auth.1,door,rfl,dest,reward,v.row,e,vs,seen,src,rfl,rfl,read,
    BridgeWitness.selected_unique _ _ (unique h),selectedSelf,?_,quorum⟩
  obtain ⟨_,r,e',_,row,_,_,_,_,d,upd⟩ := auth
  rw [d,row] at read
  cases read
  intro candidate selectedHit
  obtain ⟨inList,correct⟩ := BridgeWitness.selected_mem.mp selectedHit
  rw [upd] at inList
  exact ⟨BridgeWitness.add_valid inList,correct⟩

theorem computed_weight {p : SignerPolicy.Policy} {accounts : BridgeSigners.Accounts}
    {e : BridgeWitness.Env} {rs : List Nat} {vs : List BridgeWitness.Vote}
    (row : e = BridgeSigners.env accounts p) (good : SignerPolicy.Good i.door p)
    (nd : BridgeWitness.Unique vs) (eligible : ∀ vote ∈ vs, Eligible e vote)
    (quorum : Quorum e vs rs) :
    vs.length ≤ 32 ∧ p.quorum.toNat ≤ BridgeWitness.total e vs ∧
    BridgeWitness.total e vs < 2^32 ∧ rs = vs.map BridgeWitness.Vote.reward := by
  subst e
  have limit := BridgeSigners.clean_limit good nd eligible
  have bound := BridgeSigners.bounded accounts p
  have slots : vs.length ≤ 257 := by omega
  have ok := (BridgeWitness.quorum_exact bound slots).mp quorum
  exact ⟨limit,ok.1,BridgeWitness.width bound slots,ok.2⟩

end XRPL.BridgeSource
