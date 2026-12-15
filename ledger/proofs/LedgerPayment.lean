import StoredPayment
import DepositEntry
import FeeSettings
import Activation

/-! Selection using the actual state digest, stored fee row, typed account
    preauthorization, fixed rule set and a supplied cryptographic interface. -/
namespace XRPL.LedgerPayment
open SHAMap AmendmentTable
open SHAHalf (hash accountKey)
open StoredPolicy (Fees)
open StoredPayment (Accepted Closed derived)
open PaymentPacket (Packet)
open RootCodec (Row)

structure Config where
  signer : List Nat → Nat
  verify : List Nat → List Nat → List Nat → Bool
  prior : FeeSettings.Schedule
  rules : Activation.Rules

def auth (c : Config) : StoredPayment.Crypto := ⟨accountKey,c.signer,c.verify⟩

def modern (c : Config) := Activation.enabled c.rules featureXRPFees.id
def smart (c : Config) := Activation.enabled c.rules featureSmartEscrow.id

def schedule (c : Config) (t : Tree) : Option Fees :=
  match TreeUpdate.get t (FeeSettings.key hash) with
  | none => FeeSettings.policyFees c.prior
  | some bytes => FeeSettings.extract (modern c) (smart c) c.prior bytes

def matchesRoot (parent : Finality.Header) (t : Tree) :=
  TreeUpdate.sameKey parent.state (SHAHalf.firstHalf (DigestBridge.stateRootBytes t))

def prepare (c : Config) (parent : Finality.Header) (t : Tree) (bs : List Nat) :
    Option (Fees × Packet × Row × Row) := do
  if !matchesRoot parent t then none else
    let f ← schedule c t
    let (p,x,y) ← StoredPayment.check (auth c) f parent t bs
    if DepositEntry.consistent hash t p.src p.dst then some (f,p,x,y) else none

def build (c : Config) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (_,p,_,_) ← prepare c parent t bs
  RootBuilder.build parent clock t [.paid p] (fun _ => 0)

def history (c : Config) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) (old hist : Option SkipEntry.Row) :
    Option (List Record.Mark × Seal.Block) := do
  let (_,p,_,_) ← prepare c parent t bs
  SkipClose.build parent clock t [.paid p] (fun _ => 0) old hist

structure Ready (c : Config) (parent : Finality.Header) (t : Tree) (bs : List Nat)
    (f : Fees) (p : Packet) (x y : Row) : Prop where
  digest : parent.state = root hash t
  fee : FeeSettings.read hash t (modern c) (smart c) c.prior = some f
  packet : Accepted (auth c) f parent t bs p x y
  typed : DepositEntry.WellTyped hash t p.src p.dst

variable {c : Config} {parent : Finality.Header} {t : Tree} {bs : List Nat}
  {f : Fees} {p : Packet} {x y : Row} {clock : Seal.Timing}
  {ms : List Record.Mark} {b : Seal.Block} {old hist : Option SkipEntry.Row}

theorem schedule_eq (c : Config) (t : Tree) :
    schedule c t = FeeSettings.read hash t (modern c) (smart c) c.prior := by
  rw [schedule,TreeUpdate.get_eq,FeeSettings.read]
  cases lookup (FeeSettings.key hash) 0 t <;> rfl

theorem matchesRoot_iff : matchesRoot parent t = true ↔ parent.state = root hash t := by
  rw [matchesRoot,TreeUpdate.sameKey_iff,DigestBridge.restore_state]

theorem prepare_iff : prepare c parent t bs = some (f,p,x,y) ↔ Ready c parent t bs f p x y := by
  constructor
  · intro hit
    unfold prepare at hit
    split at hit
    · contradiction
    rename_i equal
    simp at equal
    simp only [Option.bind_eq_bind,Option.bind_eq_some] at hit
    obtain ⟨a,fee,⟨q,s,d⟩,ok,done⟩ := hit
    split at done
    · rename_i typed
      cases done
      exact ⟨matchesRoot_iff.mp equal,by rwa [schedule_eq] at fee,StoredPayment.check_iff.mp ok,
        DepositEntry.consistent_iff.mp typed⟩
    contradiction
  intro ok
  simp only [prepare,matchesRoot_iff.mpr ok.digest,Bool.not_true,Bool.false_eq_true,if_false,
    schedule_eq,ok.fee,Option.bind_eq_bind,Option.some_bind,StoredPayment.check_iff.mpr ok.packet,
    DepositEntry.consistent_iff.mpr ok.typed,if_true]

theorem direct (c : Config) (p : Packet) :
    Activation.dispatch c.rules 0
      (Activation.paymentFields c.rules ((LocalPayment.structureOf p).map Nested.top)) =
        .proceed := by
  rw [Activation.payment_fields_iff,LocalPayment.same]
  simp [LocalPayment.skeleton,Nested.top]

theorem authorization (ok : Ready c parent t bs f p x y) :
    (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) ∨
    StoredPolicy.restricted y = false ∨
      ∃ a, DepositEntry.Valid a ∧ a.owner = p.dst ∧ a.authorize = p.src ∧
        lookup (StoredPolicy.preauthKey hash p.src p.dst) 0 t = some (DepositEntry.encode a) := by
  have authz := ok.packet.admitted.2.2.2.2.2.2.1
  rw [StoredPolicy.deposit] at authz
  rcases authz with bypass|unrestricted|⟨payload,hit⟩
  · exact Or.inl bypass
  · exact Or.inr (Or.inl unrestricted)
  obtain ⟨a,valid,owner,source,eq⟩ := ok.typed payload hit
  exact Or.inr (Or.inr ⟨a,valid,owner,source,by rwa [← eq]⟩)

theorem old_reserve (ok : Ready c parent t bs f p x y)
    {data : Blob} (entry : lookup (FeeSettings.key hash) 0 t = some data) :
    ∃ w s, FeeSettings.Valid w ∧ data = FeeSettings.encode w ∧
      FeeSettings.setup (modern c) (smart c) c.prior (some (FeeSettings.fields w)) = some s ∧
      p.amount + (s.reserve + s.increment * (x.owners : Int)) ≤ x.balance := by
  obtain ⟨w,s,v,enc,step,cost⟩ := FeeSettings.read_reserve entry ok.fee
  exact ⟨w,s,v,enc,step,by rw [← cost]; exact ok.packet.admitted.2.2.2.2.2.2.2.1⟩

theorem control (ok : Ready c parent t bs f p x y) :
    build c parent clock t bs = StoredPayment.build (auth c) f parent clock t bs := by
  rw [build,StoredPayment.build,prepare_iff.mpr ok,StoredPayment.check_iff.mpr ok.packet]
  rfl

theorem with_edits (ok : Ready c parent t bs f p x y) :
    history c parent clock t bs old hist =
      StoredPayment.history (auth c) f parent clock t bs old hist := by
  rw [history,StoredPayment.history,prepare_iff.mpr ok,StoredPayment.check_iff.mpr ok.packet]
  rfl

theorem projection (f : Nat → Key) (c : Config) :
    (StoredPayment.Crypto.mk f c.signer c.verify).index = f := rfl

theorem account_index (c : Config) : (auth c).index = accountKey :=
  projection accountKey c

theorem direct_flags (c : Config) (p : Packet) :
    Activation.direct c.rules false true ((LocalPayment.structureOf p).map Nested.top) = true :=
  Activation.minimal c.rules rfl

theorem build_iff (canon : Mutation.canonical t) : build c parent clock t bs = some (ms,b) ↔
    ∃ f p x y, Ready c parent t bs f p x y ∧
      Closed (auth c) f parent clock t bs p x y [] ms b := by
  constructor
  · intro done
    cases prepared : prepare c parent t bs with
    | none => simp [build,prepared] at done
    | some output =>
      obtain ⟨f,p,x,y⟩ := output
      have ok := prepare_iff.mp prepared
      rw [control ok] at done
      obtain ⟨ns,w,cl,hit⟩ := StoredPayment.construct (account_index c) ok.packet canon ok.digest clock
      cases Option.some.inj (hit.symm.trans done)
      exact ⟨_,_,_,_,ok,cl⟩
  rintro ⟨f,p,x,y,ok,cl⟩
  rw [control ok]
  exact (StoredPayment.build_iff (account_index c) canon ok.digest).mpr ⟨_,_,_,ok.packet,cl⟩

theorem history_iff (canon : Mutation.canonical t)
    (present : SkipClose.present t hash parent.seq.val old hist = true)
    (separate : ∀ f, Seal.separate (derived (auth c) f t) (SkipClose.plan hash parent old hist)) :
    history c parent clock t bs old hist = some (ms,b) ↔
      ∃ f p x y, Ready c parent t bs f p x y ∧
        Closed (auth c) f parent clock t bs p x y (SkipClose.plan hash parent old hist) ms b := by
  constructor
  · intro done
    cases prepared : prepare c parent t bs with
    | none => simp [history,prepared] at done
    | some output =>
      obtain ⟨f,p,x,y⟩ := output
      have ok := prepare_iff.mp prepared
      rw [with_edits ok] at done
      obtain ⟨ns,w,cl,hit⟩ :=
        StoredPayment.with_history (account_index c) ok.packet canon ok.digest clock present (separate f)
      cases Option.some.inj (hit.symm.trans done)
      exact ⟨_,_,_,_,ok,cl⟩
  rintro ⟨f,p,x,y,ok,cl⟩
  rw [with_edits ok]
  exact (StoredPayment.history_iff (account_index c) canon ok.digest present (separate f)).mpr
    ⟨_,_,_,ok.packet,cl⟩

end XRPL.LedgerPayment
