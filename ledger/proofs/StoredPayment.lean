import LocalPayment
import RootExample
import RootBuilder
import StoredPolicy
import SkipClose

/-! Executable selection of one paid receipt from packet bytes and a stored
    snapshot. The signature and signer functions are explicit inputs. -/
namespace XRPL.StoredPayment
open SHAMap Pipeline Settlement RootEffects
open RootCodec (Row project)
open PaymentPacket (Packet)
open SHAHalf (hash)
open StoredPolicy (Fees)

structure Crypto where
  index : Nat → Key
  signer : List Nat → Nat
  verify : List Nat → List Nat → List Nat → Bool

def deposit (f : Fees) (t : Tree) (p : Packet) (y : Row) : Bool :=
  decide (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) ||
  !StoredPolicy.restricted y ||
  (TreeUpdate.get t (StoredPolicy.preauthKey hash p.src p.dst)).isSome

def gates (c : Crypto) (f : Fees) (t : Tree) (p : Packet) (x y : Row) : Bool :=
  c.verify p.key p.sig (PaymentPacket.signingBytes p) &&
  !StoredPolicy.disabled x && (p.src == c.signer p.key) &&
  (p.seq == x.sequence) && decide (p.seq + 1 < 2^32) &&
  !StoredPolicy.tagRequired y && deposit f t p y &&
  decide (p.amount + max (StoredPolicy.reserve f x) p.fee ≤ x.balance)

def bounds (parent : Finality.Header) (p : Packet) (x y : Row) : Bool :=
  let id := TxMap.txID hash (.paid p)
  let next := parent.seq.val + 1
  decide (next < 256^4) && decide (parent.drops.val ≤ Accounting.cap) &&
  decide (x.balance + y.balance ≤ (parent.drops.val : Int)) &&
  (x.address == p.src) && (y.address == p.dst) &&
  !RootMachine.conflict x id next && !RootMachine.conflict y id next

def check (c : Crypto) (f : Fees) (parent : Finality.Header) (t : Tree) (bs : List Nat) :
    Option (Packet × Row × Row) := do
  let p ← LocalPayment.checked bs
  let x ← TreeUpdate.getRow t (c.index p.src)
  let y ← TreeUpdate.getRow t (c.index p.dst)
  if bounds parent p x y && gates c f t p x y then some (p,x,y) else none

def build (c : Crypto) (f : Fees) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) := do
  let (p,_,_) ← check c f parent t bs
  RootBuilder.build parent clock t [.paid p] (fun _ => 0)

def history (c : Crypto) (f : Fees) (parent : Finality.Header) (clock : Seal.Timing)
    (t : Tree) (bs : List Nat) (old hist : Option SkipEntry.Row) :
    Option (List Record.Mark × Seal.Block) := do
  let (p,_,_) ← check c f parent t bs
  SkipClose.build parent clock t [.paid p] (fun _ => 0) old hist

open scoped Classical
noncomputable section

def base (c : Crypto) : Policy :=
  {PipelineWitness.policy with key := c.index, signer := c.signer, verify := c.verify}

def derived (c : Crypto) (f : Fees) (t : Tree) :=
  StoredPolicy.policy (base c) f hash t

def initial (c : Crypto) (parent : Finality.Header) (p : Packet) (x y : Row) : State :=
  ⟨TreeUpdate.pair (c.index p.src) (AccountJournal.witness (c.index p.src) (project x))
    (c.index p.dst) (AccountJournal.witness (c.index p.dst) (project y)),parent.drops.val⟩

structure Limits (parent : Finality.Header) (p : Packet) (x y : Row) : Prop where
  width : parent.seq.val + 1 < 256^4
  cap : (parent.drops.val : Int) ≤ Accounting.cap
  total : x.balance + y.balance ≤ (parent.drops.val : Int)
  source : x.address = p.src
  dest : y.address = p.dst
  srcThread : Compatible x (TxMap.txID hash (.paid p)) (parent.seq.val+1)
  dstThread : Compatible y (TxMap.txID hash (.paid p)) (parent.seq.val+1)

structure Accepted (c : Crypto) (f : Fees) (parent : Finality.Header) (t : Tree)
    (bs : List Nat) (p : Packet) (x y : Row) : Prop where
  valid : PaymentPacket.Valid p
  wire : bs = PaymentPacket.encode p
  src : RootView.read t (c.index p.src) = some x
  dst : RootView.read t (c.index p.dst) = some y
  limits : Limits parent p x y
  admitted : StoredPolicy.admitted (base c) f hash t p x y

variable {c : Crypto} {f : Fees} {t : Tree} {parent : Finality.Header}
  {bs : List Nat} {p : Packet} {x y : Row} {s u : State} {clock : Seal.Timing}

theorem codec (c : Crypto) (f : Fees) (t : Tree) : CodecOK (derived c f t) :=
  ⟨PipelineWitness.codec.inverse,PipelineWitness.codec.canonical⟩

theorem deposit_iff : deposit f t p y = true ↔ StoredPolicy.deposit f hash t p y := by
  simp only [deposit,StoredPolicy.deposit,TreeUpdate.get_eq,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,Option.isSome_iff_exists,or_assoc]

theorem gates_iff : gates c f t p x y = true ↔ StoredPolicy.admitted (base c) f hash t p x y := by
  simp only [gates,StoredPolicy.admitted,base,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,decide_eq_true_eq,deposit_iff,StoredPolicy.funded,and_assoc]

theorem compatible (r : Row) (id : Digest) (height : Nat) :
    (!RootMachine.conflict r id height) = true ↔ Compatible r id height := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,RootMachine.conflict_iff]
  exact ⟨Classical.byContradiction,fun a n => n a⟩

theorem row (t : Tree) (k : Key) : TreeUpdate.getRow t k = RootView.read t k := by
  rw [TreeUpdate.getRow,TreeUpdate.get_eq,RootView.read]

theorem bounds_iff : bounds parent p x y = true ↔ Limits parent p x y := by
  simp only [bounds,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,compatible,and_assoc]
  constructor
  · rintro ⟨a,b,d,e,g,h,i⟩
    exact ⟨a,b,d,e,g,h,i⟩
  intro ok
  exact ⟨ok.width,ok.cap,ok.total,ok.source,ok.dest,ok.srcThread,ok.dstThread⟩

theorem check_iff : check c f parent t bs = some (p,x,y) ↔ Accepted c f parent t bs p x y := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some,row]
  constructor
  · rintro ⟨a,ha,b,hb,d,hd,hit⟩
    split at hit
    · rename_i good
      cases hit
      rw [Bool.and_eq_true,bounds_iff,gates_iff] at good
      obtain ⟨v,wire⟩ := (LocalPayment.checked_iff ..).mp ha
      exact ⟨v,wire,hb,hd,good.1,good.2⟩
    contradiction
  intro ok
  exact ⟨p,(LocalPayment.checked_iff ..).mpr ⟨ok.valid,ok.wire⟩,x,ok.src,y,ok.dst,
    by simp [bounds_iff.mpr ok.limits,gates_iff.mpr ok.admitted]⟩

theorem apart (ok : Accepted c f parent t bs p x y) : c.index p.src ≠ c.index p.dst := by
  intro eq
  have src := ok.src
  rw [eq,ok.dst] at src
  have eq' := Option.some.inj src
  exact ok.valid.distinct (ok.limits.source.symm.trans
    ((congrArg Row.address eq'.symm).trans ok.limits.dest))

theorem snapshot (ok : Accepted c f parent t bs p x y) :
    Mutation.canonical (initial c parent p x y).tree ∧
    StoredPolicy.Snapshot (base c) (initial c parent p x y) t p x y := by
  obtain ⟨canonical,left,right⟩ := TreeUpdate.pair_ok (apart ok)
    (AccountJournal.witness (c.index p.src) (project x))
    (AccountJournal.witness (c.index p.dst) (project y))
  rw [TreeUpdate.get_eq] at left right
  have good : CodecOK (base c) := ⟨PipelineWitness.codec.inverse,PipelineWitness.codec.canonical⟩
  exact ⟨canonical,ok.src,ok.dst,ok.limits.source,ok.limits.dest,
    (read_iff good ..).mpr left,(read_iff good ..).mpr right,ok.limits.total,ok.limits.cap⟩

theorem mirror (ok : Accepted c f parent t bs p x y) (stored : Mutation.canonical t) :
    RootView.Mirror (derived c f t) hash (parent.seq.val + 1)
      [.paid p] (initial c parent p x y) t := by
  obtain ⟨canonical,snap⟩ := snapshot ok
  have sides (n : Nat) (see : RootView.watched [.paid p] n) : n = p.src ∨ n = p.dst := by
    obtain ⟨r,mem,eq⟩ := see
    obtain rfl := List.mem_singleton.mp mem
    exact eq
  refine ⟨canonical,stored,?_,?_,?_⟩
  · intro n see
    change readAt (base c) _ (c.index n) = (RootView.read _ (c.index n)).map project
    rcases sides n see with rfl | rfl
    · rw [ok.src]
      exact snap.left
    rw [ok.dst]
    exact snap.right
  · intro n see a ha
    change RootView.read _ (c.index n) = some a at ha
    rcases sides n see with rfl | rfl
    · obtain rfl := Option.some.inj (ok.src.symm.trans ha)
      exact ok.limits.source
    obtain rfl := Option.some.inj (ok.dst.symm.trans ha)
    exact ok.limits.dest
  · intro n see a ha q hq
    obtain rfl := List.mem_singleton.mp hq
    change RootView.read _ (c.index n) = some a at ha
    rcases sides n see with rfl | rfl
    · obtain rfl := Option.some.inj (ok.src.symm.trans ha)
      exact ok.limits.srcThread
    obtain rfl := Option.some.inj (ok.dst.symm.trans ha)
    exact ok.limits.dstThread

theorem scheduled (ok : Accepted c f parent t bs p x y) :
    ∃ next, Closure.run (derived c f t) (initial c parent p x y)
      (RootSeal.schedule [⟨bs,RootExample.normal⟩]) = some ([.paid p],next) := by
  obtain ⟨canonical,snap⟩ := snapshot ok
  have cc : CodecOK (base c) := ⟨PipelineWitness.codec.inverse,PipelineWitness.codec.canonical⟩
  obtain ⟨next,ap⟩ := (StoredPolicy.step_iff (f := f) (h := hash) cc canonical ok.valid snap).mpr ok.admitted
  change step (derived c f t) _ _ = some (p,next) at ap
  have done : step (derived c f t) (initial c parent p x y) bs = some (p,next) := by
    rw [ok.wire]
    exact ap
  obtain ⟨a,b,app⟩ := (Pipeline.step_iff ..).mp done
  have inputs := Routing.inputs_of_payment app
  have good := (Routing.step_iff_success (codec ..) canonical inputs).mpr ⟨_,done⟩
  have dec : Routing.dispatch (derived c f t) (initial c parent p x y) bs RootExample.normal =
      some .payment := by
    apply (Routing.dispatch_iff ..).mpr
    refine ⟨p,a,b,inputs,?_⟩
    rw [good]
    rfl
  have tries : attempt (derived c f t) (initial c parent p x y)
      (Routing.routed bs .payment (initial c parent p x y)) = some (.paid p,next) := by
    simp [attempt,Routing.routed,Routing.Decision.route,done]
  refine ⟨next,?_⟩
  change Closure.run _ _ [⟨bs,RootExample.normal⟩] = _
  rw [Closure.included (x := ⟨bs,RootExample.normal⟩) dec tries]
  rfl

def Closed (c : Crypto) (f : Fees) (parent : Finality.Header) (clock : Seal.Timing) (t : Tree)
    (bs : List Nat) (p : Packet) (x y : Row) (edits : List Mutation.Edit)
    (ms : List Record.Mark) (b : Seal.Block) : Prop :=
  ∃ u, RootSeal.Closed (derived c f t) hash parent clock (initial c parent p x y) t
    [⟨bs,RootExample.normal⟩] [.paid p] u edits ms b

variable {ms : List Record.Mark} {b : Seal.Block} {edits : List Mutation.Edit}

theorem result (closed : Closed c f parent clock t bs p x y edits ms b) :
    ∀ z ∈ ms, 0 = z.code := by
  obtain ⟨u,cl⟩ := closed
  obtain ⟨_,log,_⟩ := cl.log
  intro z hz
  have code := (Record.valid_marks (codec ..) cl.start.abstractOk log z hz).1
  have member := List.mem_map_of_mem (f := Record.Mark.receipt) hz
  rw [cl.receipts] at member
  rw [List.mem_singleton.mp member] at code
  exact (show z.code = 0 from code).symm

theorem ids (p : Packet) : TxMap.IDs hash [.paid p] := by
  intro r hr q hq _
  rw [List.mem_singleton.mp hr,List.mem_singleton.mp hq]

theorem construct (real : c.index = SHAHalf.accountKey) (ok : Accepted c f parent t bs p x y)
    (stored : Mutation.canonical t) (rootOk : parent.state = root hash t)
    (clock : Seal.Timing) :
    ∃ ms b, Closed c f parent clock t bs p x y [] ms b ∧
      build c f parent clock t bs = some (ms,b) := by
  obtain ⟨next,run⟩ := scheduled ok
  have start : History.Represents hash parent ⟨t,(initial c parent p x y).supply⟩ :=
    ⟨stored,rootOk,rfl⟩
  obtain ⟨marks,block,cl⟩ := RootSeal.construct (codec ..) start ok.limits.width
    (mirror ok stored) run (by simp) (ids p)
    (by simp [Mutation.ready] : Mutation.ready t []) (by simp [Seal.separate]) clock
  have closed : Closed c f parent clock t bs p x y [] marks block := ⟨_,cl⟩
  refine ⟨marks,block,closed,?_⟩
  rw [build,check_iff.mpr ok]
  change RootBuilder.build parent clock t [.paid p] _ = _
  exact RootBuilder.replay_codes cl real (fun _ => 0) (result closed)

theorem build_iff (real : c.index = SHAHalf.accountKey)
    (stored : Mutation.canonical t) (rootOk : parent.state = root hash t) :
    build c f parent clock t bs = some (ms,b) ↔
      ∃ p x y, Accepted c f parent t bs p x y ∧
        Closed c f parent clock t bs p x y [] ms b := by
  constructor
  · intro success
    cases hit : check c f parent t bs with
    | none => simp [build,hit] at success
    | some a =>
      obtain ⟨p,x,y⟩ := a
      have ok := check_iff.mp hit
      obtain ⟨ns,w,closed,done⟩ := construct real ok stored rootOk clock
      cases Option.some.inj (done.symm.trans success)
      exact ⟨p,x,y,ok,closed⟩
  rintro ⟨p,x,y,ok,closed⟩
  have code := result closed
  obtain ⟨_,cl⟩ := closed
  rw [build,check_iff.mpr ok]
  exact RootBuilder.replay_codes cl real (fun _ => 0) code

theorem with_history (real : c.index = SHAHalf.accountKey)
    (ok : Accepted c f parent t bs p x y) (stored : Mutation.canonical t)
    (rootOk : parent.state = root hash t) (clock : Seal.Timing) {old hist : Option SkipEntry.Row}
    (present : SkipClose.present t hash parent.seq.val old hist = true)
    (disjoint : Seal.separate (derived c f t) (SkipClose.plan hash parent old hist)) :
    ∃ ms b, Closed c f parent clock t bs p x y (SkipClose.plan hash parent old hist) ms b ∧
      history c f parent clock t bs old hist = some (ms,b) := by
  obtain ⟨next,run⟩ := scheduled ok
  have start : History.Represents hash parent ⟨t,(initial c parent p x y).supply⟩ :=
    ⟨stored,rootOk,rfl⟩
  obtain ⟨marks,block,cl⟩ := RootSeal.construct (codec ..) start ok.limits.width
    (mirror ok stored) run (by simp) (ids p) (SkipClose.ready_plan present) disjoint clock
  have closed : Closed c f parent clock t bs p x y (SkipClose.plan hash parent old hist) marks block :=
    ⟨_,cl⟩
  refine ⟨marks,block,closed,?_⟩
  rw [history,check_iff.mpr ok]
  exact SkipClose.rebuild cl real present (fun _ => 0) (result closed)

theorem history_iff (real : c.index = SHAHalf.accountKey)
    (stored : Mutation.canonical t) (rootOk : parent.state = root hash t)
    {old hist : Option SkipEntry.Row}
    (present : SkipClose.present t hash parent.seq.val old hist = true)
    (disjoint : Seal.separate (derived c f t) (SkipClose.plan hash parent old hist)) :
    history c f parent clock t bs old hist = some (ms,b) ↔
      ∃ p x y, Accepted c f parent t bs p x y ∧
        Closed c f parent clock t bs p x y (SkipClose.plan hash parent old hist) ms b := by
  constructor
  · intro success
    cases hit : check c f parent t bs with
    | none => simp [history,hit] at success
    | some a =>
      obtain ⟨p,x,y⟩ := a
      have ok := check_iff.mp hit
      obtain ⟨ns,w,closed,done⟩ := with_history real ok stored rootOk clock present disjoint
      cases Option.some.inj (done.symm.trans success)
      exact ⟨p,x,y,ok,closed⟩
  rintro ⟨p,x,y,ok,closed⟩
  have code := result closed
  obtain ⟨_,cl⟩ := closed
  rw [history,check_iff.mpr ok]
  exact SkipClose.rebuild cl real present (fun _ => 0) code

theorem header (closed : Closed c f parent clock t bs p x y edits ms b) :
    Finality.linked hash b.header [parent] ∧
    (b.header.drops.val : Int) + p.fee = (parent.drops.val : Int) ∧
    ms.length = 1 ∧ ∀ z ∈ ms, z.receipt = .paid p ∧ z.code = 0 := by
  have code := result closed
  obtain ⟨u,cl⟩ := closed
  have h := RootSeal.header_accounting cl
  refine ⟨h.1,by simpa [fee] using h.2.1,?_,?_⟩
  · simpa using congrArg List.length cl.receipts
  intro z hz
  have member := List.mem_map_of_mem (f := Record.Mark.receipt) hz
  rw [cl.receipts] at member
  exact ⟨List.mem_singleton.mp member,(code _ hz).symm⟩

end
end XRPL.StoredPayment
