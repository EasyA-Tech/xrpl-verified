import BridgePosted
import BridgeSignature
import BridgeShare

/-! A sequence of single-vote account-creation transactions on one native
    bridge. Feed each returned row and pending window into the next step.
    Inputs supply signed message fields and read-only helper results. -/
namespace XRPL.BridgeSeries
open BridgeWindow (Edit Slots State Trace)
open BridgeSetup (Spec Row Store)
open BridgeArrival (Env World Request)
open BridgeSignature (Envelope Accepted)
open SignedClose (Primitives)
open BridgeTransfer (Accounts total)

structure View where
  row : Row
  slots : Slots
  accounts : Accounts

structure Item where
  count : Nat
  signer : Nat
  recipient : Nat
  source : Nat
  locking : Bool
  destination : Nat
  amount : Int
  reward : Int
  key : List Nat
  signature : List Nat
  reads : Env
  mptV2 : Bool

def initial (r : Row) (accounts : Accounts) : View := ⟨r,fun _ => none,accounts⟩

def world (v : View) : World := ⟨⟨v.row.claimCount,v.slots⟩,v.accounts⟩

def store (v : View) : Store :=
  BridgeSetup.write (fun _ => none) (BridgeSetup.localKey v.row.spec v.row.account) v.row

def native (b : Spec) := b.lockIssue.currency = 0 ∧ b.issueIssue.currency = 0

def request (q : Primitives) (b : Spec) (x : Item) : Request :=
  ⟨b,x.count,x.signer,q.account x.key,x.recipient,x.locking,x.destination,x.amount,x.reward⟩

def envelope (b : Spec) (x : Item) : Envelope :=
  ⟨⟨x.count,x.amount,.create x.reward x.destination,
    ⟨x.source,x.recipient,x.locking,some b.locking,some b.issuing⟩⟩,x.signer,x.key,x.signature⟩

def env (q : Primitives) (b : Spec) (x : Item) : Env :=
  {x.reads with facts := BridgeSignature.facts q (envelope b x),split := BridgeShare.divide x.mptV2}

def result (q : Primitives) (v : View) (x : Item) :=
  BridgeArrival.attempt (env q v.row.spec x) (store v) (world v) (request q v.row.spec x)

def commit (v : View) (s : World) : View :=
  ⟨{v.row with claimCount := s.window.cursor},s.window.slots,s.accounts⟩

def exec (q : Primitives) (v : View) (x : Item) : Edit × View :=
  let out := BridgeArrival.publish (world v) (result q v x)
  ⟨out.1,commit v out.2⟩

def run (q : Primitives) (v : View) : List Item → List Edit × View
  | [] => ([],v)
  | x::xs =>
    let out := exec q v x
    let tail := run q out.2 xs
    (out.1::tail.1,tail.2)

variable {q : Primitives} {b : Spec} {v w : View} {x : Item} {xs : List Item} {ev : Edit}
  {u : World} {r : Row} {rs ks : List Nat} {k root : Nat}

theorem read (v : View) : BridgeSetup.read (store v) v.row.spec = some v.row := by
  refine BridgeSetup.read_iff.mpr ⟨rfl,?_⟩
  simp only [store,BridgeSetup.localKey]
  cases v.row.account == v.row.spec.locking with
  | true => exact .inl (BridgeSetup.write_here ..)
  | false =>
    by_cases same : BridgeSetup.key v.row.spec true = BridgeSetup.key v.row.spec false
    · exact .inl (by rw [same,BridgeSetup.write_here])
    exact .inr ⟨by rw [BridgeSetup.readAt,BridgeSetup.write_else same]; rfl,BridgeSetup.write_here ..⟩

theorem vote (q : Primitives) (b : Spec) (x : Item) :
    BridgeArrival.vote (request q b x) = BridgeSignature.vote q (envelope b x) := rfl

theorem flight (q : Primitives) (x : Item) (n : native b) :
    BridgeArrival.flight (env q b x) (request q b x) =
      BridgeSignature.check x.reads.cleanup q (envelope b x) := by
  have currency : (BridgeSetup.issue b x.locking).currency = 0 := by
    cases x.locking <;> simp [BridgeSetup.issue,n.1,n.2]
  simp only [BridgeArrival.flight,BridgeArrival.facts,vote,BridgeSignature.check,env,
    request,currency]; rfl

theorem signed (n : native v.row.spec) (pub : FlightKey.Bytes x.key)
    (sig : FlightKey.Bytes x.signature) (ok : result q v x = .ok (ev,u)) :
    Accepted x.reads.cleanup q (envelope v.row.spec x) ∧
    BridgeWitness.Eligible x.reads.witnesses (BridgeSignature.vote q (envelope v.row.spec x)) ∧
    BridgeSetup.door v.row.spec (!x.locking) = v.row.account ∧
    v.row.claimCount < x.count ∧ x.count < v.row.claimCount + 128 ∧ x.count < 2^64 := by
  have h := (BridgeArrival.attempt_iff.mp ok).1
  rw [flight _ _ n] at h
  obtain ⟨r,ready,_⟩ := BridgeArrival.certified.mp ok
  have eq : r = v.row := Option.some.inj (ready.found.symm.trans (read v))
  subst r
  obtain ⟨room,lo,hi⟩ := BridgeWindow.range_iff.mp ready.window
  exact ⟨(BridgeSignature.check_iff (x := envelope v.row.spec x) pub sig).mp h,
    ready.authorized,BridgeSetup.side_door ready.source,lo,hi,Nat.lt_trans hi room⟩

theorem raw_step (q : Primitives) (v : View) (x : Item) :
    BridgeWindow.Step (world v).window (exec q v x).1 (world (exec q v x).2).window :=
  BridgeArrival.step (env q v.row.spec x) (store v) (world v) (request q v.row.spec x)

theorem trace (q : Primitives) (v : View) (xs : List Item) :
    Trace (world v).window (run q v xs).1 (world (run q v xs).2).window := by
  induction xs generalizing v with
  | nil => exact .nil _
  | cons a _ ih => exact .cons (raw_step q v a) (ih _)

theorem rollback {err : Int} (no : result q v x = .error err) :
    exec q v x = (.skip,v) := by rw [exec,no]; rfl

theorem row (q : Primitives) (v : View) (xs : List Item) :
    (run q v xs).2.row = {v.row with claimCount := (run q v xs).2.row.claimCount} := by
  induction xs generalizing v with
  | nil => rfl
  | cons a _ ih => exact ih (exec q v a).2

theorem sound (q : Primitives) (xs : List Item) (old : BridgeSetup.Sound root v.row)
    (ok : BridgeWindow.Valid (world v).window) :
    BridgeSetup.Sound root (run q v xs).2.row ∧
    BridgeWindow.Valid (world (run q v xs).2).window := by
  have h := BridgeWindow.valid ok (trace q v xs)
  refine ⟨?_,h⟩
  rw [row]
  obtain ⟨a,b,c,d,e,f,g,j,_⟩ := old
  exact ⟨a,b,c,d,e,f,g,j,h.1⟩

theorem start (q : Primitives) (xs : List Item) {site : BridgeSetup.Site}
    {s : Store} {c : BridgeSetup.Create} (ok : BridgeSetup.create site s c = .ok r)
    (accounts : Accounts) :
    let out := run q (initial r accounts) xs
    BridgeSetup.Sound site.root out.2.row ∧ BridgeWindow.Valid (world out.2).window ∧
    out.1.filterMap BridgeWindow.consumed = List.range' 1 out.2.row.claimCount := by
  obtain ⟨old,_,_,cursor,_⟩ := BridgeSetup.initialized ok
  have begin : BridgeWindow.Valid (world (initial r accounts)).window := by
    simp [BridgeWindow.Valid,world,initial,cursor]
  obtain ⟨valid,eq⟩ := sound q xs old begin
  refine ⟨valid,eq,?_⟩
  have ord := BridgeWindow.order (trace q (initial r accounts) xs)
  change _ = List.range' (r.claimCount+1)
    ((run q (initial r accounts) xs).2.row.claimCount-r.claimCount) at ord
  simpa only [cursor,Nat.zero_add,Nat.sub_zero] using ord

def Covers (keys : List Nat) (q : Primitives) (v : View) : List Item → Prop
  | [] => True
  | x::xs =>
    BridgePosted.Covers keys (env q v.row.spec x) (store v) (world v) (request q v.row.spec x) ∧
    Covers keys q (exec q v x).2 xs

theorem conserved (nd : ks.Nodup) (cover : Covers ks q v xs) :
    total (run q v xs).2.accounts ks = total v.accounts ks := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨one,more⟩ := cover
    exact (ih more).trans (BridgePosted.conserved nd one)

theorem once (q : Primitives) (v : View) (xs ys : List Item)
    (mem : k ∈ (run q v xs).1.filterMap BridgeWindow.consumed) :
    let tip := (run q v xs).2
    let last := run q tip ys
    BridgeWindow.gate tip.row.claimCount k = 181 ∧
    BridgeWindow.gate last.2.row.claimCount k = 181 ∧
    k ∉ last.1.filterMap BridgeWindow.consumed :=
  BridgeWindow.once (trace q v xs) (trace q _ ys) mem

end XRPL.BridgeSeries
