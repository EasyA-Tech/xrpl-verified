import PayExecute

/-! Relate the already measured execution to the earlier abstract
    scheduling/closing relation for both possible receipts. -/
namespace XRPL.PaySchedule
open SHAMap Pipeline Settlement Routing
open StoredPayment (Crypto Accepted derived initial)
open RootCodec (Row project)
open PaymentPacket (Packet)
open SHAHalf (hash)
open StoredPolicy (Fees)
open Activation (Rules)
open PayDispatch (blocked code)
open PayExecute (receipt)
open scoped Classical
noncomputable section Schedule

def flags (c : PayInput.Case) : Flags := ⟨blocked c,false,false,false,false,false,false,true⟩
def items (c : PayInput.Case) (bs : List Nat) : List Closure.Item := [⟨bs,flags c⟩]
def input (rules : Rules) (e : Crypto) (parent : Finality.Header) (t : Tree)
    (p : Packet) (x y : Row) := PayInput.load (fun _ => none) rules e parent t p x y

variable {e : Crypto} {f : Fees} {t : Tree} {parent : Finality.Header}
  {bs : List Nat} {p : Packet} {x y : Row} {clock : Seal.Timing}
  {c : PayInput.Case} {rules : Rules}

theorem schedule (c : PayInput.Case) (bs : List Nat) :
    RootSeal.schedule (items c bs) = items c bs := by
  unfold items flags
  cases blocked c <;> rfl

theorem mirror (ok : Accepted e f parent t bs p x y) (canon : Mutation.canonical t)
    (same : c.p = p) :
    RootView.Mirror (derived e f t) hash (parent.seq.val+1)
      [receipt c] (initial e parent p x y) t := by
  have m := StoredPayment.mirror ok canon
  have watch (n : Nat) (mem : RootView.watched [receipt c] n) : RootView.watched [.paid p] n := by
    obtain ⟨r,hr,h⟩ := mem
    obtain rfl := List.mem_singleton.mp hr
    unfold RootView.touches at h
    rw [PayExecute.packet,same] at h
    exact ⟨_,List.mem_cons_self,h⟩
  refine ⟨m.abstractOk,m.storedOk,fun n hn => m.agree n (watch n hn),
    fun n hn => m.name n (watch n hn),?_⟩
  intro n hn a ha r hr
  obtain rfl := List.mem_singleton.mp hr
  rw [PayExecute.txID,PayExecute.id,same]
  exact m.history n (watch n hn) a ha _ List.mem_cons_self

theorem allow (ok : Accepted e f parent t bs p x y) :
    ∃ a b, Inputs (derived e f t) (initial e parent p x y) bs p a b ∧
      localResult (derived e f t) (initial e parent p x y) p a b = .success ∧
      p.fee ≤ a.balance := by
  obtain ⟨canonical,snap⟩ := StoredPayment.snapshot ok
  have cc : CodecOK (StoredPayment.base e) :=
    ⟨PipelineWitness.codec.inverse,PipelineWitness.codec.canonical⟩
  obtain ⟨next,ap⟩ := (StoredPolicy.step_iff (f := f) (h := hash)
    cc canonical ok.valid snap).mpr ok.admitted
  have done : step (derived e f t) (initial e parent p x y) bs = some (p,next) := by
    rw [ok.wire]
    exact ap
  obtain ⟨a,b,app⟩ := (Pipeline.step_iff ..).mp done
  have inputs := inputs_of_payment app
  have good := (step_iff_success (StoredPayment.codec ..) canonical inputs).mpr ⟨_,done⟩
  refine ⟨a,b,inputs,good,?_⟩
  have funds := (local_success.mp good).1
  have amount := (PayInput.accepted (fun _ => none) ⟨[],[]⟩ ok).amount
  change 0 < p.amount at amount
  omega

theorem scheduled (ok : Accepted e f parent t bs p x y) (same : c.p = p) :
    ∃ next, Closure.run (derived e f t) (initial e parent p x y)
      (RootSeal.schedule (items c bs)) = some ([receipt c],next) := by
  obtain ⟨a,b,h,good,funds⟩ := allow ok
  let d := select .success (flags c)
  have dec : dispatch (derived e f t) (initial e parent p x y) bs (flags c) = some d :=
    (dispatch_iff ..).mpr ⟨p,a,b,h,by rw [good]⟩
  have out := Routing.outcome (StoredPayment.codec ..) (StoredPayment.snapshot ok).1
    h (flags c) (initial e parent p x y)
  dsimp only at out
  rw [good] at out
  have chosen : predicted p a d = some (receipt c) := by
    unfold PayExecute.receipt d flags
    rw [same]
    cases blocked c
    · rfl
    change some (Receipt.charged p (min p.fee a.balance)) = some (.charged p p.fee)
    rw [show min p.fee a.balance = p.fee by omega]
  obtain ⟨next,paid⟩ := fst_some.mpr (out.trans chosen)
  refine ⟨next,?_⟩
  rw [schedule,items,Closure.included (x := ⟨bs,flags c⟩) dec paid]
  rfl

theorem soft_code {policy : Policy} {s u : State} {xs : List Record.Candidate}
    {ms : List Record.Mark}
    (log : Record.Log policy s xs ms u) (one : xs.map Record.item = items c bs)
    (yes : blocked c = true) :
    ∀ m ∈ ms, m.code = 147 := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨head,tail⟩ := List.cons.inj one
    obtain rfl := List.map_eq_nil_iff.mp tail
    have measured : Record.observations x = flags c := congrArg Closure.Item.observations head
    cases log with
    | skip _ rest => cases rest; simp
    | keep _ _ rest =>
      cases rest
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      simp [Record.mark,measured,flags,yes,contractCode,eligible,resetOK]

def Closed (rules : Rules) (e : Crypto) (f : Fees) (parent : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) (p : Packet) (x y : Row)
    (edits : List Mutation.Edit) (ms : List Record.Mark) (b : Seal.Block) : Prop :=
  let z := input rules e parent t p x y
  ∃ u, RootSeal.Closed (derived e f t) hash parent clock (initial e parent p x y) t
    (items z bs) [receipt z] u edits ms b

variable {ms : List Record.Mark} {b : Seal.Block} {edits : List Mutation.Edit}

theorem codes (cl : Closed rules e f parent clock t bs p x y edits ms b) :
    ∀ m ∈ ms, (code (input rules e parent t p x y)).toNat = m.code := by
  let z := input rules e parent t p x y
  obtain ⟨u,closed⟩ := cl
  obtain ⟨xs,log,one,_⟩ := closed.log
  rw [schedule] at one
  intro m hm
  change (code z).toNat = m.code
  cases h : blocked z
  · have good := (Record.valid_marks (StoredPayment.codec ..) closed.start.abstractOk log m hm).1
    have eq := List.mem_map_of_mem (f := Record.Mark.receipt) hm
    rw [closed.receipts] at eq
    have val : m.receipt = receipt z := List.mem_singleton.mp eq
    rw [val,PayExecute.receipt,if_neg (by simp [h])] at good
    rw [code,if_neg (by simp [h])]
    exact (show m.code = 0 from good).symm
  rw [code,if_pos h]
  exact (soft_code log one h m hm).symm

theorem construct (rules : Rules) (ok : Accepted e f parent t bs p x y)
    (stored : Mutation.canonical t) (digest : parent.state = root hash t)
    (ready : Mutation.ready t edits) (sep : Seal.separate (derived e f t) edits)
    (clock : Seal.Timing) :
    ∃ ms b, Closed rules e f parent clock t bs p x y edits ms b := by
  let z := input rules e parent t p x y
  obtain ⟨u,run⟩ := scheduled (c := z) ok rfl
  have start : History.Represents hash parent ⟨t,(initial e parent p x y).supply⟩ :=
    ⟨stored,digest,rfl⟩
  have ids : TxMap.IDs hash [receipt z] := by
    intro r hr q hq _
    rw [List.mem_singleton.mp hr,List.mem_singleton.mp hq]
  obtain ⟨marks,block,cl⟩ := RootSeal.construct (StoredPayment.codec ..) start ok.limits.width
    (mirror (c := z) ok stored rfl) run (by simp) ids ready sep clock
  exact ⟨marks,block,u,cl⟩

end Schedule

end XRPL.PaySchedule
