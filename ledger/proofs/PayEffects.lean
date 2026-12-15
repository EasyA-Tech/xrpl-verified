import PayInput
import RootUndo

/-! Conditional execution on the original required-field account tree.
    The dispatch decision determines whether the transfer is retained. -/
namespace XRPL.PayEffects
open SHAMap (Tree Digest Key lookup)
open PaymentPacket (Packet)
open RootCodec (Row Valid)
open StoredPayment (Crypto Accepted)
open StoredPolicy (Fees)
open Settlement (Receipt)
open RootEffects (sent received charged paymentChanges resetChanges)
open SHAHalf (hash)
open RootReplay (Changes put)

def receipt (p : Packet) (charge : Bool) : Receipt :=
  if charge then .charged p p.fee else .paid p

def id (p : Packet) : Digest := TxMap.txID hash (.paid p)

def sender (x : Row) (p : Packet) (height : Nat) (charge : Bool) :=
  if charge then charged x p p.fee (id p) height else sent x p (id p) height

def recipient (y : Row) (p : Packet) (height : Nat) (charge : Bool) :=
  if charge then y else received y p (id p) height

def expected (e : Crypto) (p : Packet) (x y : Row) (height : Nat) (charge : Bool) :=
  if charge then resetChanges (e.index p.src) x p p.fee (id p) height
  else paymentChanges (e.index p.src) (e.index p.dst) x y p (id p) height

def writes (e : Crypto) (p : Packet) (x y : Row) (height : Nat) (charge : Bool) :=
  if charge then [put (e.index p.src) (charged x p p.fee (id p) height)]
  else [put (e.index p.src) (sent x p (id p) height),
        put (e.index p.dst) (received y p (id p) height)]

def restore (e : Crypto) (p : Packet) (x y : Row) (charge : Bool) :=
  if charge then [put (e.index p.src) x]
  else [put (e.index p.dst) y, put (e.index p.src) x]

structure Result (e : Crypto) (parent : Finality.Header) (t : Tree) (p : Packet)
    (x y : Row) (charge : Bool) (u : Tree) (cs : Changes) : Prop where
  canonical : Mutation.canonical u
  changes : cs = expected e p x y (parent.seq.val+1) charge
  source : RootView.read u (e.index p.src) = some (sender x p (parent.seq.val+1) charge)
  dest : RootView.read u (e.index p.dst) = some (recipient y p (parent.seq.val+1) charge)
  frame : ∀ k, k ≠ e.index p.src → (charge = false → k ≠ e.index p.dst) →
    lookup k 0 u = lookup k 0 t
  commit : Mutation.commit t (writes e p x y (parent.seq.val+1) charge) = some u
  undo : Mutation.commit u (restore e p x y charge) = some t

variable {e : Crypto} {f : Fees} {parent : Finality.Header} {t u : Tree} {bs : List Nat}
  {p : Packet} {x y : Row} {charge : Bool} {cs : Changes}

theorem identifier (p : Packet) (charge : Bool) :
    TxMap.txID hash (receipt p charge) = id p := by cases charge <;> rfl

theorem compatible (h : Accepted e f parent t bs p x y) (charge : Bool) :
    RootEffects.Compatible x (TxMap.txID hash (receipt p charge)) (parent.seq.val+1) ∧
    RootEffects.Compatible y (TxMap.txID hash (receipt p charge)) (parent.seq.val+1) := by
  rw [identifier]
  exact ⟨h.limits.srcThread,h.limits.dstThread⟩

theorem valid (h : Accepted e f parent t bs p x y) (charge : Bool) :
    Valid (sender x p (parent.seq.val+1) charge) ∧
    Valid (recipient y p (parent.seq.val+1) charge) := by
  have ready := PayInput.accepted (fun _ => none) ⟨[],[]⟩ h
  obtain ⟨a,b,r⟩ := PayInput.writes ready
  have next {z : Row} (ok : Valid z) :
      Valid (RootEffects.thread z (id p) (parent.seq.val+1)) :=
    ⟨ok.address,ok.flags,ok.sequence,ok.owners,ok.balance,h.limits.width⟩
  cases charge
  · exact ⟨next a,next b⟩
  · exact ⟨next r,ready.oldB⟩

theorem apply_eq (h : Accepted e f parent t bs p x y) (charge : Bool) :
    RootMachine.effect e.index hash (parent.seq.val+1) t (receipt p charge) =
      (Mutation.commit t (writes e p x y (parent.seq.val+1) charge)).map
        (fun v => (v,expected e p x y (parent.seq.val+1) charge)) := by
  refine (RootMachine.effect_eq (StoredPayment.base e) hash _ _ _).trans ?_
  have ne := PayInput.distinct h
  obtain ⟨a,b⟩ := compatible h charge
  cases charge <;>
    simp only [RootReplay.applyOne,StoredPayment.base,receipt,Settlement.packet,writes,expected,
      Bool.false_eq_true,if_false,if_true,h.src,h.dst,Option.bind_eq_bind,Option.some_bind] at a b ⊢
  · simp [ne,h.limits.source,h.limits.dest,a,b,Option.map_eq_bind,id]
    rfl
  · simp [h.limits.source,a,Option.map_eq_bind,id]
    rfl

theorem total (can : Mutation.canonical t) (h : Accepted e f parent t bs p x y)
    (charge : Bool) :
    ∃ u cs, RootMachine.effect e.index hash (parent.seq.val+1) t (receipt p charge) =
      some (u,cs) ∧ Result e parent t p x y charge u cs := by
  have ne := PayInput.distinct h
  have a := (RootView.read_iff.mp h.src).2
  have b := (RootView.read_iff.mp h.dst).2
  obtain ⟨vs,vd⟩ := valid h charge
  rw [apply_eq h charge]
  cases charge
  · obtain ⟨u,done,ok,l,r,frame⟩ := RootReplay.store_pair can ne h.src h.dst
      (sent x p (id p) (parent.seq.val+1)) (received y p (id p) (parent.seq.val+1))
    refine ⟨u,expected e p x y (parent.seq.val+1) false,?_,ok,rfl,
      RootView.read_iff.mpr ⟨vs,l⟩,RootView.read_iff.mpr ⟨vd,r⟩,
      fun k hk g => frame k hk (g rfl),done,?_⟩
    · simp only [writes,Bool.false_eq_true,if_false,done]
      rfl
    · exact (RootUndo.rollback_two can ne a b done).2
  · obtain ⟨u,done,ok,l,frame⟩ := RootReplay.store_one can h.src
      (charged x p p.fee (id p) (parent.seq.val+1))
    refine ⟨u,expected e p x y (parent.seq.val+1) true,?_,ok,rfl,
      RootView.read_iff.mpr ⟨vs,l⟩,RootView.read_iff.mpr ⟨vd,(frame _ (Ne.symm ne)).trans b⟩,
      fun k hk _ => frame k hk,done,?_⟩
    · simp only [writes,if_true,done]
      rfl
    · exact (RootUndo.rollback_one can a done).2

theorem sound (can : Mutation.canonical t) (h : Accepted e f parent t bs p x y)
    (run : RootMachine.effect e.index hash (parent.seq.val+1) t (receipt p charge) = some (u,cs)) :
    Result e parent t p x y charge u cs := by
  obtain ⟨v,ds,ok,res⟩ := total can h charge
  rw [run] at ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  exact res

theorem raw (ok : Result e parent t p x y charge u cs) :
    lookup (e.index p.src) 0 u = some (RootCodec.encode (sender x p (parent.seq.val+1) charge)) ∧
    lookup (e.index p.dst) 0 u = some (RootCodec.encode (recipient y p (parent.seq.val+1) charge)) :=
  ⟨(RootView.read_iff.mp ok.source).2,(RootView.read_iff.mp ok.dest).2⟩

theorem kept (h : Accepted e f parent t bs p x y) (ok : Result e parent t p x y true u cs) :
    lookup (e.index p.dst) 0 u = lookup (e.index p.dst) 0 t ∧
    RootView.read u (e.index p.dst) = some y :=
  ⟨ok.frame _ (Ne.symm (PayInput.distinct h)) (by simp),ok.dest⟩

theorem characterized (can : Mutation.canonical t) (h : Accepted e f parent t bs p x y) :
    RootMachine.effect e.index hash (parent.seq.val+1) t (receipt p charge) = some (u,cs) ↔
      Result e parent t p x y charge u cs := by
  refine ⟨sound can h,?_⟩
  intro post
  rw [apply_eq h charge,post.commit,post.changes]
  rfl

theorem proofs (ok : Result e parent t p x y charge u cs) :
    let src := e.index p.src
    let dst := e.index p.dst
    let root := SHAMap.root hash u
    RootView.check hash src root (SHAMap.walk hash src 0 u).reverse =
      some (sender x p (parent.seq.val+1) charge) ∧
    RootView.check hash dst root (SHAMap.walk hash dst 0 u).reverse =
      some (recipient y p (parent.seq.val+1) charge) :=
  ⟨(RootView.opening ..).trans ok.source,(RootView.opening ..).trans ok.dest⟩

theorem stored_drops (ok : Result e parent t p x y charge u cs) :
    ∃ a b, RootView.read u (e.index p.src) = some a ∧ RootView.read u (e.index p.dst) = some b ∧
      a.balance + b.balance + p.fee = x.balance + y.balance ∧
      a.sequence = p.seq + 1 ∧ b.sequence = y.sequence ∧
      a.previousID = id p ∧ a.previousLedger = parent.seq.val+1 ∧
      (charge = false → b.previousID = id p ∧ b.previousLedger = parent.seq.val+1) := by
  refine ⟨_,_,ok.source,ok.dest,?_,?_,?_,?_,?_,?_⟩
  · cases charge <;> simp only [sender,recipient,charged,sent,received,
      RootEffects.send,RootEffects.debit,RootEffects.credit,RootEffects.thread,
      Bool.false_eq_true,if_false,if_true] <;> omega
  · cases charge <;> rfl
  · cases charge <;> rfl
  · cases charge <;> simp [sender,charged,sent,RootEffects.thread]
  · cases charge <;> rfl
  · rintro rfl
    simp [recipient,received,RootEffects.thread]

end XRPL.PayEffects
