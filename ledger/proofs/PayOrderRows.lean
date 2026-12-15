import PayOrdering
import PayCharge

/-! Read the key and two native amounts of a typed AccountRoot change.
    These are values before metadata omits equal fields. -/
namespace XRPL.PayOrderRows
open SHAMap (Key Digest)
open StateTable (Base Table events order)
open NativeWire (nativeWord unpack)
open RootCodec (Row Valid readWord values digestWord)
open RootEffects (sent received charged paymentChanges resetChanges)
open PaymentPacket (Packet)

def drops (v : Footprint.Values) : Option Int := unpack (readWord 8 v.drops.toList)

def project (c : Footprint.Change) : Option (Key × Accounting.Change) := do
  let old ← drops c.old
  let cur ← drops c.cur
  return (c.key.get,PayOps.change old cur)

def decode (cs : List Footprint.Change) := cs.mapM project

theorem key (k : Key) : (digestWord k).get = k := by
  funext i
  simp only [digestWord,Vector.get,List.getElem_toArray,List.getElem_ofFn]
  rfl

theorem native {x : Row} (v : Valid x) : drops (values x) = some x.balance := by
  have legal := NativeWire.legal_fits (fee := true) (x := x.balance) v.balance
  have parse := RootCodec.read_word _ _ (NativeWire.word_fits _ legal) []
  rw [List.append_nil] at parse
  change unpack (readWord 8 (RootCodec.word 8 (nativeWord x.balance)).toList) = _
  rw [parse]
  exact (NativeWire.unpack_iff ..).mpr ⟨legal,rfl⟩

theorem recover {x y : Row} (k : Key) (vx : Valid x) (vy : Valid y) :
    project (RootEffects.change k x y) = some (k,PayOps.change x.balance y.balance) := by
  simp [project,RootEffects.change,native vx,native vy,key]

variable {x y : Row} {src dst : Key} {p : Packet} {id : Digest} {height : Nat}
    {b : Base} {ks : List Key} {f : Int}

theorem pair (src dst : Key) (vx : Valid x) (vy : Valid y)
    (vs : Valid (sent x p id height)) (vd : Valid (received y p id height)) :
    decode (paymentChanges src dst x y p id height) =
    some (PayOps.payEvents src dst x.balance y.balance p.amount p.fee) := by
  rw [paymentChanges,PayOrdering.pair src dst _ _ rfl rfl,PayOps.payEvents,PayOps.ordered]
  split <;> simp [decode,List.mapM_cons,recover _ vx vs,recover _ vy vd] <;> exact ⟨rfl,rfl⟩

theorem single (src : Key) (vx : Valid x) (vs : Valid (charged x p f id height))
    (cap : f = min p.fee x.balance) :
    decode (resetChanges src x p f id height) =
      some (PayOps.resetEvents src x.balance p.fee) := by
  simp [resetChanges,decode,List.mapM_cons,recover _ vx vs]
  subst f
  rfl

theorem pay (hs : b src = some (.account x.balance)) (hd : b dst = some (.account y.balance))
    (ne : src ≠ dst) (si : src ∈ ks) (di : dst ∈ ks)
    (vx : Valid x) (vy : Valid y)
    (vs : Valid (sent x p id height)) (vd : Valid (received y p id height)) :
    decode (paymentChanges src dst x y p id height) =
      some (events b (PayCharge.finish
        (PayOps.payTable src dst x.balance y.balance p.amount p.fee) p.fee) (order ks)) := by
  rw [pair src dst vx vy vs vd,
    PayCharge.events (PayOps.pay_run hs hd ne) (PayCharge.pay_mem si di),
    PayOps.pay_events hs hd ne]

theorem reset (hs : b src = some (.account x.balance)) (si : src ∈ ks)
    (vx : Valid x) (vs : Valid (charged x p f id height))
    (cap : f = min p.fee x.balance) :
    decode (resetChanges src x p f id height) =
      some (events b (PayCharge.finish (PayOps.resetTable src x.balance p.fee) f) (order ks)) := by
  rw [single src vx vs cap,PayCharge.events (PayOps.reset_run hs) (PayCharge.reset_mem si),
    PayOps.reset_events hs]

end XRPL.PayOrderRows
