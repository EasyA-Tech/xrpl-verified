import PaySignedFast
import PayWindows
import PaySupply
import PayStop
import PositiveScan

/-! Certificates for the signed single-payment-per-child history. -/
namespace XRPL.PayProof
open PayPath
open PayWindow (Spaces Window Chain Reload)
open PayWindows (extend)
open PayArchive (Archive)
open PaySupply (fees sum)
open PayPathSeq (token address uses paid)

structure Certificate (sys : System) (s : State) (is : List Input)
    (ds : List Child) (v : State) : Prop where
  path : Trace sys s is ds v
  canonical : Mutation.canonical v.tree
  accountKeys : PayUniverse.accounts v.tree = PayUniverse.accounts s.tree
  packets : is.map Input.bytes = ds.map (fun d => PaymentPacket.encode d.packet)
  signing : ∀ d ∈ ds, PaymentPacket.Valid d.packet ∧
    d.packet.src = sys.crypto.account d.packet.key ∧ SignedClose.Signed sys.crypto d.packet
  noDuplicates : (is.map Input.bytes).Nodup
  noReuse : (ds.map token).Nodup
  sequence : ∀ k n, PaySequence.seq s.tree k = some n →
    PaySequence.seq v.tree k = some (n + uses k ds) ∧ n + uses k ds < 2^32
  height : ds.length = is.length ∧ v.header.seq.val = s.header.seq.val + is.length ∧
    s.header.seq.val + is.length < 2^32
  supply : 0 ≤ (fees ds).sum ∧ sum v + (fees ds).sum = sum s ∧
    (v.header.drops.val : Int) + (fees ds).sum = s.header.drops.val ∧
    (v.header.drops.val : Int) - sum v = (s.header.drops.val : Int) - sum s
  checkedBurn : (s.header.drops.val : Int) ≤ Accounting.cap →
    NativeSupply.burn s.header.drops.val (fees ds) = some (v.header.drops.val : Int)
  ordinary : PositiveScan.check s.tree = true →
    PositiveScan.check v.tree = true ∧ ∀ d ∈ ds, paid d
  continued : Spaces → ∀ chain, Window chain s.header.seq.val s.tree →
    Window (extend chain s ds) v.header.seq.val v.tree ∧ Reload v.tree v.header.seq.val ∧
    (Archive chain s.header.seq.val s.tree → Archive (extend chain s ds) v.header.seq.val v.tree)

variable {sys : System} {s u v : State} {is : List Input} {ds es : List Child}

theorem certify (can : Mutation.canonical s.tree) (tr : Trace sys s is ds v) :
    Certificate sys s is ds v := by
  have out := PayUniverse.canonical_end tr can
  refine ⟨tr,out,PayUniverse.stable tr can,wires tr,PayPathSeq.valid tr,PayPathSeq.unique_bytes tr,
    PayPathSeq.distinct tr,fun _ _ pre => PayPathSeq.from_some tr pre,height tr,
    PaySupply.conserved can tr,fun cap => (PaySupply.accumulator tr cap).1,?_,?_⟩
  · intro clean
    obtain ⟨positive,all⟩ := PayPathSeq.steps tr ((PositiveScan.check_iff can).mp clean)
    exact ⟨(PositiveScan.check_iff out).mpr positive,all⟩
  intro spaces chain win
  exact ⟨PayWindows.windows spaces win tr,PayWindows.reload spaces win tr,
    fun arc => PayWindows.archive spaces win arc tr⟩

theorem run_iff (sep : Separate) (can : Mutation.canonical s.tree) :
    PaySignedFast.run sys s is = some (ds,v) ↔ Certificate sys s is ds v :=
  (PaySignedFast.run_iff sep can).trans ⟨certify can,fun c => c.path⟩

theorem deterministic (sep : Separate) (can : Mutation.canonical s.tree)
    (a : Certificate sys s is ds u) (b : Certificate sys s is es v) :
    ds = es ∧ u = v := unique sep can a.path b.path

theorem reject (sep : Separate) (spaces : Spaces) (ready : PayStop.coherent s) :
    PaySignedFast.run sys s is = none ↔ PayStop.Stopped sys s is := by
  rw [PaySignedFast.run_eq,PayStop.rejected sep spaces ready]

theorem duplicate (sep : Separate) (can : Mutation.canonical s.tree)
    (repeated : ¬(is.map Input.bytes).Nodup) : PaySignedFast.run sys s is = none := by
  cases hit : PaySignedFast.run sys s is with
  | none => rfl
  | some a =>
    obtain ⟨ds,v⟩ := a
    exact (repeated ((run_iff sep can).mp hit).noDuplicates).elim

theorem every_prefix (sep : Separate) (can : Mutation.canonical s.tree)
    (done : PaySignedFast.run sys s is = some (ds,v)) {front rest : List Input}
    (cut : is = front ++ rest) :
    ∃ a b u, ds = a ++ b ∧ Certificate sys s front a u ∧ Certificate sys u rest b v ∧
      PaySignedFast.run sys s front = some (a,u) ∧
      PaySignedFast.run sys u rest = some (b,v) := by
  subst is
  obtain ⟨a,b,u,rfl,pre,post⟩ := PayPath.split ((run_iff sep can).mp done).path
  have left := certify can pre
  have right := certify left.canonical post
  exact ⟨a,b,u,rfl,left,right,(run_iff sep can).mpr left,
    (run_iff sep left.canonical).mpr right⟩

theorem exists_iff (sep : Separate) (spaces : Spaces) (ready : PayStop.coherent s) :
    (∃ ds v, Certificate sys s is ds v) ↔
    ∀ pre i rest ds u, is = pre ++ i::rest → Trace sys s pre ds u →
      PayStop.select sys u i ≠ none := by
  rw [← PayStop.reachable sep spaces ready]
  exact ⟨fun ⟨ds,v,c⟩ => ⟨ds,v,c.path⟩,fun ⟨ds,v,tr⟩ => ⟨ds,v,certify ready.1 tr⟩⟩
end XRPL.PayProof
