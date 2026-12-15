import RootVector
import PayCache

/-! Offline signed Payment fixture for the invariant-aware one-item builder. -/
namespace XRPL.PayFixture
open RootVector SHAMap Settlement DigestBridge
open TreeUpdate (get getRow sameKey)
open SHAHalf (accountKey hash firstHalf)
open PaymentPacket (Packet signingBytes)

-- Accept exactly the two public signing vectors verified in tools/codec/account.cjs.
def cache := PayCache.pair src dst
def memo := PayCache.index cache

def primitive : StoredPayment.Crypto :=
  ⟨accountKey, fun k => if k == pub then src else 0,
    fun k s m => k == pub && ((s == sig1 && m == signingBytes first) ||
      (s == sig2 && m == signingBytes second))⟩

def crypto := PayCache.crypto cache primitive

def fees : StoredPolicy.Fees := ⟨1000000,200000⟩
def vault := AmendmentTable.featureSingleAssetVault.id
def disabled : Activation.Rules := ⟨[],[]⟩
def enabled : Activation.Rules := ⟨[],[vault]⟩
def preset : Activation.Rules := ⟨[vault],[]⟩
def allRules : Activation.Rules := ⟨[],AmendmentTable.entries.map (·.id)⟩

def frame (t : Tree) : Finality.Header := {base with state := firstHalf (stateRootBytes t)}

def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"PayFixture failed at {label}")

def ledger (a b : RootCodec.Row) := RootExample.stored memo first a b

-- Check the selected scope, the initial failure set and the retained votes.
def votes (c : PayInput.Case) (reset : Bool) : Bool := Id.run do
  let some a := PayExecute.route c | return false
  let initial := PayDispatch.test c .original
  let faults := InvariantDispatch.protocol.filter fun k => initial.finalize k != some true
  let expected : List InvariantDispatch.Check := if reset then [.ValidPseudoAccounts] else []
  return decide (faults = expected) &&
    decide (a.scope = some (if reset then .protocolOnly else .full)) &&
    a.code == (if reset then 147 else 0) && a.fee == 12 &&
    InvariantDispatch.protocol.all (fun k => a.tests.finalize k == some true)

def headerOK (p : Finality.Header) (time : Seal.Timing) (b : Seal.Block) (supply : Nat) :=
  let h := b.header
  h.seq.val == p.seq.val + 1 && h.drops.val == supply && supply + 12 == p.drops.val &&
  b.state.supply == (supply : Int) && h.prior == p.time && h.time == time.close &&
  h.resolution == time.resolution && h.flags.val == (if time.agreed then 0 else 1) &&
  sameKey h.parent (hash (Finality.preimage p)) &&
  List.ofFn h.state == stateRootBytes b.state.tree && List.ofFn h.txs == txRootBytes b.tx

def run (label : String) (rules : Activation.Rules) (par : Finality.Header)
    (time : Seal.Timing) (t : Tree) (p : Packet) (reset : Bool)
    (fromBalance toBalance supply metaLen : Nat) : IO Seal.Block := do
  let bs := PaymentPacket.encode p
  let some (_,a,d) := StoredPayment.check crypto fees par t bs
    | throw (IO.userError s!"{label} admission")
  expect (label ++ " parent") (List.ofFn par.state == stateRootBytes t)
  expect (label ++ " route") (votes (PayInput.load (fun _ => none) rules crypto par t p a d) reset)
  let some ([z],b) := PayExecute.build rules crypto fees par time t bs
    | throw (IO.userError s!"{label} build")
  let rc := if reset then 147 else 0
  let charged := match z.receipt with | .paid _ => false | .charged _ _ => true
  expect (label ++ " receipt") (wire z.receipt == bs && fee z.receipt == 12 &&
    z.code == rc && charged == reset)
  let txid := firstHalf (idBytes z.receipt)
  let next := par.seq.val+1
  let x := {a with
            balance := ↑fromBalance, sequence := p.seq+1, previousID := txid,
            previousLedger := next}
  let y := if reset then d else {d with
            balance := ↑toBalance, flags := 0,
            previousID := txid, previousLedger := next}
  let srcKey := memo src
  let dstKey := memo dst
  expect (label ++ " accounts") (get b.state.tree srcKey == some (RootCodec.encode x) &&
    get b.state.tree dstKey == some (RootCodec.encode y) && y.balance == (toBalance : Int) &&
    fromBalance + toBalance == supply)
  let debited := RootEffects.change srcKey a x
  let changes := if reset then [debited] else
    RootEffects.sortedPair debited (RootEffects.change dstKey d y)
  let meta := Record.labels [z] z.receipt
  expect (label ++ " metadata") (meta.length == metaLen &&
    Metadata.decode meta == some (0,rc,Footprint.nodes changes) &&
    get b.tx txid == some (TxMap.frame (TxMap.bytes bs) ++ TxMap.frame meta))
  expect (label ++ " header") (headerOK par time b supply)
  return b


-- Fixed digests in evidence/account-decoded.json. The charged transaction
-- tree is independent of the untouched destination's prior sequence.
def golden (paid claim : Seal.Block) : Bool :=
  let is (d : Digest) (n : Nat) := List.ofFn d == Finality.be 32 n
  is paid.header.state 0x6A824146231BE7853AB2A39B30D5D315B13BFAF5A885B0B526A19261CBDDF2AB &&
  is paid.header.txs 0x2A5DC4DDE66F3514DC07D58A2797C99335ABAF9E6B226E586DB1E054979F1618 &&
  is (hash (Finality.preimage paid.header))
     0x9D5506E8F70B297434B524797622CA3499519897C77C7134C31BBD7E6AAF3386 &&
  is claim.header.txs 0xB4A5F9AACECB85CE76DC1B2E167F95BA2DE3648E671E4FA29E4E6F334341BE5D

def reject (tag : String) (t : Tree) (p : Finality.Header) (bs : List Nat)
    (f : StoredPolicy.Fees := fees) : IO Unit :=
  expect tag ((StoredPayment.check crypto f p t bs).isNone &&
    (PayExecute.build enabled crypto f p clock t bs).isNone)

def negatives (normal : Tree) (paid claim : Seal.Block) : IO Unit := do
  let bs := PaymentPacket.encode first
  reject "trailing octet" normal base (bs ++ [0])
  reject "other signature" normal base (PaymentPacket.encode {first with sig := sig2})
  reject "future sequence" normal base (PaymentPacket.encode second)
  reject "replay after payment" paid.state.tree paid.header bs
  reject "replay after reset" claim.state.tree claim.header bs
  reject "insufficient reserve" normal base bs ⟨3000001,200000⟩
  reject "supply below account total" normal {base with drops := 5999999} bs
  let master := ledger {sender with flags := 0x100000} receiver
  let tagged := ledger sender {receiver with flags := 0x020000}
  let restricted := ledger sender {receiver with flags := 0x1000000}
  reject "disabled master" master (frame master) bs
  reject "missing destination tag" tagged (frame tagged) bs
  reject "no preauthorization" restricted (frame restricted) bs

def history (t : Tree) (claim : Seal.Block) : IO Unit := do
  let recent := SkipEntry.recentKey hash
  let old : SkipEntry.Row := ⟨98,(List.range 98).map fun i => priorID (i+1)⟩
  let some u := TreeInsert.insert t recent (SkipEntry.encode old)
    | throw (IO.userError "prior history")
  let p := frame u
  let some ([m],b) := PayClose.close (.history (some old) none) preset crypto fees
      p clock u (PaymentPacket.encode first)
    | throw (IO.userError "history close")
  let updated : SkipEntry.Row := ⟨99,old.hashes ++ [SHAHalf.hash (Finality.preimage p)]⟩
  expect "history" (m.code == 147 && get b.state.tree recent == some (SkipEntry.encode updated) &&
    get b.state.tree (memo src) == get claim.state.tree (memo src) &&
    get b.state.tree (memo dst) == get claim.state.tree (memo dst) &&
    sameKey b.header.txs claim.header.txs && !sameKey b.header.state claim.header.state &&
    headerOK p clock b 5999988)

def exercise : IO Unit := do
  let normal := ledger sender receiver
  let zero := ledger sender {receiver with sequence := 0}
  let paid ← run "all rules" allRules base clock normal first false 2999988 3000000 5999988 291
  let legacy ← run "zero off" disabled (frame zero) clock zero first false 2999988 3000000 5999988 291
  let claim ← run "zero on" enabled (frame zero) clock zero first true 3999988 2000000 5999988 151
  expect "differential" (!sameKey legacy.header.txs claim.header.txs &&
    !sameKey legacy.header.state claim.header.state && golden paid claim)
  let some a := getRow paid.state.tree (memo src) | throw (IO.userError "read payer")
  let some d := getRow paid.state.tree (memo dst) | throw (IO.userError "read recipient")
  -- Rebuild the two leaves with memoized keys. run checks the prior root.
  let _ ← run "next" enabled paid.header ⟨1020,10,true⟩ (ledger a d) second false
    2949976 3050000 5999976 286
  history zero claim
  negatives normal paid claim
  IO.println "PASS PayExecute 3 paid 1 fee-only 1 history fee-only 10 rejected"

#eval exercise

end XRPL.PayFixture
