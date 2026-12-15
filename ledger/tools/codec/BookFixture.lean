import BookProof

/-! Two public signed transactions in the same child, then an empty child. -/
namespace XRPL.BookFixture
open SHAMap RootVector DigestBridge
open PayPath (System State Input Child after)
open TreeUpdate (get getRow sameKey)
open PaySignedFast (run)
open SHAHalf (firstHalf)
open PaymentPacket (signingBytes)
open AmendmentTable

def primitives : SignedClose.Primitives :=
  ⟨fun k => if k == pub then src else 0,
    fun _ _ _ => false,
    fun k m s => k == pub.tail && ((s == sig1 && m == signingBytes first) ||
      (s == sig2 && m == signingBytes second))⟩

def sys : System := ⟨1024,primitives⟩
def key := PayCache.index (PayCache.pair src dst)
def feeKey := FeeSettings.key SHAHalf.hash
def recentKey := SkipEntry.recentKey SHAHalf.hash
def pageKey := SkipEntry.historyKey SHAHalf.hash 256
def old : SkipEntry.Row := ⟨254,(List.range 254).map fun i => priorID (i+1)⟩
def schedule := FeeSettings.encode (.drops 10 1000000 200000)
def prior : FeeSettings.Schedule := ⟨10,3000001,100000,0,0,0⟩

def rules (enabled : Bool) : Activation.Rules :=
  ⟨[],[featureXRPFees.id,fixCleanup3_2_0.id,fixCleanup3_4_0.id,fixCleanup3_5_0.id] ++
      (if enabled then [featureSingleAssetVault.id] else [])⟩

def one (enabled : Bool) : Input := ⟨rules enabled,clock,PaymentPacket.encode first⟩
def two : Input := ⟨rules true,⟨1020,10,true⟩,PaymentPacket.encode second⟩

def initial (seq : Nat) : Option State := do
  let a := RootExample.stored key first sender {receiver with sequence := seq}
  let u ← TreeInsert.insert a feeKey schedule
  let t ← TreeInsert.insert u recentKey (SkipEntry.encode old)
  let h : Finality.Header := ⟨255,6000000,priorID 254,zeroDigest,
    firstHalf (stateRootBytes t),990,1000,10,0⟩
  some ⟨h,t,prior⟩

def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"BookFixture failed at {label}")


def check (seq : Nat) : IO Unit := do
  let some s := initial seq | throw (IO.userError "parent")
  let c := PayPath.cfg sys s (one true)
  let a := (one true).bytes
  let d := two.bytes
  let next := BookOrdered.build sys.network c s.header clock s.tree
  let path := BookPath.run sys.network c s.header s.tree
  let some ([(ms,b),([],z)],p,w) := path [(clock,[d,a]),(two.timing,[])]
    | throw (IO.userError "ordered pair and empty")
  let [m,r] := ms | throw (IO.userError "receipt count")
  let rc := if seq == 0 then 147 else 0
  expect "packet order" (BookResult.ordered ms == [a,d] && m.code == rc && r.code == rc)
  expect "metadata" (Metadata.decode (Record.labels ms m.receipt) == some (0,rc,m.body) &&
    Metadata.decode (Record.labels ms r.receipt) == some (1,rc,r.body))
  let some x := getRow w (key src) | throw (IO.userError "source")
  let some y := getRow w (key dst) | throw (IO.userError "destination")
  let delta : Int := if seq == 0 then 0 else 1050000
  expect "balances" (x.balance == 3999976-delta && x.sequence == 3 &&
    y.balance == 2000000+delta && y.sequence == seq && p.drops.val == 5999976 &&
    b.header.drops.val == 5999976 && z.state.supply == 5999976)
  expect "history" (b.header.seq.val == 256 && p.seq.val == 257 && sameKey p.txs zeroDigest &&
    sameKey p.parent (SHAHalf.hash (Finality.preimage b.header)) &&
    get b.state.tree pageKey == none &&
    get w pageKey == some (SkipEntry.encode ⟨256,[p.parent]⟩) &&
    get w recentKey == some (SkipEntry.encode ⟨256,old.hashes ++ [b.header.parent,p.parent]⟩))
  let some (_,u) := next [a,d] | throw (IO.userError "forward order")
  expect "same child" (Finality.preimage b.header == Finality.preimage u.header)
  let some (_,v) := next [a] | throw (IO.userError "singleton")
  let some (_,prev) := PaySignedFast.check sys.network c s.header clock s.tree a
    | throw (IO.userError "earlier signed close")
  expect "single" (Finality.preimage v.header == Finality.preimage prev.header)
  expect "sequence" ((next [d]).isNone && (next [a,a]).isNone)
  expect "replay" ((path [(clock,[d,a]),(two.timing,[d])]).isNone)
  expect "parent" ((BookOrdered.build sys.network c {s.header with state := zeroDigest}
    clock s.tree []).isNone)
  expect "signature" ((next [a,PaymentPacket.encode {second with sig := sig1}]).isNone)

#eval show IO Unit from do
  check 1
  check 0
  IO.println "PASS proposed payments, ordered metadata, history boundary, fees and rejection"

end XRPL.BookFixture
