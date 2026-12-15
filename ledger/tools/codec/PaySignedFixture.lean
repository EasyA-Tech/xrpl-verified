import PayProof

/-! Two public signed transactions on consecutive child ledgers. -/
namespace XRPL.PaySignedFixture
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
  unless ok do throw (IO.userError s!"PaySignedFixture failed at {label}")

def feeOK (f : FeeSettings.Schedule) : Bool :=
  f.base == 10 && f.reserve == 1000000 && f.increment == 200000 &&
    f.gasLimit == 0 && f.bytecodeSizeLimit == 0 && f.gasPrice == 0

def link (s : State) (i : Input) (d : Child) (rc metaLen : Nat) : Bool := Id.run do
  let [m] := d.marks | return false
  let b := d.block
  let h := b.header
  let balance := s.header.drops.val - 12
  let meta := Record.labels d.marks m.receipt
  let tx := firstHalf (idBytes m.receipt)
  let payload := TxMap.frame (TxMap.bytes i.bytes) ++ TxMap.frame meta
  let kind := match m.receipt with | .paid _ => 0 | .charged _ _ => 147
  return rc == kind && m.code == rc && Settlement.fee m.receipt == 12 &&
    Settlement.wire m.receipt == i.bytes && PaymentPacket.encode d.packet == i.bytes &&
    feeOK d.schedule && get b.state.tree feeKey == some schedule &&
    meta.length == metaLen && Metadata.decode meta == some (0,rc,m.body) &&
    get b.tx tx == some payload && h.seq.val == s.header.seq.val+1 &&
    h.drops.val == balance && b.state.supply == (balance : Int) &&
    h.prior == s.header.time && h.time == i.timing.close && h.resolution == 10 &&
    h.flags == 0 && sameKey h.parent (SHAHalf.hash (Finality.preimage s.header)) &&
    List.ofFn h.state == stateRootBytes b.state.tree && List.ofFn h.txs == txRootBytes b.tx

def balances (s : State) (seq : Nat) (a b : Int) (dstSeq flags : Nat) : Bool := Id.run do
  let some x := getRow s.tree (key src) | return false
  let some y := getRow s.tree (key dst) | return false
  return x.address == src && y.address == dst && x.sequence == seq &&
    y.sequence == dstSeq && x.balance == a && y.balance == b && y.flags == flags &&
    a+b == (s.header.drops.val : Int)

def skips (s u v : State) : Bool :=
  let a := firstHalf ((SHAHalf.full (Finality.preimage s.header)).take 32)
  let b := firstHalf ((SHAHalf.full (Finality.preimage u.header)).take 32)
  let priorList := old.hashes ++ [a]
  get u.tree pageKey == none &&
  get u.tree recentKey == some (SkipEntry.encode ⟨255,priorList⟩) &&
  get v.tree pageKey == some (SkipEntry.encode ⟨256,[b]⟩) &&
  get v.tree recentKey == some (SkipEntry.encode ⟨256,priorList ++ [b]⟩) &&
  (HistoryPayment.load SHAHalf.hash v.tree 257).isSome

def previous (s : State) (i : Input) (d : Child) (same : Bool) : Bool := Id.run do
  let some ([m],b) := ValidatedClose.check sys.network (PayPath.cfg sys s i)
    s.header i.timing s.tree i.bytes | return false
  return m.code == 0 && (sameKey b.header.state d.block.header.state == same) &&
    (sameKey b.header.txs d.block.header.txs == same) &&
    ((Finality.preimage b.header == Finality.preimage d.block.header) == same)

def scenario (seq : Nat) (enabled : Bool) : IO (State × State × State) := do
  let some s := initial seq | throw (IO.userError "parent")
  let i := one enabled
  let some ([a,d],v) := run sys s [i,two] | throw (IO.userError "two children")
  let u := after a
  let firstReset := seq == 0 && enabled
  let nextReset := seq == 0
  for w in [s,u,v] do
    expect "complete projection" ((PayUniverse.accounts w.tree).length == 2 &&
      PaySupply.sum w == (w.header.drops.val : Int))
    expect "sequence scan" (PositiveScan.check w.tree == (seq != 0))
  expect "accounting" (PaySupply.fees [a,d] == [12,12] &&
    NativeSupply.burn s.header.drops.val (PaySupply.fees [a,d]) == some (v.header.drops.val : Int))
  expect "first child" (link s i a (if firstReset then 147 else 0) (if firstReset then 151 else 291))
  expect "second child" (link u two d (if nextReset then 147 else 0) (if nextReset then 151 else 286))
  expect "history" (skips s u v && feeOK v.prior &&
    Finality.preimage v.header == Finality.preimage d.block.header)
  let src1 : Int := if firstReset then 3999988 else 2999988
  let dst1 : Int := if firstReset then 2000000 else 3000000
  let flags := if firstReset then 65536 else 0
  let amount : Int := if nextReset then 0 else 50000
  expect "balances" (balances u 2 src1 dst1 seq flags &&
    balances v 3 (src1-12-amount) (dst1+amount) seq flags)
  if nextReset then
    expect "reset destination" (get v.tree (key dst) == get u.tree (key dst))
  if firstReset then
    expect "initial reset destination" (get u.tree (key dst) == get s.tree (key dst))
  if !firstReset then expect "prior validator" (previous u two d (!nextReset))
  return (s,u,v)

def negatives (s u v : State) : IO Unit := do
  let i := one true
  let altered := {i with bytes := PaymentPacket.encode {first with sig := sig2}}
  let off := {i with rules := ⟨[],[]⟩}
  let wrong := {s with header := {s.header with state := zeroDigest}}
  let some t := TreeUpdate.update s.tree recentKey (SkipEntry.encode {old with last := 253})
    | throw (IO.userError "history update")
  let stale := {s with tree := t, header := {s.header with state := firstHalf (stateRootBytes t)}}
  expect "network" ((run {sys with network := 1025} s [i]).isNone)
  expect "signature" ((run sys s [altered]).isNone)
  expect "fee format" ((run sys s [off]).isNone)
  expect "parent digest" ((run sys wrong [i]).isNone)
  expect "history sequence" ((run sys stale [i]).isNone)
  expect "early packet" ((run sys s [two]).isNone)
  expect "first replay after fee" ((run sys u [i]).isNone)
  expect "second replay after fee" ((run sys v [two]).isNone)

#eval show IO Unit from do
  let _ ← scenario 3 true
  let _ ← scenario 0 false
  let (s,u,v) ← scenario 0 true
  negatives s u v
  IO.println "PASS PaySigned 3 traces 6 children 3 paid 3 fee-only 8 rejected"

end XRPL.PaySignedFixture
