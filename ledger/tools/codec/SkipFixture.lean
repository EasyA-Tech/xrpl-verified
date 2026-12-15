import RootVector
import SignedClose

/-! Offline interoperability vectors for mandatory LedgerHashes edits.
    Run as a separate Lean program after building the imported modules. -/
namespace XRPL.SkipFixture
open SHAMap Settlement RootVector DigestBridge
open SHAHalf (accountKey firstHalf)
open SkipEntry (Row recentKey historyKey)

def primitive : SignedClose.Primitives :=
  ⟨fun k => if k == pub then src else 0,
   fun _ _ _ => false,
   fun k msg sig => k == pub.tail && sig == sig1 && msg == PaymentPacket.signingBytes first⟩

def config : LedgerPayment.Config :=
  SignedClose.config primitive ⟨10,1000000,200000,0,0,0⟩ ⟨[],[AmendmentTable.featureXRPFees.id]⟩

def packetBytes := PaymentPacket.encode first

def half (bytes : Blob) : Blob := (SHAHalf.full bytes).take 32

def collect (t : Tree) (p : Finality.Header) (r : Receipt)
    (ms plain : List Record.Mark) (b control : Seal.Block) : Option (List Blob) := do
  let rk := recentKey SHAHalf.hash
  let hk := historyKey SHAHalf.hash p.seq.val
  let srcKey := accountKey src
  let dstKey := accountKey dst
  let a ← TreeUpdate.get b.state.tree srcKey
  let d ← TreeUpdate.get b.state.tree dstKey
  let tx ← TreeUpdate.get b.tx (id r)
  let recent ← TreeUpdate.get b.state.tree rk
  let page := TreeUpdate.get b.state.tree hk
  let previous ← TreeUpdate.get t rk
  let priorPage := TreeUpdate.get t hk
  let meta := Record.labels ms r
  let valid := TreeUpdate.get control.state.tree srcKey == some a &&
    TreeUpdate.get control.state.tree dstKey == some d &&
    TreeUpdate.get control.tx (id r) == some tx &&
    Record.labels plain r == meta &&
    TreeUpdate.sameKey control.header.txs b.header.txs &&
    !TreeUpdate.sameKey control.header.state b.header.state
  if !valid then none else
  let before := Finality.preimage p
  let after := Finality.preimage b.header
  some ([List.ofFn rk,List.ofFn hk,previous] ++ priorPage.toList ++
    [List.ofFn p.state,before,half before,a,d,meta,tx,recent] ++ page.toList ++
    [List.ofFn control.header.state,List.ofFn b.header.state,List.ofFn b.header.txs,after,half after])

def scenario (seq : Fin (256^4)) : Option (List Blob) := do
  let n := seq.val
  let rk := recentKey SHAHalf.hash
  let hk := historyKey SHAHalf.hash n
  let old : Row := ⟨n-1, (List.range (n-1)).map fun i => priorID (i+1)⟩
  let hist : Option Row := if n = 257 then some ⟨256,[priorID 256]⟩ else none
  let v ← TreeInsert.insert start rk (SkipEntry.encode old)
  let t ← match hist with
    | some page => TreeInsert.insert v hk (SkipEntry.encode page)
    | none => some v
  let p : Finality.Header :=
    ⟨seq,6000000,priorID (n-1),zeroDigest,firstHalf (stateRootBytes t),990,1000,10,0⟩
  let r ← RootMachine.importReceipt (PaymentPacket.encode first) none
  -- A mismatched last sequence leaves the rest of the supplied row intact.
  let wrong : Row := { old with last := n }
  let rejected := (SkipClose.build p clock t [r] code (some wrong) hist).isNone &&
    (n != 256 || (SkipClose.build p clock t [r] code (some old) (some wrong)).isNone)
  if !rejected then none else
  let strong := {config with rules := ⟨[],[AmendmentTable.featureXRPFees.id,
    AmendmentTable.fixCleanup3_2_0.id,AmendmentTable.fixCleanup3_4_0.id,
    AmendmentTable.fixCleanup3_5_0.id]⟩}
  let (ms,b) ← ValidatedClose.check 0 strong p clock t packetBytes
  let (_,legacy) ← ValidatedClose.check 1024 config p clock t packetBytes
  if !(TreeUpdate.sameKey legacy.header.state b.header.state &&
       TreeUpdate.sameKey legacy.header.txs b.header.txs &&
       (ValidatedClose.check 1025 strong p clock t packetBytes).isNone) then none else
  let (plain,control) ← LedgerPayment.build config p clock t packetBytes
  collect t p r ms plain b control

def extraCases : Option Bool := do
  let fees := FeeSettings.key SHAHalf.hash
  let preauth := StoredPolicy.preauthKey SHAHalf.hash src dst
  let makeParent := fun t => {base with state := firstHalf (stateRootBytes t)}
  let ok := fun (ctx : LedgerPayment.Config) t =>
    (LedgerPayment.prepare ctx (makeParent t) t packetBytes).isSome
  let wrongFees ← TreeInsert.insert start fees (FeeSettings.encode (.legacy 10 3000001 200000))
  let modern ← TreeInsert.insert start fees (FeeSettings.encode (.drops 10 1000000 200000))
  let legacy ← TreeInsert.insert start fees (FeeSettings.encode (.legacy 10 1000000 200000))
  let blankState ← TreeInsert.insert start fees (FeeSettings.encode .blank)
  let disabled := {config with rules := ⟨[],[]⟩}
  let locked := RootExample.stored accountKey first sender {receiver with flags := 0x1010000}
  let master := RootExample.stored accountKey first {sender with flags := 0x100000} receiver
  let tag := RootExample.stored accountKey first sender {receiver with flags := 0x020000}
  let allowed ← TreeInsert.insert locked preauth DepositEntry.fixtureBytes
  let wrong ← TreeInsert.insert locked preauth
    (DepositEntry.encode {DepositEntry.fixture with authorize := 1})
  let malformed ← TreeInsert.insert locked preauth [1,2,3]
  let malformedHistory ← TreeInsert.insert start (recentKey SHAHalf.hash) [1,2,3]
  let denied := LedgerPayment.prepare config base start
    (PaymentPacket.encode {first with sig := sig2})
  let mismatch := LedgerPayment.prepare config {base with state := zeroDigest} start packetBytes
  let stale := LedgerPayment.prepare config base start (PaymentPacket.encode second)
  let wrongSeq := {config with verify := fun _ _ _ => true}
  let skipped := LedgerPayment.prepare wrongSeq base start (PaymentPacket.encode second)
  let wrongSigner := {config with signer := fun _ => dst}
  let block ← LedgerPayment.build config (makeParent allowed) clock allowed packetBytes
  let select := fun (network : Nat) (c : LedgerPayment.Config) state bytes =>
    (Validation.select (ValidatedClose.profile network) c (makeParent state) state bytes).isSome
  let pos := [start,allowed,legacy,modern,blankState]
  let neg := [wrongFees,locked,wrong,malformed,master,tag]
  let full := pos.all (fun state => select 0 config state packetBytes) &&
    neg.all (fun state => !select 0 config state packetBytes) &&
    !select 0 wrongSigner start packetBytes && !select 0 wrongSeq start (PaymentPacket.encode second) &&
    !select 0 config start (PaymentPacket.encode {first with sig := sig2}) &&
    !select 0 disabled modern packetBytes
  some (full && ok config start && ok config legacy && ok config modern && ok config blankState &&
    ok disabled legacy && !ok disabled modern && !ok config wrongFees && !ok config locked &&
    !ok config wrong && !ok config malformed && !ok config master && !ok config tag &&
    !ok wrongSigner start && denied.isNone && mismatch.isNone && stale.isNone && skipped.isNone &&
    (HistoryPayment.load SHAHalf.hash malformedHistory 99).isNone && (HistoryPayment.load SHAHalf.hash start 99).isNone &&
    TreeUpdate.get block.2.state.tree preauth == some DepositEntry.fixtureBytes &&
    block.2.header.drops.val == 5999988)

#eval show IO Unit from do
  unless extraCases == some true do throw (IO.userError "stored payment boundary checks failed")

def digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 55+n)

def hex (xs : Blob) : String :=
  xs.foldl (fun s x => (s.push (digit (x.val / 16))).push (digit (x.val % 16))) ""

#eval show IO Unit from do
  for n in ([99,256,257] : List (Fin (256^4))) do
    let some rows := scenario n | throw (IO.userError s!"skip replay failed at parent {n.val}")
    for row in rows do IO.println (hex row)

end XRPL.SkipFixture
