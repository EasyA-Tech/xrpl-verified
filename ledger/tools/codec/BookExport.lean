import BookBuild
import BookSet
import BookRead

/-! Public offline proposed set and two single-signed payments in ledger 256. -/
namespace XRPL.BookExport
open SHAMap RootVector
open TreeUpdate (get)
open DigestBridge (stateRootBytes)
open AmendmentTable

def primitive : SignedClose.Primitives :=
  ⟨fun k => if k == pub then src else 0,
    fun _ _ _ => false,
    fun k m s => k == pub.tail &&
      ((s == sig1 && m == PaymentPacket.signingBytes first) ||
       (s == sig2 && m == PaymentPacket.signingBytes second))⟩

def cfg := SignedClose.config primitive ⟨10,3000001,100000,0,0,0⟩
  ⟨[],[featureXRPFees.id,fixCleanup3_2_0.id,fixCleanup3_4_0.id,
    fixCleanup3_5_0.id,featureSingleAssetVault.id]⟩

def key := PayCache.index (PayCache.pair src dst)
def feeKey := FeeSettings.key SHAHalf.hash
def recentKey := SkipEntry.recentKey SHAHalf.hash
def old : SkipEntry.Row := ⟨254,(List.range 254).map fun i => priorID (i+1)⟩

def initial : Option (Finality.Header × Tree) := do
  let a := RootExample.stored key first sender receiver
  let u ← TreeInsert.insert a feeKey (FeeSettings.encode (.drops 10 1000000 200000))
  let t ← TreeInsert.insert u recentKey (SkipEntry.encode old)
  let h : Finality.Header := ⟨255,6000000,priorID 254,zeroDigest,
    SHAHalf.firstHalf (stateRootBytes t),990,1000,10,0⟩
  some (h,t)

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 55+n)
def hex (xs : Blob) : String :=
  xs.foldl (fun s x => (s.push (digit (x.val / 16))).push (digit (x.val % 16))) ""

def header (h : Finality.Header) : List Blob :=
  [Finality.preimage h,(SHAHalf.full (Finality.preimage h)).take 32]

def outputs : Option (List Blob) := do
  let (parent,t) ← initial
  let proposed ← BookSet.build [first,second]
  let k := BookSet.key first
  let l := BookSet.key second
  let raw1 ← get proposed k
  let raw2 ← get proposed l
  let (ms,b) ← BookBuild.build 1024 cfg parent clock t [raw1.map Fin.val,raw2.map Fin.val]
  let [m,n] := ms | none
  let [some p,some q] := BookRead.ordered b.tx [l,k] | none
  guard (p.index == 0 && q.index == 1 && p.code == 0 && q.code == 0 &&
    p.body == m.body && q.body == n.body &&
    PaymentPacket.encode p.payment == raw1.map Fin.val &&
    PaymentPacket.encode q.payment == raw2.map Fin.val)
  let leaf1 ← get b.tx k
  let leaf2 ← get b.tx l
  let x ← get b.state.tree (key src)
  let y ← get b.state.tree (key dst)
  let fees ← get b.state.tree feeKey
  let recent ← get b.state.tree recentKey
  some ([raw1,List.ofFn k,raw2,List.ofFn l,List.ofFn (BookSet.salt proposed)] ++
    header parent ++ [Record.labels ms m.receipt,leaf1,Record.labels ms n.receipt,leaf2,
      x,y,fees,recent,List.ofFn b.header.state,List.ofFn b.header.txs] ++ header b.header)

#eval show IO Unit from do
  let some samples := outputs | throw (IO.userError "two-payment transaction set")
  for xs in samples do IO.println (hex xs)

end XRPL.BookExport
