import RootVector
open XRPL XRPL.SHAMap XRPL.Settlement XRPL.RootVector XRPL.DigestBridge

def digestBytes (xs : Blob) := (SHAHalf.full xs).take 32

def outcome (rs : List Receipt) : Option (List Blob) := do
  let (ms,b) ← RootBuilder.build base clock start rs code
  let z ← ms.getLast?
  let a ← TreeUpdate.get b.state.tree (SHAHalf.accountKey src)
  let d ← TreeUpdate.get b.state.tree (SHAHalf.accountKey dst)
  let tx ← TreeUpdate.get b.tx (id z.receipt)
  let pre := Finality.preimage b.header
  some [a,d,Record.labels ms z.receipt,tx,List.ofFn b.header.state,List.ofFn b.header.txs,
    pre,digestBytes pre]

def checkAll : Option (List Blob) := do
  let x := PaymentPacket.encode first
  let y := PaymentPacket.encode second
  let p ← RootMachine.importReceipt x none
  let q ← RootMachine.importReceipt y none
  let f ← RootMachine.importReceipt x (some 12)
  let g ← RootMachine.importReceipt y (some 12)
  let oldSrc ← TreeUpdate.get start (SHAHalf.accountKey src)
  let oldDst ← TreeUpdate.get start (SHAHalf.accountKey dst)
  let one ← outcome [p]
  let charge ← outcome [f]
  let both ← outcome [p,q]
  let mixed ← outcome [p,g]
  let parentInput := Finality.preimage base
  let before := [Finality.be 20 src,Finality.be 20 dst,accountKeyBytes src,accountKeyBytes dst,
    TxMap.bytes x,TxMap.bytes (PaymentPacket.signingBytes first),idBytes p,
    oldSrc,oldDst,List.ofFn base.state,parentInput,digestBytes parentInput]
  let extra := [TxMap.bytes y,TxMap.bytes (PaymentPacket.signingBytes second),idBytes q]
  some (before ++ one ++ charge ++ extra ++ both ++ mixed)

#eval show IO Unit from do
  let some arrays := checkAll | throw (IO.userError "fixture replay failed")
  for xs in arrays do IO.println (xs.map Fin.val)
