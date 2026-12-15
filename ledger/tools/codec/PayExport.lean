import PaySignedFixture

/-! Offline vectors from the actual signed history function. -/
namespace XRPL.PayExport
open SHAMap PaySignedFixture
open TreeUpdate (get)
open PayPath (Child)
open RootVector (src dst)

def digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 55+n)

def hex (xs : Blob) : String :=
  xs.foldl (fun s x => (s.push (digit (x.val / 16))).push (digit (x.val % 16))) ""

def headerBytes (h : Finality.Header) : List Blob :=
  [Finality.preimage h, (SHAHalf.full (Finality.preimage h)).take 32]

def outputs (d : Child) (page : Bool) : Option (List Blob) := do
  let [m] := d.marks | none
  let t := d.block.state.tree
  let x ← get t (key src)
  let y ← get t (key dst)
  let f ← get t feeKey
  let hashes ← get t recentKey
  let extra ← if page then (get t pageKey).map List.singleton else some []
  let leaf ← get d.block.tx (TxMap.txID SHAHalf.hash m.receipt)
  some ([x,y,f,hashes] ++ extra ++ [Record.labels d.marks m.receipt,leaf,
    List.ofFn d.block.header.state,List.ofFn d.block.header.txs] ++ headerBytes d.block.header)

def collect (seq : Nat) (enabled : Bool) : Option (List Blob) := do
  let s ← initial seq
  let ([d,e],_) ← PaySignedFast.run sys s [one enabled,two] | none
  let first ← outputs d false
  let second ← outputs e true
  some (headerBytes s.header ++ first ++ second)

#eval show IO Unit from do
  for (n,r) in [(3,true),(0,false),(0,true)] do
    let some samples := collect n r | throw (IO.userError "history export failed")
    for bs in samples do IO.println (hex bs)

end XRPL.PayExport
