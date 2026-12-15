import ProposalApply
import ProposalCancel
import ProposalPayload

/-! Independent fixture for synthetic observations after proposal dispatch. -/
open XRPL ProposalHelpers

def opt (n : Nat) : Option Nat := if n == 0 then none else some (n-1)
def code (n : Option Nat) := (n.map Nat.succ).getD 0
def account (n : Nat) : Option Nat := if n == 0 then none else some n
def flag (m i : Nat) : Option (List Nat) := if m.testBit i then some [7] else none

def readTx : List Nat → Option Tx
  | [k,f,i,a,d,s,t,l,p,m,g] =>
    some {
      kind := opt k, flags := opt f,
      inner := if i == 0 then [] else [some 0,opt (i-1)],
      account := a, delegate := account d, sequence := s, ticket := opt t,
      lastLedger := opt l, pubKey := if p == 0 then none else if p == 1 then some [] else some [3,4,5],
      txnSignature := flag m 0, signers := flag m 1, batchSigners := flag m 2,
      counterpartySignature := flag m 3, sponsorSignature := flag m 4,
      signature := flag m 5, masterSignature := flag m 6,
      payload := if g == 0 then [] else [(131075,NativeWire.putBE 4 (g-1))]}
  | _ => none

def mask (x : Tx) :=
  [x.txnSignature,x.signers,x.batchSigners,x.counterpartySignature,x.sponsorSignature,
    x.signature,x.masterSignature].foldr (fun v n => 2*n + v.isSome.toNat) 0

def txValues (x : Tx) : List Nat :=
  let idx := if x.inner.isEmpty then 0 else 1 + code (x.inner[1]?.join)
  let pub := if x.pubKey.isNone then 0 else if x.pubKey == some [] then 1 else 2
  let field := x.payload.head?.bind (fun p => (NativeWire.getBE 4 p.2).map Prod.fst)
  [code x.kind,code x.flags,idx,x.account,x.delegate.getD 0,x.sequence,
   code x.ticket,code x.lastLedger,pub,mask x,code field]

def rowValues : Option Row → List Nat
  | none => [0]
  | some r => [1,r.owner,code r.expiration,r.page,r.sponsor.getD 0] ++ txValues r.tx

def listObs (owner : Nat) : Nat → ProposalCreate.SignerList
  | 0 => .absent
  | 1 => .entries [300,400]
  | 2 => .entries [300,owner]
  | _ => .corrupt

def create (xs : List Nat) : Option (List Int) := do
  let owner::outer::exp::inspect::localOK::state::targetList::grant::funded::delegateList::
      existsTicket::duplicate::found::reserve::page::sponsor::rest := xs | none
  let tx ← readTx rest
  let x : ProposalCreate.Packet := ⟨owner,opt outer,exp,tx⟩
  let v : ProposalCreate.View := ⟨100,200,state != 0,state == 2,listObs owner targetList,
    grant,funded == 1,listObs owner delegateList,existsTicket == 1,duplicate == 1⟩
  let facts : ProposalApply.Facts := ⟨found == 1,reserve,opt page,account sponsor⟩
  let inner : Option Int := if inspect == 0 then some 0 else if inspect == 1 then some (-298) else none
  let f := ProposalCreate.flight x inner (localOK == 1)
  let c := if f != 0 then 999 else ProposalCreate.claim x v
  let result := ProposalApply.execute x inner (localOK == 1) v facts
  let a := if c != 0 then 999 else result.code
  let units := if tx.kind.isSome then proposalOwnerCount tx else 999
  return [f,c,a,(isValidProposalTxnType tx).toNat,(hasSignatureField tx).toNat,
    (hasEmptySigningPubKey tx).toNat,units,result.delta] ++ (rowValues result.row).map Int.ofNat

def cancel (direct : Bool) (xs : List Nat) : Option (List Int) := do
  let who::id::present::exp::right::existsRow::removed::found::sponsor::rest := xs | none
  let tx ← readTx rest
  let old : Option Row := if present == 0 then none else some ⟨40,tx,opt exp,33,account sponsor⟩
  let facts : DeleteFacts := ⟨right == 1,existsRow == 1,removed == 1,found == 1⟩
  let f := if direct then 999 else ProposalCancel.flight id
  let c := if f != 0 then 999 else ProposalCancel.claim id who 100 200 old
  let r := if direct then deleteProposal old facts else ProposalCancel.execute id who 100 200 old facts
  let a := if direct || c == 0 then r.code else 999
  return [f,c,a,(isTerminal 100 200 (opt exp) tx).toNat,r.delta] ++ (rowValues r.row).map Int.ofNat

def payload (xs : List Nat) : Option (List Int) := do
  let present::tail := xs | none
  let x ← readTx (tail.take 11)
  let y ← readTx (tail.drop 11)
  let lookup : Ticket → Option Row := fun k =>
    if present == 1 && proxy x == some k then some ⟨40,x,none,33,none⟩ else none
  let parts (t : Tx) := let bs := ProposalPayload.bytes t; bs.length :: bs
  let result := [(payloadMatches x y).toNat,(canConsumeTicket lookup y).toNat] ++ parts x ++ parts y
  return result.map Int.ofNat

def readCase (line : String) : Option (List Int) := do
  let mode::cells := line.splitOn " " | none
  let xs := cells.map String.toNat!
  match mode with
  | "C" => create xs
  | "X" => cancel false xs
  | "D" => cancel true xs
  | "P" => payload xs
  | _ => none

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := readCase line | throw (IO.userError "bad proposal fixture row")
    IO.println (String.intercalate " " (result.map toString))
