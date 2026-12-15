import BridgeCreateVotes
import BridgeCommit

/-! Closed synthetic examples. The signature oracle is a fixed answer for
    these control-flow tests. The serialized values are test data. -/
namespace XRPL.BridgeCreateExamples
open BridgeSeries (View Item exec)
open BridgeWindow (Edit)
open BridgeTransfer (Accounts drops)

def spec : BridgeSetup.Spec := ⟨1,2,⟨0,0⟩,⟨0,0⟩⟩
def site : BridgeSetup.Site := ⟨2,fun _ => none,some 200,20,true,some 17⟩
def settings : BridgeSetup.Create := ⟨spec,2,⟨6,true⟩,some ⟨20,true⟩⟩
def row : BridgeSetup.Row := BridgeSetup.initial settings 17

def accounts (balance : Int) : Accounts := fun k =>
  if k = 2 then some {balance,sequence := 1,owners := 1}
  else if k = 3 ∨ k = 4 then some {balance := 10,sequence := 1}
  else none

def start := BridgeSeries.initial row (accounts 200)

def witnesses : BridgeWitness.Env :=
  ⟨2,fun k => if k = 3 ∨ k = 4 then some 1 else none,fun _ => none⟩

def transfer : BridgeTransfer.Env := ⟨20,42,fun _ _ => 10,fun _ _ => false⟩

def reads : BridgeArrival.Env :=
  ⟨witnesses,transfer,false,⟨false,false,false,false,false,false,1⟩,
    0,20,some 7,fun _ => true,fun _ _ => 0⟩

def oracle (answer : Bool) : SignedClose.Primitives :=
  ⟨fun key => key[1]?.getD 0,fun _ _ _ => false,fun _ _ _ => answer⟩

def item (k signer : Nat) : Item :=
  ⟨k,signer,signer,8,true,10+k,30,6,0xed :: List.replicate 32 signer,
    List.replicate 64 0,reads,false⟩

def publish (v : View) (x : Item) := (exec (oracle true) v x).2

def one := publish start (item 2 3)
def two := publish one (item 2 4)
def three := publish two (item 1 3)
def four := publish three (item 1 4)
def five := publish four (item 2 3)

def pending (v : View) (k : Nat) :=
  (BridgeWindow.votes (BridgeSeries.world v).window k).map BridgeWitness.Vote.signer

def owners (v : View) := ((v.accounts 2).map BridgeTransfer.Account.owners).getD 0

theorem setup : BridgeSetup.create site (fun _ => none) settings = .ok row := by rfl

theorem limits :
    BridgeWindow.gate 0 127 = 0 ∧ BridgeWindow.gate 0 128 = 182 ∧
    BridgeWindow.gate (2^64-129) (2^64-2) = 0 ∧
    BridgeWindow.gate (2^64-128) (2^64-127) = 182 := by decide

theorem reject_signature : (exec (oracle false) start (item 1 3)).1 = .skip := by decide

theorem ahead :
    (exec (oracle true) one (item 2 4)).1 = .store 2 ∧
    two.row.claimCount = 0 ∧ pending two 2 = [3,4] ∧ owners two = 2 ∧
    drops two.accounts 2 = 200 := by decide

theorem no_automatic_advance :
    (exec (oracle true) three (item 1 4)).1 = .consume 1 [3,4] ∧
    four.row.claimCount = 1 ∧ pending four 1 = [] ∧ pending four 2 = [3,4] ∧
    owners four = 2 ∧ drops four.accounts 11 = 30 ∧ drops four.accounts 12 = 0 := by decide

theorem next_vote :
    (exec (oracle true) four (item 2 3)).1 = .consume 2 [3,4] ∧
    five.row.claimCount = 2 ∧ owners five = 1 ∧ pending five 2 = [] ∧
    drops five.accounts 2 = 128 ∧ drops five.accounts 11 = 30 ∧ drops five.accounts 12 = 30 ∧
    drops five.accounts 3 = 16 ∧ drops five.accounts 4 = 16 := by decide

theorem past : (exec (oracle true) five (item 2 4)).1 = .skip := by decide

def tight := BridgeSeries.initial row (accounts 45)
def held := publish tight (item 1 3)
def unfunded := publish held (item 1 4)

theorem rolled_back :
    (exec (oracle true) held (item 1 4)).1 = .skip ∧ unfunded.row.claimCount = 0 ∧
    pending unfunded 1 = [3] ∧ owners unfunded = 2 ∧ drops unfunded.accounts 2 = 45 ∧
    drops unfunded.accounts 11 = 0 ∧ drops unfunded.accounts 3 = 10 ∧
    drops unfunded.accounts 4 = 10 := by decide

def tagged := BridgeSeries.initial {row with reward := 26}
  (BridgeTransfer.put (accounts 30) 11 {balance := 10,sequence := 1,tag := true})
def large (signer : Nat) : Item := {item 1 signer with reward := 26}
def staged := publish tagged (large 3)
def spent := publish staged (large 4)

def outcome (v : View) (x : Item) :=
  BridgeArrival.final (BridgeSeries.env (oracle true) v.row.spec x) (BridgeSeries.world v)
    (BridgeSeries.request (oracle true) v.row.spec x) 2 [3,4]

theorem selected_code :
    let first := outcome held (item 1 4)
    let second := outcome staged (large 4)
    first.main = 0 ∧ first.reward = some 104 ∧ BridgeFinalize.ter first = 104 ∧
    first.applied = false ∧ second.main = 143 ∧ second.reward = some 104 ∧
    BridgeFinalize.ter second = 143 ∧ second.applied = true := by decide

theorem partial_rewards :
    (exec (oracle true) staged (large 4)).1 = .consume 1 [3,4] ∧ spent.row.claimCount = 1 ∧
    pending spent 1 = [] ∧ owners spent = 1 ∧ drops spent.accounts 2 = 17 ∧
    drops spent.accounts 11 = 10 ∧ drops spent.accounts 3 = 23 ∧
    drops spent.accounts 4 = 10 := by decide

theorem failed_removal :
    let bad := {large 4 with reads := {reads with remove := fun _ => false}}
    let rejected := publish staged bad
    (exec (oracle true) staged bad).1 = .skip ∧ rejected.row.claimCount = 0 ∧
    pending rejected 1 = [3] ∧ owners rejected = 2 ∧ drops rejected.accounts 2 = 30 ∧
    drops rejected.accounts 3 = 10 := by decide

theorem repeated_vote :
    let repeated := publish one (item 2 3)
    pending repeated 2 = [3] ∧ owners repeated = 2 ∧ repeated.row.claimCount = 0 := by decide

theorem clear_minimum :
    let change : BridgeSetup.Modify := ⟨spec,2,none,none,0x10000⟩
    let s := BridgeSeries.store start
    BridgeSetup.modify s true s change = .ok {row with minimum := none} := by rfl

theorem source_commit :
    let s := BridgeSeries.store start
    let x : BridgeCommit.Request := ⟨spec,9,11,⟨30,true⟩,⟨6,true⟩⟩
    let a := BridgeTransfer.put (accounts 200) 9 {balance := 50}
    (match BridgeCommit.commit transfer a 51 s x with
      | .error err => (err,0,0,0)
      | .ok (r,v) => (0,r.createCount,drops v 9,drops v 2)) = ((0:Int),1,14,236) := by decide

end XRPL.BridgeCreateExamples
