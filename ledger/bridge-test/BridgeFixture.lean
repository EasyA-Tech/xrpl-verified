import BridgeFinalize
import BridgeShare

/-! Numeric adapter for native bridge differential cases. -/
open XRPL
open XRPL.BridgeTransfer (Account Accounts)

def make (id : Nat) (amount : Int) (flags : Nat := 0) : Option Account :=
  some {balance := amount,sequence := 100+id,owners := 2,
        tag := flags % 2 == 1,restricted := flags >= 2}

def accounts (door owner : Int) (state : Nat) : Accounts
  | 1 => make 1 door
  | 2 => make 2 owner (state-3)
  | 3 => if state == 0 then none else make 3 40 (if state < 4 then state-1 else 0)
  | 4 => make 4 60
  | 6 => make 6 12 2
  | 7 => make 7 70 1
  | _ => none

def triple : Option Account → List Int
  | none => [-1,-1,-1]
  | some a => [a.balance,a.sequence,a.owners]

def readCase (xs : List Nat) : IO String := do
  let v2::keep::dst::owner::amount::pool::tag::bypass::present::dir::auth::bank::
      funds::state::count::rewards := xs | throw (IO.userError "short bridge row")
  if rewards.length != count then throw (IO.userError "bad reward count")
  let env : BridgeTransfer.Env := ⟨10,9876,fun _ _ => 7,fun _ _ => auth == 1⟩
  let input : BridgeFinalize.Input :=
    {door := 1,dst,owner,amount,pool,rewards,
     share := BridgeShare.divide (v2 == 1) pool count,
     tag := tag == 1,bypass := bypass == 1,keep := keep == 1,
     claimPresent := present == 1,dirOK := dir == 1}
  let r := BridgeFinalize.run env (accounts bank funds state) input
  let code := BridgeFinalize.ter r
  let fields : List Int := [r.main,r.reward.getD 999,r.removal.getD 999,code,
    (code == 0).toNat,r.applied.toNat,r.removed.toNat]
  let values := [1,2,3,4,5,6,7].flatMap fun k => triple (r.accounts k)
  return String.intercalate " " ((fields ++ values).map toString)

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let mode::cells := line.splitOn " " | throw (IO.userError "missing mode")
    let xs := cells.map String.toNat!
    match mode,xs with
    | "D",[v2,pool,count] => IO.println (BridgeShare.divide (v2 == 1) pool count)
    | "F",row => IO.println (← readCase row)
    | _,_ => throw (IO.userError "malformed case")
