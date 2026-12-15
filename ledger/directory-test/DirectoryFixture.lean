import DirectoryChain

/-! Numeric fixtures for ordinary linked directories. -/
open XRPL XRPL.DirectoryChain

def parseRows : Nat → List Nat → Option (List (Nat × List Nat) × List Nat)
  | 0,xs => some ([],xs)
  | n+1,p::len::xs => do
    guard (xs.length >= len)
    let (rows,more) ← parseRows n (xs.drop len)
    return ((p,xs.take len)::rows,more)
  | _,_ => none

def initRows (rows : List (Nat × List Nat)) : State :=
  ⟨!rows.isEmpty, rows.tail.map Prod.fst, fun p => (rows.lookup p).getD []⟩

def act (s : State) (op flag p i : Nat) : Option (Nat × Nat × State) := do
  if op < 2 then
    let d := if op == 0 then Dir.owner 42 else Dir.book 42
    match add (flag == 1) d s i with
    | .ok page t => return (1,page,t)
    | .duplicate => return (2,0,s)
    | .full => return (0,0,s)
  else
    guard (op == 2 || op == 3)
    let (t,b) := if op == 2 then remove s p i (flag == 1) else emptyDirDelete s
    return (b.toNat,0,t)

def serialize (s : State) : Option (List Nat) := do
  let ids := if s.alive then 0 :: s.pages else []
  let nodes ← ids.mapM fun n => do
    let page ← DirectoryChain.read s n
    return [n,page.prev,page.next,page.indexes.length] ++ page.indexes
  return ids.length :: nodes.flatten

def replay (s : State) : List Nat → Option (List Nat)
  | [] => some []
  | op::flag::p::i::rest => do
    let (status,page,t) ← act s op flag p i
    let state ← serialize t
    let tail ← replay t rest
    return [status,page] ++ state ++ tail
  | _ => none

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let n::xs := (line.splitOn " ").map String.toNat! | throw (IO.userError "empty case")
    let some (rows,ops) := parseRows n xs | throw (IO.userError "bad pages")
    let some values := replay (initRows rows) ops | throw (IO.userError "bad operations")
    IO.println (String.intercalate " " (values.map toString))
