import RouteBuild

open XRPL
open XRPL.FlowInterface (Query Element)
open XRPL.RouteBuild
open XRPL.OfferCreate (Asset)

def asset (t id i : Nat) : Asset := if t == 1 then .mpt id i else .issue id i
def field (a : Nat) : Option Nat := if a == 0 then none else some (a-1)
def element (a t k i b : Nat) : Element :=
  ⟨field a,if t == 0 then none else if t == 1 then some (.currency k) else
    some (.mpt (k*2^160+i)),field b⟩

def parts : Nat → List Nat → Option (List Element × List Nat)
  | 0,xs => some ([],xs)
  | m+1,a::t::k::i::b::xs => do
    let (tail,rest) ← parts m xs
    return (element a t k i b::tail,rest)
  | _,_ => none

def paths : Nat → List Nat → Option (List (List Element))
  | 0,[] => some []
  | m+1,k::xs => do
    let (head,rest) ← parts k xs
    return head :: (← paths m rest)
  | _,_ => none

def af : Asset → List Nat
  | .issue c i => [0,c,i]
  | .mpt k i => [1,k,i]

def fields : Step → List Nat
  | .xrp a last => [0,a,last.toNat,0,0,0,0]
  | .mpt a b k i => [1,a,b,k,i,0,0]
  | .direct a b c => [2,a,b,c,0,0,0]
  | .book i o => [3] ++ af i ++ af o

def factory (policy : Nat) : Make := fun _ d acc last step =>
  let code := (fields step).head!
  if policy == 1 && d then -94
  else if policy == 2 && !d then 133
  else if policy == 3 && last then -290
  else if policy == 4 && acc.length == 1 then -96
  else if policy == 5 && code == 3 then 133
  else if policy == 6 && acc.isEmpty && code == 1 then -94
  else if policy == 7 then (if d then -96 else if code == 3 then 133 else -94)
  else 0

def encode (s : List Step) : List Nat := [s.length] ++ s.flatMap fields

def replay (xs : List Nat) : Option (List Int) := do
  let _::mode::rest := xs | none
  if mode == 0 then
    let [first,last,t,k,i,a,b,c,d,e,f,g,h,j,l] := rest | none
    match toStep (first == 1) (last == 1) (element a b c d e) (element f g h j l)
        (asset t k i) with
    | none => return [0,bad]
    | some s => return [0,0] ++ (fields s).map Int.ofNat
  else
    let src::dst::kind::defaults::policy::t::k::i::u::j::h::count::tail := rest | none
    let ps ← paths count tail
    let how := if kind == 0 then FlowFinish.Mode.payment else if kind == 1 then .buy else .sell
    let q : Query := ⟨17,src,dst,asset t k i,some 100,if u == 2 then none else some (asset u j h),
      ps,defaults == 1,true,how,src,false,some 91⟩
    if mode == 1 then
      let p ← ps.head?
      let x := one q (factory policy) p
      return [1,x.code] ++ (encode x.steps).map Int.ofNat
    else
      let x := RouteBuild.run q (factory policy)
      return [2,x.code,Int.ofNat x.exception.toNat,Int.ofNat x.strands.length] ++
        (x.strands.flatMap encode).map Int.ofNat

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some result := replay ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError s!"invalid path observation {line}")
    IO.println (String.intercalate " " (result.map toString))
