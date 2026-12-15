import StepCache

open XRPL
open XRPL.StepPass
open XRPL.BookStep (Amounts Call)

def divide (x n d : Nat) (up : Bool) : Option Nat :=
  let amount := (x*n + (if up then d-1 else 0))/d
  if amount < 2^63 then some amount else none

def math : BookStep.Math := {
  ratio := divide
  limitIn := fun a n up => (divide a.get n a.pay up).map (fun y => ⟨n,y⟩)
  limitOut := fun a n up => (divide a.pay n a.get up).map (fun x => ⟨x,n⟩) }

def parseItems : Nat → List Nat → Option (List Item)
  | 0,[] => some []
  | n+1,key::x::y::sx::sy::gives::ri::ro::limited::fully::xs => do
    let k := if key == 0 then none else some key
    let a : Call := ⟨k,⟨x,y⟩,⟨sx,sy⟩,gives,ri,ro,limited == 1⟩
    return ⟨a,fully == 1⟩ :: (← parseItems n xs)
  | _,_ => none

def useFields (a : Call) : List Nat :=
  [a.key.getD 0,a.offer.pay,a.offer.get,a.step.pay,a.step.get,a.gives]

def cacheFields : Option Amounts → List Nat
  | none => [0,0,0]
  | some a => [1,a.pay,a.get]

def comparePass (xs : List Nat) : Option (List Nat) := do
  let _::mode::_::out::bits::target::present::pay::get::inactive::count::n::tail := xs | none
  let items ← parseItems n tail
  let prior : Amounts := ⟨pay,get⟩
  let old := if present == 1 then some prior else none
  let skip := bits%2 == 1
  let token := out == 1
  let empty := mode == 2 && old.isNone
  let dir := if mode == 0 then Direction.reverse else Direction.forward prior
  let s : StepPass.State :=
    if empty then {} else StepPass.run math ⟨dir,target,token,skip⟩ {} items
  if s.error == some .negativeCorrection then none else
    let aborted := s.error.isSome
    let status := if s.error == some .arithmetic then 1 else
      if s.error == some .dry && mode != 2 then 2 else 0
    let result := if status != 0 then [0,0] else
      if mode == 2 then
        let r := StepCache.recheck math token skip old target items
        [r.1.toNat,r.2]
      else [s.total.pay,s.total.get]
    let cache := if empty || (mode != 0 && aborted) then old else StepCache.result s
    let consumed := if empty || aborted then 0 else count
    let stopped := inactive == 1 || consumed >= 1000
    return [mode,status] ++ result ++ cacheFields cache ++
      [consumed,stopped.toNat,s.more.toNat,s.skipped.length] ++
      s.skipped.reverse.map (fun k => k.getD 0) ++ [s.taken.length] ++
      s.taken.reverse.flatMap useFields

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := comparePass ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError s!"invalid integral pass observation {line}")
    IO.println (String.intercalate " " (values.map toString))
