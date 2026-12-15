import StrandSelect
import StrandSelectFold
import StrandSelectPrior
import StrandSelectLimit
import Strand

open XRPL
open XRPL.Strand

def opt (n : Nat) : Option Nat := if n == 0 then none else some n

def initial (state i : Nat) : Cache :=
  ⟨if (i+state)%2 == 1 then some ⟨21+i,31+i⟩ else none,7*(i+1)+state,state == 2 && i == 0⟩

def direction : Dir → Nat
  | .reverse => 0
  | .forward => 1
  | .valid => 2

def observation (first e₁ second e₂ : Nat) (r : Request) : Reply :=
  let op := if r.serial == first then e₁ else if r.serial == second then e₂ else 0
  let d := direction r.dir
  let x := r.amount + (if d == 0 then r.index+1 else 0) + (op == 3).toNat
  let y := if op == 2 then 0 else if op == 1 then max 1 (r.amount/2)
    else r.amount + (if d == 0 then 0 else r.index+1) + (op == 4).toNat
  let a : BookStep.Amounts := ⟨x+(if op == 6 then 101 else 0),y+(if op == 6 then 202 else 0)⟩
  let c := r.serial*100+r.index*10+d
  {amount := ⟨x,y⟩
   cache := ⟨some a,r.prior.used+3+r.index+d,r.prior.inactive || op == 9⟩
   sandbox := 1000+c
   funds := 2000+c
   permanent := [90+r.index,51+r.serial%3]
   valid := op != 5
   flow := if op == 7 then some 128 else none
   overflow := op == 8}

def cacheFields (c : Cache) : List Nat :=
  let a := c.amount.getD ⟨0,0⟩
  [c.amount.isSome.toNat,a.pay,a.get,c.used,c.inactive.toNat]

def callFields (r : Request) : List Nat :=
  [r.index,direction r.dir,r.amount,r.sandbox,r.funds] ++ cacheFields r.prior ++ [r.serial]

def test (debug : Bool) (xs : List Nat) : Option (List Nat) := do
  let [xi,xo,n,capped,cap,wanted,state,first,e₁,second,e₂] := xs | none
  let cfg : Config := ⟨xi == 1,xo == 1,debug,17⟩
  let maximum := if capped == 1 then some cap else none
  let z := Strand.run cfg ((List.range n).map (initial state)) maximum wanted
    (observation first e₁ second e₂)
  if z.reason == some .absentCache then none else
    return [z.success.toNat,z.amount.pay,z.amount.get,z.sandbox.getD 0,z.used,z.inactive.toNat,
      z.overflow.toNat,z.permanent.length] ++ z.permanent ++ [z.trace.length] ++
      z.trace.flatMap callFields ++ [z.steps.length] ++ z.steps.flatMap cacheFields

open XRPL.StepPolicyQuality (Debt parity)
open XRPL.StrandSelectFold (Step)

def rank (xs : List Nat) : Option (List Nat) := do
  let n::a::b::offset::push::qs := xs | none
  guard (n == qs.length)
  let q : Nat → Option Nat := fun i => qs[i]?.bind opt
  let x := StrandSelect.start q (opt a) (StrandSelect.init (List.range n))
  let y := (StrandSelect.get x push).elim x (StrandSelect.push x)
  let z := StrandSelect.start q (opt b) (StrandSelect.rest y offset)
  return [StrandSelect.size x] ++ x.cur ++ [StrandSelect.size z] ++ z.cur

structure Entry where
  a : Nat
  b : Nat
  flip : Bool
  constant : Bool

def decode : Nat → List Nat → Option (List Entry)
  | 0,[] => some []
  | n+1,a::b::flip::constant::xs => do
    return ⟨a,b,flip == 1,constant == 1⟩ :: (← decode n xs)
  | _,_ => none

def bound (e : Entry) : Step Nat := fun d =>
  (opt (if d == .redeems then e.b else e.a),
   if (d == .redeems) != e.flip then .redeems else .issues)

def curveEntry (e : Entry) : Step (Bool × Nat) := fun d =>
  let (v,k) := bound e d
  (v.map (fun q => (e.constant,q)),k)

def near (a b : Nat) : Bool :=
  a == b || decide ((max a b - min a b)*10^9 < max a b)

def pricing (xs : List Nat) : Option (List Nat) := do
  let v2::kind::remaining::threshold::present::center::above::meets::n::rest := xs | none
  let entries ← decode n rest
  let q := StrandSelectFold.upper (fun a b => if a == parity then b else 17*a+b)
    (entries.map bound)
  let combined := StrandSelectFold.curve (α := Bool × Nat)
    (fun x y => (x.1 && y.1,17*x.2+y.2)) (entries.map curveEntry)
  let curve : Option StrandSelectLimit.Curve := combined.map fun (c,tag) =>
    let f := fun limit =>
      let rounded := center+tag%5+limit%3
      if present == 0 then none else
        some (StrandSelectLimit.Target.mk rounded (rounded-above) (above == 1) (meets == 1))
    ⟨c,f,near⟩
  let output := StrandSelectLimit.limitOut (v2 == 1) (kind != 2) curve remaining threshold
  return [q.isSome.toNat,q.getD 0,output]

def auth (i x b c : Nat) : StrandSelectPrior.Auth :=
  ⟨i == 1,x == 1,b == 1,c == 1⟩

def causal (xs : List Nat) : Option (List Nat) := do
  let [fix,present,expired,before,after,i,x,b,c,j,y,u,v] := xs | none
  let offer : StrandSelectPrior.Offer := ⟨expired == 1,before,after,auth i x b c,auth j y u v⟩
  return [(StrandSelectPrior.prior (fix == 1) (if present == 1 then some offer else none)).toNat]

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let _::mode::xs := (line.splitOn " ").map String.toNat!
      | throw (IO.userError "invalid strand input")
    let some result := (if mode < 2 then test (mode == 1) xs else if mode == 2 then rank xs
      else if mode == 3 then pricing xs else causal xs)
      | throw (IO.userError s!"invalid strand observation {line}")
    IO.println (String.intercalate " " ((mode::result).map toString))
