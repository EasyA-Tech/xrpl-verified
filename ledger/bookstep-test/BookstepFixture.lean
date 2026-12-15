import StepPolicyQuality
import StepPolicyCheck
import BookStep

/-! Integer observations of BookStep::check, per-policy methods, and forEachOffer. -/
open XRPL
open OfferCreate (Asset)
open StepPolicy (Book Policy)
open BookStep (Offer Context Amounts)

def asset : Nat → Asset
  | 0 => .issue 0 0
  | 1 => .issue 7 11
  | 2 => .issue 8 12
  | 3 => .mpt 7 13
  | 4 => .mpt 8 14
  | 5 => .issue 7 0
  | 6 => .issue 0 16
  | _ => .mpt 9 0

def optionalID (n : Nat) : Option Nat := if n == 0 then none else some n
def direct (n : Nat) : Option Nat := if n >= 3 then some n else none
def addIf (on : Bool) (a : Asset) := if on then [a] else []

def verify (xs : List Nat) : Option (List Int) := do
  let [ik,ok,src,prev,first,bits,ii,io,line,ti,tout,seen] := xs | none
  let a := asset ik
  let b := asset ok
  let p : Policy := {src := src,prevSrc := direct prev,prevBook := prev == 1}
  let book : Book := ⟨a,b,b,prev != 0⟩
  let l : Option StepPolicyCheck.Line := if line == 0 then none else
    some ⟨(line-1).testBit 0,(line-1).testBit 1⟩
  let facts : StepPolicyCheck.Facts := ⟨first == 1,bits.testBit 0,ii == 1,io == 1,l,ti,tout⟩
  let before : StepPolicyCheck.Seen := ⟨addIf (seen.testBit 0) b,
    addIf (seen.testBit 1) b ++ addIf (seen.testBit 3) a,addIf (seen.testBit 2) b⟩
  let (rc,s) := StepPolicyCheck.check p book facts before
  return [0,rc,(s.books.any (·.same b)).toNat,(s.direct0.any (·.same a)).toNat,
    (s.direct0.any (·.same b)).toNat,(s.direct1.any (·.same b)).toNat]

def rules (bits : Nat) : Activation.Rules :=
  let ids := [AmendmentTable.featureMPTokensV2.id,AmendmentTable.fixCleanup3_5_0.id,
    AmendmentTable.fixCleanup3_3_0.id]
  ⟨[],ids.zipIdx.filterMap (fun p => if bits.testBit p.2 then some p.1 else none)⟩

def encodeQ (q : Option Nat) : List Nat := [q.isSome.toNat,q.getD 0]
def counted (xs : List Nat) := xs.length :: xs

def exercise (xs : List Nat) : Option (List Nat) := do
  let _::crossing::defaultPath::limit::src::dst::amm::multi::prev::ik::ok::deliver::rest := xs | none
  let [_,_,_,ti,tout,_,_,tradeIn,tradeOut,pool,owner,q,_,_,_,_,_,_,sendIn,sendOut,_] := rest | none
  let p : Policy := ⟨crossing == 1,defaultPath == 1,limit,src,dst,amm == 1,multi == 1,
    direct prev,prev == 1⟩
  let b : Book := ⟨asset ik,asset ok,asset deliver,prev != 0⟩
  let c : StepPolicy.Checks := ⟨tradeIn,tradeOut,if sendIn == 1 then 0 else 139,
    if sendOut == 1 then 0 else 139⟩
  let (i,o) := StepPolicy.rates p owner ti tout (pool == 1)
  return [1,(StepPolicy.selfCross p owner q).toNat,(StepPolicy.checkQuality p q).toNat] ++
    encodeQ (StepPolicy.threshold p q) ++ [i,o,StepPolicy.rate b.input b.deliver dst ti,
      StepPolicy.rate b.output b.deliver dst tout,(StepPolicy.checkMPTDEX p b owner c).toNat]

def divide (x n d : Nat) (up : Bool) : Option Nat :=
  let amount := (x*n + (if up then d-1 else 0))/d
  if amount < 2^63 then some amount else none

def math : BookStep.Math := {
  ratio := divide
  limitIn := fun a n up => (divide a.get n a.pay up).map (fun y => ⟨n,y⟩)
  limitOut := fun a n up => (divide a.pay n a.get up).map (fun x => ⟨x,n⟩) }

def readOffer (b : Book) (available ti tout key : Nat) (xs : List Nat) :
    Option (Offer × List Nat) := do
  let owner::q::x::y::f::u::normal::pristine::sendIn::sendOut::action::tail := xs | none
  let o : Offer := {
    key := optionalID key
    owner := owner
    quality := q
    amount := ⟨x,y⟩
    funded := key == 0 || (owner == b.output.issuer && !b.output.token)
    funds := f
    unchanged := u == 1
    auth := if normal == 1 then 0 else 134
    cancelAuth := if pristine == 1 then 0 else 134
    checks := ⟨ti,tout,if sendIn == 1 then 0 else 139,if sendOut == 1 then 0 else 139⟩
    available := available
    callback := if action == 2 then none else some (action == 1) }
  return (o,tail)

def readStream (b : Book) (available ti tout : Nat) : Nat → List Nat → Option (List BookStep.Next)
  | 0,[] => some []
  | n+1,raw::drop::counter::key::tail => do
      let (o,rest) ← if key == 0 then pure (none,tail) else do
        let (a,rest) ← readOffer b available ti tout key tail
        pure (some a,rest)
      let more ← readStream b available ti tout n rest
      return ⟨optionalID raw,(optionalID drop).toList,counter,o⟩ :: more
  | _,_ => none

def encode (c : BookStep.Call) : List Nat :=
  [c.key.getD 0,c.offer.pay,c.offer.get,c.step.pay,c.step.get,c.gives,c.inRate,c.outRate,c.limited.toNat]

def each (xs : List Nat) : Option (List Nat) := do
  let bits::crossing::defaultPath::limit::src::dst::amm::multi::prev::ik::ok::deliver::rest := xs | none
  let domain::redeem::pays::ri::ro::maximum::avail::ti::tout::pool::tail := rest | none
  let p : Policy := ⟨crossing == 1,defaultPath == 1,limit,src,dst,amm == 1,multi == 1,
    direct prev,prev == 1⟩
  let b : Book := ⟨asset ik,asset ok,asset deliver,prev != 0⟩
  let context : Context := ⟨p,b,optionalID domain,redeem == 1,pays == 1,ri,ro,optionalID maximum⟩
  let (poolOffer,rest) ← if pool == 0 then pure (none,tail) else do
    let (a,rest) ← readOffer b avail ti tout 0 tail
    pure (some a,rest)
  let n::data := rest | none
  let stream ← readStream b avail ti tout n data
  let r := BookStep.run (rules bits) context math stream poolOffer
  return [2,r.overflow.toNat,r.counter] ++ counted r.permanent ++
    [r.ammQueries.length] ++ r.ammQueries.flatMap encodeQ ++
    [r.calls.length] ++ r.calls.flatMap encode


def compose (behavior : Nat) : StepPolicyQuality.Compose :=
  fun o i q => if behavior == 1 then .overflow else if behavior == 2 then .exception
    else .ok (q + (if o == i then 0 else 3*i+o))

def terms (behavior : Nat) : StepPolicyQuality.Terms := {
  constant := fun q => if behavior == 3 then .overflow else .ok (.constant q)
  amm := fun q => if behavior == 4 then .overflow else .ok (.curve q)
  combine := fun f g => match f,g with
    | .constant q,.curve n => if behavior == 5 then .overflow else .ok (.curve (q+n))
    | _,_ => .exception }

def debt : StepPolicyQuality.Debt → Nat
  | .issues => 0
  | .redeems => 1

def describeBound (d : StepPolicyQuality.Debt) : Crossing.Calc (Option Nat) → List Nat
  | .ok none => [0,0,debt d]
  | .ok (some q) => [1,q,debt d]
  | .overflow => [3,0,0]
  | .exception => [4,0,0]

def describeFunc (d : StepPolicyQuality.Debt) :
    Crossing.Calc (Option StepPolicyQuality.Function) → List Nat
  | .ok none => [0,0,debt d]
  | .ok (some (.constant q)) => [1,q,debt d]
  | .ok (some (.curve q)) => [2,q,debt d]
  | .overflow => [3,0,0]
  | .exception => [4,0,0]

def rank (xs : List Nat) : Option (List Nat) := do
  let bits::crossing::defaultPath::limit::src::dst::amm::multi::prev::ik::ok::deliver::rest := xs | none
  let [domain,redeem,pays,ri,ro,_,_,_,_,lob,pool,behavior] := rest | none
  let p : Policy := ⟨crossing == 1,defaultPath == 1,limit,src,dst,amm == 1,multi == 1,
    direct prev,prev == 1⟩
  let b : Book := ⟨asset ik,asset ok,asset deliver,prev != 0⟩
  let x : StepPolicyQuality.Context := ⟨p,b,if redeem == 1 then .redeems else .issues,pays == 1,ri,ro⟩
  let r := rules bits
  let fix33 := Activation.enabled r AmendmentTable.fixCleanup3_3_0.id
  let query := StepPolicyTip.request p (domain != 0) fix33 (optionalID lob)
  let picked := StepPolicyTip.tip p (domain != 0) fix33 (optionalID lob) (fun _ => optionalID pool)
  let detail := match picked with
    | none => [0,0]
    | some t => [if t.isAMM then 2 else 1,t.quality]
  let (value,dir) := StepPolicyQuality.upper r (compose behavior) x picked
  let (f,d) := StepPolicyQuality.getFunction r (compose behavior) x (terms behavior) picked
  return [3,query.isSome.toNat] ++ encodeQ query.join ++ detail ++
    describeBound dir value ++ describeFunc d f

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let _::mode::xs := (line.splitOn " ").map String.toNat!
      | throw (IO.userError "bad book-step input")
    let some values := (if mode == 0 then verify xs else
      (if mode == 1 then exercise xs else if mode == 3 then rank xs else each xs).map (List.map Int.ofNat))
      | throw (IO.userError "bad book-step observation")
    IO.println (String.intercalate " " (values.map toString))
