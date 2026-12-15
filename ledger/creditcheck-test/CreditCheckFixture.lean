import DirectIou

open XRPL.DirectIou

open XRPL.IouAmount

def profile (s r : Int) : Config :=
  let scale : Scale := match s with
    | 0 => .small | 1 => .legacy | 2 => .large320 | _ => .large330
  let mode : Mode := match r with
    | 0 => .nearest | 1 => .towardZero | 2 => .down | _ => .up
  ⟨scale,mode⟩

def encode (x : Amount) : List Int := [x.mantissa,x.exponent]

def b (n : Int) := n == 1
def n (v : Nat) := Int.ofNat v
def bit (z : Int) (k : Nat) := z.toNat.testBit k
def emit (v : Bool) := n v.toNat
def fieldValue (i : Int) := if i < 0 then none else some i.toNat
def cache (z : Cache) := encode z.pay ++ encode z.moved ++ encode z.get ++ [emit z.redeems]

def observed (r : Result) :=
  [1] ++ cache r.cache ++ match r.sent with
    | none => [0]
    | some sent => [1,n r.issuer] ++ encode sent

def runCase (op : Int) (cfg : Config) (c : Context) (f : Facts)
    (old : Option Cache) (a next : Cache) : Except Error (List Int) := do
  let request := next.pay
  if op == 0 then
    let (cap,d) ← maxFlow cfg c f request
    let pass forward :=
      let (q,r) := qualities c f d forward
      [emit (debt f old forward),n q,n r]
    let bound prior :=
      let ((q,r),dir) := upper c f old prior
      [emit dir,n q,n r]
    return encode cap ++ [emit d,n (quality c f false),n (quality c f true)] ++
      pass false ++ pass true ++ bound false ++ bound true
  if op == 1 then return cache (← adjust cfg a next)
  if op == 4 then
    let (ok,z) ← validate cfg c f old request
    return [emit ok] ++ match z with
      | none => encode zero ++ [0,0]
      | some r => encode r.cache.get ++ observed r
  let r ← if op == 2 then reverse cfg c f request else forward cfg c f a request
  return encode r.cache.pay ++ encode r.cache.get ++ observed r

def replay (xs : List Int) : Option (List Int) := do
  let _::op::s::r::src::dst::mask::prev::tr::li::hi::lo::ho::args := xs | none
  let m::e::k::j::has::dir::x::xx::y::yy::z::zz::p::pp::t := args | none
  let c : Context := ⟨src.toNat,dst.toNat,19,bit mask 0,bit mask 1,bit mask 2⟩
  let line : Line := ⟨fieldValue li,fieldValue hi,fieldValue lo,fieldValue ho⟩
  let f : Facts := ⟨if bit mask 3 then some line else none,⟨m,e⟩,⟨k,j⟩,prev.toNat,
    bit mask 4,bit mask 5,tr.toNat⟩
  let a : Cache := ⟨⟨x,xx⟩,⟨y,yy⟩,⟨z,zz⟩,b dir⟩
  let old := if b has then some a else none
  let next : Cache ← match t with
    | [] => some ⟨⟨p,pp⟩,zero,zero,false⟩
    | [i,ie,o,oe,d] => some ⟨⟨p,pp⟩,⟨i,ie⟩,⟨o,oe⟩,b d⟩
    | _ => none
  return op :: match runCase op (profile s r) c f old a next with
    | .error .division => [1]
    | .error .overflow => [2]
    | .ok data => 0 :: data

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid direct execution observation {line}")
    IO.println (String.intercalate " " (values.map toString))
