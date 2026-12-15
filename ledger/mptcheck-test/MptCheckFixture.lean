import MptEndpoint

open XRPL
open XRPL.MptEndpoint

def b (n : Nat) := n == 1
def bit (z i : Nat) := z.testBit i
def n (v : Nat) := Int.ofNat v
def emit (v : Bool) := n v.toNat

def checkTest (c : Context) (f : Facts) (z : Nat) : List Int :=
  let seen k := if bit z k then [asset c] else []
  let (code,s) := check c f ⟨seen 8,seen 6,seen 7⟩
  let extra := if code == 0 then [emit c.crossing,n c.src,n c.dst] else []
  [code,emit (code == 0),emit (s.direct0.contains (asset c)),emit (s.direct1.contains (asset c))] ++ extra

def limits (c : Context) (f : Facts) (old : Option Cache) : List Int :=
  let m := maxFlow c f
  let q flag := [emit (debt c old flag),n (rate c f flag),n one]
  let d := debt c old true
  let upper prev := [emit d,n (quality c f d prev),n one]
  [m.1,emit m.2,n one] ++ q false ++ q true ++ upper false ++ upper true

def pack (a : Cache) := [n a.pay,n a.moved,n a.get,emit a.redeems]

def movement (c : Context) (f : Facts) (old : Option Cache) (op amount : Nat) : List Int :=
  let (ok,r) := if op == 2 then validate c f old amount else if op == 0 then
    (false,reverse c f amount) else (false,forward c f (old.getD (clear false)) amount)
  let has := op != 2 || old.isSome
  let sent := (r.sent.map n).getD (-1)
  [if op == 2 then emit ok else n r.cache.pay,n r.cache.get,
   emit r.created,sent,r.code,emit has] ++ if has then pack r.cache else []

def replay (xs : List Int) : Option (List Int) := do
  let _::mode::src::dst::flags::prior::funds::cap::q::tr::tail := xs | none
  let z := flags.toNat
  let p := prior.toNat
  let c : Context := ⟨src.toNat,dst.toNat,9,30,
    if bit z 4 then 30 else 11, if bit z 5 then 30 else 12,
    .mpt (if bit z 3 then 9 else 8) 30,bit z 0,bit z 1,p != 0,
    if p < 2 then none else some (.mpt (7+p) 30),bit z 2⟩
  let err k v := if bit z k then v else (0 : Int)
  let f : Facts := ⟨!(bit z 9),bit z 10,bit z 11,bit z 12,err 13 134,err 14 135,
    bit z 15,err 16 145,err 17 146,funds,if cap < 0 then none else some cap.toNat,
    q.toNat,bit z 18,bit z 19,tr.toNat,err 20 121,err 21 128,bit z 22⟩
  if mode == 0 && tail.isEmpty then return mode :: checkTest c f z
  let has::x::y::v::d::rest := tail.map Int.toNat | none
  let a : Cache := ⟨x,y,v,b d⟩
  let old := if b has then some a else none
  let data ← match mode,rest with
    | 1,[] => some (limits c f old)
    | 2,[i,j,k,r] => some (pack (adjust a ⟨i,j,k,b r⟩ f.wide))
    | 3,[op,amount] => some (movement c f old op amount)
    | _,_ => none
  return mode :: data

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := replay ((line.splitOn " ").map String.toInt!)
      | throw (IO.userError s!"invalid MPT endpoint observation {line}")
    IO.println (String.intercalate " " (values.map toString))
