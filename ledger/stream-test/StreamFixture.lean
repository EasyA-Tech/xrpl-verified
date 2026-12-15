import BookTip
import Stream

/-! Ordered post-deletion root observations and the corresponding stream tips.
    User-facing fixture values for IOUs count units of the minimum positive amount. -/
open XRPL
open OfferCreate (Amount Asset)

abbrev base : Nat := 2^64

structure Item where
  q : Nat
  child : Nat
  state : Nat
  id : Nat
  data : List Nat

def parseItems (i : Nat) : List Nat → Option (List Item)
  | [] => some []
  | q::child::state::xs => do
    guard (xs.length ≥ 15)
    let tail ← parseItems (i+1) (xs.drop 15)
    return ⟨q,child,state,1000-i,xs.take 15⟩::tail
  | _ => none
termination_by xs => xs.length
decreasing_by simp; omega

def directory (r : Item) : Nat := (if r.child == 1 then 4 else 1)*base + r.q

def front (items : List Item) (removed : List Nat) (k : Nat) : BookTip.Head :=
  let same := items.filter fun a => base+a.q == k
  if same.any (fun a => a.state == 3) then .absent else
  match same.find? (fun a => a.state < 2 && !removed.contains a.id) with
  | none => .empty
  | some a => .hit (directory a) a.id

def count (xs : List Nat) : List Nat := xs.length :: xs

def cursor (items : List Item) (s : BookTip.Cursor) (gone : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let removed := (BookTip.erase s).toList ++ gone
    let keys := [8] ++ (items.map (fun a => base+a.q)).eraseDups ++ [base*2,base*2+1]
    let v : BookTip.View := ⟨keys,front items removed,
      fun id => items.any fun a => a.id == id && a.state == 1 && !removed.contains id⟩
    let outcome := BookTip.step s v
    let c := outcome.tip
    [outcome.found.toNat,c.dir/base,c.dir%base,c.index,c.entry.toNat,c.quality] ++
      count outcome.erased.toList ++ count (outcome.tried.map (· % base)) ++
      cursor items c removed n

def asset (k side : Nat) : Asset :=
  match k with
  | 0 => .issue 0 0
  | 1 => .issue (7+side) (10+side)
  | _ => .mpt (8+side) (10+side)

def amount (a : Asset) (n : Nat) : Amount :=
  let units := if n == 10 then 1 else n
  if a.native || a.token then ⟨a,units,n == 10,0⟩
  else ⟨a,units*10^15,n == 10,if n == 0 then -100 else -96⟩

def units (a : Amount) : Int :=
  let n : Int := if a.asset.native || a.asset.token then a.mantissa else a.mantissa/10^15
  if a.negative then -n else n

def optionalID (n : Nat) : Option Nat := if n == 0 then none else some n

def rules (bits : Nat) : Activation.Rules :=
  let ids := [AmendmentTable.featureMPTokensV2.id,AmendmentTable.fixCleanup3_3_0.id,
    AmendmentTable.fixCleanup3_4_0.id,AmendmentTable.fixCleanup3_5_0.id]
  ⟨[],ids.zipIdx.filterMap (fun p => if bits.testBit p.2 then some p.1 else none)⟩

def pool : Nat → Stream.Pool
  | 0 => .none
  | 1 => .error
  | _ => .found

def tip (b : Stream.Book) (r : Item) : Option Stream.Tip := do
  let [self,expiry,domain,deep,member,authIn,authOut,p,g,funds,pristine,cp,cg,overflow,q] := r.data
    | none
  let e : Stream.Entry := {
    owner := if self == 1 then b.gets.issuer else 100+(1000-r.id)
    expiration := optionalID expiry
    domain := optionalID domain
    pays := amount b.pays p
    gets := amount b.gets g
    deep := deep == 1
    lpIn := if authIn == 1 then 0 else 144
    lpOut := if authOut == 1 then 0 else 144
    member := member == 1
    funds := amount b.gets funds
    cancelFunds := amount b.gets pristine
    clipped := if overflow == 1 then none else some (amount b.pays cp,amount b.gets cg)
    effectiveQuality := q }
  return ⟨directory r,r.id,r.q,if r.state == 0 then none else some e⟩

def process (xs : List Nat) : Option (List Int) := do
  let _::mode::bits::ik::ok::dom::ii::io::pi::po::limit::start::n::data := xs | none
  let items ← parseItems 0 data
  guard (items.length == n)
  if mode == 0 then
    return (0 :: cursor items (BookTip.start base) [] limit).map Int.ofNat
  let b : Stream.Book := ⟨asset ik 0,asset ok 1,optionalID dom,100,ii == 1,io == 1,pool pi,pool po⟩
  let tips ← (items.filter (fun a => a.q > 0 && a.state < 2)).mapM (tip b)
  let s := Stream.run (rules bits) b start limit tips
  let first : List Int := [1,s.status,s.counter,s.raw.getD 0]
  let chosen ← if s.status == 1 then do
      let some t := s.tip | none
      let some e := t.entry | none
      let some f := s.funds | none
      pure ([Int.ofNat t.index,t.quality,e.owner,units e.pays,units e.gets,units f] : List Int)
    else pure []
  let changes := s.missing.length :: s.missing.flatMap (fun p => [p.1/base,p.1%base,p.2])
  return first ++ chosen ++
    (count s.permanent ++ count s.consumed ++ changes ++ changes).map Int.ofNat

def main (args : List String) : IO Unit := do
  let data ← IO.FS.readFile args.head!
  for line in data.trim.splitOn "\n" do
    let some values := process ((line.splitOn " ").map String.toNat!)
      | throw (IO.userError "bad stream fixture input")
    IO.println (String.intercalate " " (values.map toString))
