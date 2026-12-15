import FlowInterface

/-! Construction of a strand from an STPath projected to present fields.
    Amount-independent path assets hold a currency or a packed MPTID.
    The per-step factory reports a TER under a fixed view. -/
namespace XRPL.RouteBuild
open FlowInterface (Element PathAsset Query xrp)
open OfferCreate (Asset)

def bad : Int := -291
def noPaths : Int := -274

def pathAsset : Asset → PathAsset
  | .issue c _ => .currency c
  | .mpt n i => .mpt (n*2^160+i)

def assign : PathAsset → Nat → Asset
  | .currency 0,_ => xrp
  | .currency c,i => .issue c i
  | .mpt id,_ => .mpt (id / 2^160) (id % 2^160)

def initial (q : Query) : Asset :=
  FlowInterface.implicitInput q.source (q.sendMax.getD q.deliver)

def permitted (a : Asset) : Bool :=
  (a.native == (a.issuer == 0)) && a.issuer != 1

def endpoints (q : Query) : Bool :=
  q.source != 0 && q.destination != 0 && q.source != 1 && q.destination != 1 &&
    permitted q.deliver && q.sendMax.all permitted

def mpt (e : Element) : Bool :=
  match e.asset with
  | some (.mpt _) => true
  | _ => false

def legal (afterMpt : Bool) (x : Element) : Bool :=
  match x.account,x.asset,x.issuer with
  | none,none,none => false
  | some a,none,none => !afterMpt && a != 0 && a != 1
  | some _,_,_ => false
  | none,none,some i => !afterMpt && i != 0 && i != 1
  | none,some _,none => true
  | none,some (.currency c),some i => c != 0 && i != 0 && i != 1
  | none,some (.mpt id),some i => i != 0 && i != 1 && i == id % 2^160

def valid (afterMpt : Bool) : List Element → Bool
  | [] => true
  | x::xs => legal afterMpt x && valid (mpt x) xs

def account (i : Nat) : Element := ⟨some i,none,none⟩
def offer (a : Asset) : Element := ⟨none,some (pathAsset a),some a.issuer⟩

def start (q : Query) : Element :=
  ⟨some q.source,some (pathAsset (initial q)),some (initial q).issuer⟩

def lead (q : Query) (p : List Element) : List Element :=
  match q.sendMax with
  | none => []
  | some a =>
    if a.issuer ≠ q.source ∧ (p.head?.bind Element.account) ≠ some a.issuer then
      [account a.issuer] else []

def lastAsset (e : Element) (p : List Element) : Element :=
  p.foldl (fun prev a => if a.asset.isSome then a else prev) e

def convert (q : Query) (e : Element) :=
  e.asset != some (pathAsset q.deliver) ||
    (q.mode != .payment && e.issuer.getD 0 != q.deliver.issuer)

def body (q : Query) (p : List Element) : List Element :=
  let xs := lead q p ++ p
  if convert q (lastAsset (start q) xs) then xs ++ [offer q.deliver] else xs

def ensure (xs : List Element) (i : Nat) :=
  if xs.getLast?.bind Element.account = some i then xs else xs ++ [account i]

def norm (q : Query) (p : List Element) :=
  let xs := start q :: body q p
  let ys := if q.deliver.issuer = q.destination then xs else ensure xs q.deliver.issuer
  ensure ys q.destination

inductive Step
  | xrp (account : Nat) (last : Bool)
  | mpt (src dst sequence issuer : Nat)
  | direct (src dst currency : Nat)
  | book (input output : Asset)
  deriving Repr, DecidableEq

abbrev Make := Query → Bool → List Step → Bool → Step → Int

structure Single where
  code : Int
  steps : List Step
  deriving Repr, DecidableEq

structure Result where
  code : Int
  strands : List (List Step)
  exception : Bool := false
  deriving Repr, DecidableEq

theorem account_fields (a : Nat) : (account a).account = some a ∧ (account a).asset = none :=
  ⟨rfl,rfl⟩

def align (prev : Asset) (e : Element) : Asset :=
  let accountID := e.account.orElse (fun _ => e.issuer)
  match e.asset with
  | some (.mpt id) => assign (.mpt id) 0
  | some (.currency c) =>
    assign (.currency c) (accountID.getD (if prev.token then 0 else prev.issuer))
  | none =>
    match prev with
    | .mpt n i => .mpt n i
    | .issue c i => .issue c (accountID.getD i)

def toStep (first last : Bool) (a b : Element) (cur : Asset) : Option Step :=
  if first && a.account.isSome && a.asset == some (.currency 0) then
    some (.xrp (a.account.getD 0) last)
  else if last && a == account 0 && b.account.isSome then some (.xrp (b.account.getD 0) true)
  else match a.account,b.account with
    | some x,some y =>
      match cur with
      | .mpt n i => some (.mpt x y n i)
      | .issue c _ => some (.direct x y c)
    | none,some _ => none
    | _,none =>
      let out := assign (b.asset.getD (pathAsset cur)) (b.issuer.getD cur.issuer)
      if cur.native && out.native then none
      else some (.book (if cur.native then xrp else cur) out)

abbrev Operation := Bool × Option Step

def finalStep (first last : Bool) (a b : Element) (cur : Asset) : Operation :=
  if b.account.isSome && b.asset.isSome && b.asset != some (pathAsset cur) then (last,none)
  else (last,toStep first last a b cur)

def implied (a b : Nat) : Asset → Operation
  | .issue c _ => (false,some (.direct a b c))
  | .mpt .. => (false,none)

def steps (first last : Bool) (a b : Element) (cur : Asset) : List Operation :=
  match a.account,b.account with
  | some x,y =>
    let insert := match y with
      | some dst => !cur.native && cur.issuer != x && cur.issuer != dst
      | none => cur.issuer != x
    if insert then
      [implied x cur.issuer cur,finalStep false last (account cur.issuer) b cur]
    else [finalStep first last a b cur]
  | none,some y =>
    if cur.issuer == y || y == 0 then []
    else if cur.native then [(false,if last then some (.xrp y false) else none)]
    else [implied cur.issuer y cur]
  | none,none => [finalStep first last a b cur]

def consume (q : Query) (make : Make) (d : Bool) (acc : List Step) : List Operation → Single
  | [] => ⟨0,acc⟩
  | (_,none)::_ => ⟨bad,[]⟩
  | (last,some z)::tail =>
    let rc := make q d acc last z
    if rc = 0 then consume q make d (acc ++ [z]) tail else ⟨rc,[]⟩

def walk (q : Query) (make : Make) (d : Bool) (acc : List Step) (prev : Asset)
    (a : Element) : List Element → Single
  | [] => ⟨0,acc⟩
  | b::bs =>
    let cur := align prev a
    let z := consume q make d acc (steps acc.isEmpty bs.isEmpty a b cur)
    if z.code = 0 then walk q make d z.steps cur b bs else z

def accounts : Step → Nat × Nat
  | .xrp a true => (0,a)
  | .xrp a false => (a,0)
  | .mpt a b .. | .direct a b _ => (a,b)
  | .book i o => (i.issuer,o.issuer)

def advance (cur : Asset) (s : Step) : Option Asset :=
  match s with
  | .book i o => if cur.same i then some o else none
  | _ =>
    match cur with
    | .mpt n i => some (.mpt n i)
    | .issue c _ => some (.issue c (accounts s).2)

def check (q : Query) (accountID : Nat) (cur : Asset) : List Step → Bool
  | [] => accountID == q.destination && pathAsset cur == pathAsset q.deliver &&
      (cur.issuer == q.deliver.issuer || cur.issuer == q.destination)
  | s::ss =>
    (accounts s).1 == accountID &&
      (advance cur s).any (fun out => check q (accounts s).2 out ss)

def one (q : Query) (make : Make) (path : List Element) : Single :=
  if endpoints q && valid false path then
    match norm q path with
    | a::b::bs =>
      let s := walk q make path.isEmpty [] (initial q) a (b::bs)
      if s.code != 0 || check q q.source (initial q) s.steps then s else ⟨bad,[]⟩
    | _ => ⟨bad,[]⟩
  else ⟨bad,[]⟩

def malformed (code : Int) := decide (-299 ≤ code ∧ code < -199)

def reject (rc : Int) : Result := ⟨rc,[],false⟩
def raised : Result := ⟨-193,[],true⟩

def keep (xs : List (List Step)) (x : List Step) :=
  if x ∈ xs then xs else xs ++ [x]

def collect (acc : List (List Step)) (lastFail : Int) : List Single → Result
  | [] => ⟨if acc.isEmpty then lastFail else 0,acc,false⟩
  | x::xs =>
    if x.code ≠ 0 then
      if malformed x.code then reject x.code else collect acc x.code xs
    else if x.steps.isEmpty then raised
    else collect (keep acc x.steps) lastFail xs

def combine (d : Option Single) (xs : List Single) : Result :=
  match d with
  | none => if xs.isEmpty then reject noPaths else collect [] 0 xs
  | some x =>
    if x.code ≠ 0 then
      if malformed x.code || xs.isEmpty then reject x.code else collect [] 0 xs
    else if x.steps.isEmpty then raised else collect [x.steps] 0 xs

def run (q : Query) (make : Make) :=
  combine (if q.defaultPath then some (one q make []) else none) (q.paths.map (one q make))

def build (make : Make) (q : Query) : FlowInterface.Build :=
  let z := run q make
  ⟨z.code,List.range z.strands.length⟩

theorem skipped (q : Query) (make : Make) (p : List Element)
    (no : endpoints q = false ∨ valid false p = false) : one q make p = ⟨bad,[]⟩ := by
  rcases no with h|h <;> simp [one,h]

end XRPL.RouteBuild
