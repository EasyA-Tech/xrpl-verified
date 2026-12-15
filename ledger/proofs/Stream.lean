import OfferCreate

/-! One OfferStream step over the ordered tips supplied by BookTip.
    The list contains observed successes, ending at the next exhausted step. -/
namespace XRPL.Stream
open OfferCreate (Asset Amount)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_3_0 fixCleanup3_4_0 fixCleanup3_5_0)

inductive Pool
  | error | none | found
  deriving DecidableEq, Repr

structure Book where
  pays : Asset
  gets : Asset
  domain : Option Nat
  expire : Nat
  issuerIn : Bool
  issuerOut : Bool
  poolIn : Pool
  poolOut : Pool
  deriving DecidableEq, Repr

structure Entry where
  owner : Nat
  expiration : Option Nat
  domain : Option Nat
  pays : Amount
  gets : Amount
  deep : Bool
  lpIn : Int
  lpOut : Int
  member : Bool
  funds : Amount
  cancelFunds : Amount
  clipped : Option (Amount × Amount)
  effectiveQuality : Nat
  deriving DecidableEq, Repr

structure Tip where
  dir : Nat
  index : Nat
  quality : Nat
  entry : Option Entry
  deriving DecidableEq, Repr

inductive Why
  | missing | expired | empty | frozen | pool | domain | unfunded | overflow | tiny
  deriving DecidableEq, Repr

inductive Decision
  | skip (why : Why) (permanent : Bool)
  | fail (code : Int)
  | accept (funds : Amount)
  deriving DecidableEq, Repr

structure Result where
  status : Int
  counter : Nat
  raw : Option Nat
  tip : Option Tip
  funds : Option Amount
  permanent : List Nat
  missing : List (Nat × Nat)
  consumed : List Nat
  deriving DecidableEq, Repr

def valid (b : Book) :=
  (b.pays.issuer == 0 || b.issuerIn) && (b.gets.issuer == 0 || b.issuerOut)

def integral (a : Asset) := a.native || a.token
def pool (r : Rules) (a : Asset) (p : Pool) : Pool :=
  if enabled r fixCleanup3_5_0.id && !integral a then p else .none

def authorized (p : Pool) (code : Int) :=
  match p with
  | .error => false
  | .none => true
  | .found => code == 0

def pools (r : Rules) (b : Book) (e : Entry) :=
  authorized (pool r b.pays b.poolIn) e.lpIn && authorized (pool r b.gets b.poolOut) e.lpOut

def mismatch (r : Rules) (b : Book) (e : Entry) :=
  enabled r fixCleanup3_4_0.id && b.domain.isSome && e.domain != b.domain

def requireMember (r : Rules) (b : Book) (e : Entry) :=
  (!enabled r fixCleanup3_3_0.id || b.domain.isSome) && e.domain.isSome

def funds (e : Entry) (cancel : Bool) : Amount :=
  if e.owner == e.gets.asset.issuer && !integral e.gets.asset then e.gets
  else if cancel then e.cancelFunds else e.funds

def units (a : Amount) : Int :=
  let m := Int.ofNat (a.mantissa * 10^(a.exponent + 96).toNat)
  if a.negative then -m else m

def unchanged (e : Entry) := units (funds e false) == units (funds e true)

def test (e : Entry) :=
  integral e.pays.asset || (!integral e.gets.asset && decide (units e.pays < units e.gets))

def unlimited (e : Entry) := e.owner == e.gets.asset.issuer && !e.gets.asset.token

def clip (e : Entry) :=
  !unlimited e && decide (units (funds e false) < units e.gets)

def effective (e : Entry) : Option (Amount × Amount) :=
  if clip e then e.clipped else some (e.pays,e.gets)

def least (a : Asset) : Int := if integral a then 10^96 else 10^15

def small (q : Nat) (e : Entry) (a : Amount × Amount) : Bool :=
  !a.1.positive || !a.2.positive ||
    (decide (units a.1 ≤ least e.pays.asset) && decide (q < e.effectiveQuality))

def dust (q : Nat) (e : Entry) : Option Bool :=
  if test e then (effective e).map (small q e) else some false

def classify (r : Rules) (b : Book) (q : Nat) (e : Entry) : Decision :=
  if e.expiration.any (· ≤ b.expire) then .skip .expired true else
  if !e.pays.positive || !e.gets.positive then .skip .empty true else
  if e.deep then .skip .frozen true else
  if !pools r b e then .skip .pool true else
  if mismatch r b e then .fail 144 else
  if requireMember r b e && !e.member then .skip .domain true else
  if !(funds e false).positive then .skip .unfunded (unchanged e) else
  match dust q e with
  | none => if enabled r featureMPTokensV2.id then .skip .overflow true else .fail (-1)
  | some true => .skip .tiny (unchanged e)
  | some false => .accept (funds e false)

def judge (r : Rules) (b : Book) (t : Tip) : Decision :=
  match t.entry with
  | none => .skip .missing false
  | some e => classify r b t.quality e

def erase (xs : Option (List Nat)) (key : Nat) := xs.map (·.erase key)

def done (n : Nat) (status : Int := 0) : Result := ⟨status,n,none,none,none,[],[],[]⟩

def advance (t : Tip) (perm : Bool) (s : Result) : Result :=
  {s with permanent := if perm then t.index::s.permanent else s.permanent
          missing := if t.entry.isNone then (t.dir,t.index)::s.missing else s.missing
          consumed := if t.entry.isSome then t.index::s.consumed else s.consumed}

def walk (r : Rules) (b : Book) (limit : Nat) (n : Nat) : List Tip → Result
  | [] => done n
  | t::tail =>
    if n ≥ limit then done n else
    match judge r b t with
    | .fail c => done (n+1) c
    | .accept f => ⟨1,n+1,none,some t,some f,[],[],[]⟩
    | .skip _ perm => advance t perm (walk r b limit (n+1) tail)

def unique : List Nat → List Nat
  | [] => []
  | i::xs => if i ∈ xs then unique xs else i::unique xs

def run (r : Rules) (b : Book) (counter limit : Nat) (xs : List Tip) : Result :=
  if valid b then
    let s := walk r b limit counter xs
    {s with raw := xs.head?.map Tip.quality, permanent := (unique s.permanent).mergeSort}
  else done counter

theorem initial (r : Rules) (b : Book) (counter limit : Nat) :
    run r b counter limit [] = done counter := by
  cases g : valid b <;> simp [run,g,walk,done,unique]

end XRPL.Stream
