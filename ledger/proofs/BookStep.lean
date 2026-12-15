import StepPolicy

/-! BookStep::forEachOffer on nonnegative amount observations. A missing
    arithmetic response models overflow. The callback can stop, continue
    or throw after it was entered. A keyless offer is the AMM candidate. -/
namespace XRPL.BookStep
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)
open StepPolicy (one)

structure Amounts where
  pay : Nat
  get : Nat
  deriving Repr, DecidableEq

structure Math where
  ratio : Nat → Nat → Nat → Bool → Option Nat
  limitIn : Amounts → Nat → Bool → Option Amounts
  limitOut : Amounts → Nat → Bool → Option Amounts

structure Context where
  policy : StepPolicy.Policy
  book : StepPolicy.Book
  domain : Option Nat
  redeems : Bool
  ownerPays : Bool
  trIn : Nat
  trOut : Nat
  maxIn : Option Nat
  deriving Repr, DecidableEq

structure Offer where
  key : Option Nat
  owner : Nat
  quality : Nat
  amount : Amounts
  funded : Bool
  funds : Nat
  unchanged : Bool
  auth : Int
  cancelAuth : Int
  checks : StepPolicy.Checks
  available : Nat
  callback : Option Bool
  deriving Repr, DecidableEq

structure Next where
  raw : Option Nat
  permanent : List Nat
  counter : Nat
  tip : Option Offer
  deriving Repr, DecidableEq

structure Call where
  key : Option Nat
  offer : Amounts
  step : Amounts
  gives : Nat
  inRate : Nat
  outRate : Nat
  limited : Bool
  deriving Repr, DecidableEq

structure State where
  current : Option Nat := none
  ranked : Option Nat := none
  attempted : Bool := false
  permanent : List Nat := []
  counter : Nat := 0
  calls : List Call := []
  overflow : Bool := false
  ammQueries : List (Option Nat) := []
  deriving Repr, DecidableEq

inductive Action where
  | stop
  | remove (force : Bool)
  | offer (call : Call)
  deriving Repr, DecidableEq

structure Step where
  state : State
  more : Bool
  deriving Repr, DecidableEq

def charges (c : Context) (o : Offer) : Nat × Nat :=
  let base := StepPolicy.transfers c.policy c.book c.redeems c.ownerPays c.trIn c.trOut
  StepPolicy.rates c.policy o.owner base.1 base.2 o.key.isNone

def cap (c : Context) (o : Offer) (amt : Nat) :=
  if c.book.previous && o.owner != c.book.input.issuer then
    min (c.maxIn.getD amt) amt
  else amt

def limitOfferIn (m : Math) (tokenOut : Bool) (a : Call) (limit : Nat) : Option Call := do
  let net ← m.limitIn a.offer limit false
  let gives ← m.ratio net.get a.outRate one tokenOut
  return {a with offer := net,step := {a.step with get := net.get},gives,limited := true}

def limitStepIn (m : Math) (tokenOut : Bool) (a : Call) (limit : Nat) : Option Call := do
  if limit < a.step.pay then
    let net ← m.ratio limit one a.inRate false
    limitOfferIn m tokenOut {a with step := {a.step with pay := limit}} net
  else return a

def limitStepOut (m : Math) (tokenOut : Bool) (a : Call) (limit : Nat) : Option Call := do
  if limit < a.step.get then
    let gives ← m.ratio limit a.outRate one tokenOut
    let net ← m.limitOut a.offer limit true
    let cost ← m.ratio net.pay a.inRate one true
    return {a with offer := net,step := ⟨cost,limit⟩,gives}
  else return a

def limitInput (c : Context) (m : Math) (o : Offer) (a : Call) : Option Action :=
  if c.book.input.token && o.owner != c.book.input.issuer then
    if !c.book.previous then
      if o.available = 0 then some .stop else
      (limitStepIn m c.book.output.token a o.available).map Action.offer
    else match c.maxIn with
      | some maximum =>
        if maximum < a.offer.pay then
          (limitOfferIn m c.book.output.token a maximum).map Action.offer
        else some (.offer a)
      | none => some (.offer a)
  else some (.offer a)

def clipped (r : Rules) (c : Context) (m : Math) (o : Offer) (i g funds : Nat) :
    Option Action := do
  let out ← m.ratio funds one g false
  let net ← m.limitOut o.amount out false
  let cost ← m.ratio (cap c o net.pay) i one true
  if enabled r featureMPTokensV2.id && (out == 0 || net.pay == 0) then
    return .remove o.unchanged
  let gives ← if c.book.output.token then m.ratio out g one true else some funds
  limitInput c m o ⟨o.key,net,⟨cost,out⟩,gives,i,g,false⟩

def prepare (r : Rules) (c : Context) (m : Math) (o : Offer) : Option Action := do
  let (i,g) := charges c o
  let cost ← m.ratio (cap c o o.amount.pay) i one true
  let gross := m.ratio o.amount.get g one c.book.output.token
  match gross with
  | none =>
    if !c.book.output.token then none
    else clipped r c m o i g (if o.funded then o.amount.get else o.funds)
  | some due =>
    if !o.funded && decide (o.funds < due) then clipped r c m o i g o.funds
    else limitInput c m o ⟨o.key,o.amount,⟨cost,o.amount.get⟩,due,i,g,false⟩

def ranked (r : Rules) (c : Context) :=
  c.policy.multi && enabled r fixCleanup3_5_0.id

def allowed (r : Rules) (c : Context) (o : Offer) :=
  (if enabled r featureMPTokensV2.id then o.auth else o.cancelAuth) == 0 &&
    StepPolicy.checkMPTDEX c.policy c.book o.owner o.checks

def remove (s : State) (o : Offer) (force : Bool) : Step :=
  let drops := if force then o.key.toList else []
  ⟨{s with current := if s.attempted then s.current else none, permanent := s.permanent ++ drops},true⟩

def exception (r : Rules) (s : State) (o : Offer) (entered : Bool) : Step :=
  if enabled r featureMPTokensV2.id || (!entered && enabled r fixCleanup3_5_0.id) then
    remove s o true
  else ⟨{s with overflow := true},false⟩

def blocked (r : Rules) (c : Context) (s : State) :=
  ranked r c && s.current != s.ranked && !s.permanent.isEmpty

def callback (r : Rules) (s : State) (o : Offer) (a : Call) : Step :=
  let entered := {s with attempted := true,calls := s.calls ++ [a]}
  match o.callback with
  | none => exception r entered o true
  | some more => ⟨entered,more⟩

def process (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) : Step :=
  if StepPolicy.selfCross c.policy o.owner o.quality then remove s o true else
  if !allowed r c o then remove s o true else
  if !StepPolicy.checkQuality c.policy o.quality then ⟨s,false⟩ else
  match prepare r c m o with
  | none => exception r s o false
  | some .stop => ⟨s,false⟩
  | some (.remove force) => remove s o force
  | some (.offer a) =>
    if blocked r c s then ⟨s,false⟩ else callback r s o a

def select (s : State) (o : Offer) : State :=
  {s with current := some o.quality,ranked := s.ranked.orElse (fun _ => some o.quality)}

def execute (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) : Step :=
  match s.current with
  | none => process r c m (select s o) o
  | some q =>
    if q ≠ o.quality then ⟨s,false⟩ else process r c m s o

def amm (r : Rules) (c : Context) (m : Math) (s : State) (lob : Option Nat)
    (candidate : Option Offer) : Step :=
  if c.domain.isSome then ⟨s,true⟩ else
  let q := lob.bind (StepPolicy.threshold c.policy)
  let asked := {s with ammQueries := s.ammQueries ++ [q]}
  match candidate with
  | none => ⟨asked,true⟩
  | some o => execute r c m asked o

def take (s : State) (x : Next) : State :=
  {s with permanent := s.permanent ++ x.permanent,counter := x.counter}

def stale (r : Rules) (c : Context) (x : Next) (o : Offer) :=
  ranked r c && !x.permanent.isEmpty && x.raw.isSome && x.raw != some o.quality

def loop (r : Rules) (c : Context) (m : Math) (s : State) : List Next → State
  | [] => s
  | x::xs =>
    let ready := take s x
    match x.tip with
    | none => ready
    | some o =>
      let res := execute r c m ready o
      if res.more then loop r c m res.state xs else res.state

def start (r : Rules) (c : Context) (m : Math) (x : Next) (xs : List Next)
    (candidate : Option Offer) : State :=
  let s := take {} x
  match x.tip with
  | none =>
    let target := if ranked r c && !x.permanent.isEmpty then x.raw else none
    (amm r c m s target candidate).state
  | some o =>
    if stale r c x o then (amm r c m s x.raw candidate).state else
    let pool := amm r c m s (some o.quality) candidate
    if !pool.more then pool.state else
    let first := execute r c m pool.state o
    if first.more then loop r c m first.state xs else first.state

def distinct : List Nat → List Nat
  | [] => []
  | i::is => if i ∈ is then distinct is else i::distinct is

def finish (s : State) := {s with permanent := (distinct s.permanent).mergeSort}

def run (r : Rules) (c : Context) (m : Math) (xs : List Next) (candidate : Option Offer) :=
  finish (match xs with
  | [] => start r c m ⟨none,[],0,none⟩ [] candidate
  | x::tail => start r c m x tail candidate)

theorem empty (r : Rules) (c : Context) (m : Math) (candidate : Option Offer) :
    run r c m [] candidate = finish (amm r c m {} none candidate).state := by
  simp [run,start,take]

end XRPL.BookStep
