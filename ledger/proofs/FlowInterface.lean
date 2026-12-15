import FlowOutcome
import OfferCreate

/-! The typed entry point in Flow.cpp. Two functional arguments model path
    construction and the selected amount-specific engine. -/
namespace XRPL.FlowInterface
open OfferCreate (Amount Asset)

inductive Kind
  | xrp | iou | mpt
  deriving DecidableEq, Repr

inductive PathAsset
  | currency (id : Nat)
  | mpt (id : Nat)
  deriving DecidableEq, Repr

structure Element where
  account : Option Nat
  asset : Option PathAsset
  issuer : Option Nat
  deriving DecidableEq, Repr

structure Packet where
  deliver : Amount
  source : Nat
  destination : Nat
  paths : List (List Element)
  defaultPath : Bool
  partialPayment : Bool
  ownerPays : Bool
  mode : FlowFinish.Mode
  threshold : Option Nat
  sendMax : Option Amount
  domain : Option Nat
  deriving DecidableEq, Repr

structure Query where
  base : Nat
  source : Nat
  destination : Nat
  deliver : Asset
  threshold : Option Nat
  sendMax : Option Asset
  paths : List (List Element)
  defaultPath : Bool
  ownerPays : Bool
  mode : FlowFinish.Mode
  ammSource : Nat
  multi : Bool
  domain : Option Nat
  deriving DecidableEq, Repr

structure Build where
  code : Int
  slots : List Nat
  deriving DecidableEq, Repr

structure Job where
  packet : Packet
  base : Nat
  slots : List Nat
  input : Asset
  output : Asset
  first : Kind
  last : Kind
  multi : Bool
  deriving DecidableEq, Repr

structure Engine where
  code : Int
  pay : Amount
  get : Amount
  sandbox : Option Nat
  permanent : List Nat
  deriving DecidableEq, Repr

structure Output where
  code : Int
  actualIn : Amount
  actualOut : Amount
  view : Nat
  removable : List Nat
  deriving DecidableEq, Repr

def xrp : Asset := .issue 0 0
def zero : Amount := ⟨xrp,0,false,0⟩

def kind : Asset → Kind
  | .issue c _ => if c = 0 then .xrp else .iou
  | .mpt .. => .mpt

def implicitInput (src : Nat) : Asset → Asset
  | .issue c _ => if c = 0 then xrp else .issue c src
  | .mpt k i => .mpt k i

def input (x : Packet) :=
  match x.sendMax with
  | some a => a.asset
  | none => implicitInput x.source x.deliver.asset

def query (base : Nat) (x : Packet) : Query :=
  ⟨base,x.source,x.destination,x.deliver.asset,x.threshold,x.sendMax.map Amount.asset,
   x.paths,x.defaultPath,x.ownerPays,x.mode,x.source,false,x.domain⟩

def job (base : Nat) (x : Packet) (slots : List Nat) : Job :=
  ⟨x,base,slots,input x,x.deliver.asset,kind (input x),kind x.deliver.asset,decide (1 < slots.length)⟩

def tag (asset : Asset) (a : Amount) : Amount :=
  ⟨if asset.native then xrp else asset,a.mantissa,a.negative && a.mantissa != 0,
   if kind asset = .iou then a.exponent else 0⟩

def failed (base : Nat) (code : Int) : Output := ⟨code,zero,zero,base,[]⟩

def finish (j : Job) (e : Engine) : Output :=
  ⟨e.code,tag j.input e.pay,tag j.output e.get,
    if e.code = 0 then e.sandbox.getD j.base else j.base,
    if e.code = 0 then [] else e.permanent⟩

def run (base : Nat) (x : Packet) (build : Query → Build) (engine : Job → Engine) :=
  let z := build (query base x)
  if z.code ≠ 0 then failed base z.code else
  let j := job base x z.slots
  finish j (engine j)

theorem initial (base : Nat) (x : Packet) :
    (query base x).ammSource = x.source ∧ (query base x).multi = false := ⟨rfl,rfl⟩

theorem multiple {base : Nat} {x : Packet} {slots : List Nat} :
    (job base x slots).multi = true ↔ 1 < slots.length := by simp [job]

end XRPL.FlowInterface
