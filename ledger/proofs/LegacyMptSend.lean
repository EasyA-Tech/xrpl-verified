import LegacyMptPolicy
import MptEndpointLedger

/-! Payment's MPT accountSend with fee collection, distinct endpoint roles,
and MPTokensV2 off. Edits represent the sandbox until publication. -/
namespace XRPL.LegacyMptSend
open LegacyMpt
open MptEndpoint (one ceiling ceil)
open MptEndpointLedger (Credit modulus)

structure Sheet where
  maximum : Option Nat
  outstanding : Nat
  source : Option Nat
  destination : Option Nat
  deriving DecidableEq, Repr

structure Edit where
  code : Int
  sheet : Sheet
  first : Option Credit
  second : Option Credit
  deriving DecidableEq, Repr

def still (s : Sheet) (code : Int) : Edit := ⟨code,s,none,none⟩

def side (s : Sheet) (redeem : Bool) : MptEndpointLedger.State :=
  ⟨s.maximum,s.outstanding,if redeem then s.source else s.destination⟩

def issue (s : Sheet) (n : Nat) : Edit :=
  let a := MptEndpointLedger.send false false (side s false) n
  ⟨a.code,{s with outstanding := a.state.outstanding,destination := a.state.balance},a.hook,none⟩

def redeem (s : Sheet) (n : Nat) : Edit :=
  let a := MptEndpointLedger.send false true (side s true) n
  ⟨a.code,{s with outstanding := a.state.outstanding,source := a.state.balance},a.hook,none⟩

def transit (s : Sheet) (n pay : Nat) : Edit :=
  let a := issue s n
  if a.code ≠ 0 then a else
    let z := redeem a.sheet pay
    ⟨z.code,z.sheet,a.first,z.first⟩

def send (x : Request) (s : Sheet) (n : Nat) (cost : Nat → Option Nat) : Option Edit :=
  if n = 0 ∨ x.source = x.destination then some (still s 0) else
  match s.maximum with
  | none => some (still s 160)
  | some k =>
    if x.source = x.issuer then
      if k < s.outstanding + n then some (still s 128) else some (issue s n)
    else if x.destination = x.issuer then some (redeem s n)
    else (cost n).map (transit s n)

def fare (g : Gates) (f : Facts) (legacy : Nat → Option Nat) (n : Nat) : Option Nat :=
  if g.cleanup then required n f.rate else legacy n

def charge (g : Gates) (x : Request) (s : Sheet) (f : Facts) (legacy : Nat → Option Nat)
    (n : Nat) : Option Edit := send x s n (fare g f legacy)

structure Outcome where
  result : Result
  state : Sheet
  sandbox : Option Edit
  deriving DecidableEq, Repr

def execute (g : Gates) (x : Request) (s : Sheet) (f : Facts) (legacy : Nat → Option Nat) : Outcome :=
  match (run g x f).attempted with
  | none => ⟨run g x f,s,none⟩
  | some n =>
    match charge g x s f legacy n with
    | none => ⟨⟨0,true,some n,false,none⟩,s,none⟩
    | some a => ⟨finish g x n a.code,if a.code = 0 then a.sheet else s,some a⟩

/-- Match a send callback on this invocation only. -/
def Corresponds (g : Gates) (x : Request) (s : Sheet) (f : Facts) (legacy : Nat → Option Nat) :=
  ∀ n, (run g x f).attempted = some n →
    ∃ a, charge g x s f legacy n = some a ∧ f.send n = a.code

variable {x : Request} {g : Gates} {f : Facts} {s : Sheet} {n pay k : Nat}
    {legacy : Nat → Option Nat} {a : Edit}

theorem bridge (ok : Corresponds g x s f legacy) :
    (execute g x s f legacy).result = run g x f := by
  cases p : (run g x f).attempted with
  | none => simp [execute,p]
  | some t =>
    obtain ⟨e,h,r⟩ := ok t p
    have eq := LegacyMptResult.attempted_eq p
    rw [r] at eq
    simp only [execute,p,h]
    exact eq.symm

theorem discard (fail : (execute g x s f legacy).result.applied = false) :
    (execute g x s f legacy).state = s := by
  cases p : (run g x f).attempted with
  | none => simp [execute,p]
  | some t =>
    cases q : charge g x s f legacy t with
    | none => simp [execute,p,q]
    | some e =>
      by_cases ok : e.code = 0 <;> simp [execute,p,q,finish,ok] at *

theorem applied (h : (execute g x s f legacy).result.applied = true) :
    ∃ n a, (run g x f).attempted = some n ∧ charge g x s f legacy n = some a ∧ a.code = 0 ∧
      (execute g x s f legacy).sandbox = some a ∧ (execute g x s f legacy).state = a.sheet := by
  cases p : (run g x f).attempted with
  | none =>
    have u : (run g x f).applied = true := by simpa [execute,p] using h
    obtain ⟨v,j,q,_⟩ := LegacyMptResult.applied_iff.mp u
    rw [LegacyMptResult.attempted_iff.mpr ⟨v,q⟩] at p; contradiction
  | some t =>
    cases q : charge g x s f legacy t with
    | none => simp [execute,p,q] at h
    | some e =>
      by_cases ok : e.code = 0
      · exact ⟨t,e,rfl,q,ok,by simp [execute,p,q],by simp [execute,p,q,ok]⟩
      · simp [execute,p,q,finish,ok] at h

theorem checked_fare (fix : g.cleanup = true) (rateOk : one ≤ rate x f)
    (w : 0 < x.want) (b : x.budget ≤ ceiling) (p : (run g x f).attempted = some n)
    (own : holders x = true) (legacy : Nat → Option Nat) :
    fare g f legacy n = some (ceil n f.rate) ∧ n ≤ ceil n f.rate ∧ ceil n f.rate ≤ x.budget := by
  have a := (LegacyMptResult.fixed_optimal fix rateOk b w p).2.2.1
  rw [rate,if_pos own] at a rateOk
  have le := MptEndpointAmount.floor_le rateOk (ceil n f.rate)
  rw [MptEndpointAmount.replay rateOk] at le
  exact ⟨by simp [fare,fix,required,show ¬ceiling < ceil n f.rate by omega],le,a⟩

theorem no_throw (fix : g.cleanup = true) (rateOk : one ≤ rate x f)
    (w : 0 < x.want) (b : x.budget ≤ ceiling) (legacy : Nat → Option Nat) (s : Sheet) :
    (execute g x s f legacy).result.threw = false := by
  have h := (LegacyMptResult.retired fix x f).1
  cases p : (run g x f).attempted with
  | none => simp [execute,p,h]
  | some t =>
    have v : ∃ a, charge g x s f legacy t = some a := by
      unfold charge send
      split
      · exact ⟨_,rfl⟩
      cases s.maximum
      · exact ⟨_,rfl⟩
      dsimp only
      split
      · split <;> exact ⟨_,rfl⟩
      split
      · exact ⟨_,rfl⟩
      have y : holders x = true := by simp [holders]; constructor <;> assumption
      rw [(checked_fare fix rateOk w b p y legacy).1]; exact ⟨_,rfl⟩
    obtain ⟨e,u⟩ := v
    simp [execute,p,u,finish]
    split <;> rfl

end XRPL.LegacyMptSend
