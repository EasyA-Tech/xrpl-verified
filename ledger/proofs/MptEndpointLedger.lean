import MptEndpointRun
import Activation

/-! One issuance and the unique other endpoint's MPToken. Track even
    intermediate sandbox edits on errors. The caller decides publication. -/
namespace XRPL.MptEndpointLedger
open MptEndpoint
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2)

structure State where
  maximum : Option Nat
  outstanding : Nat
  balance : Option Nat
  deriving Repr, DecidableEq

def maxAmount (field : Option Nat) := field.getD ceiling

def available (s : State) : Int := (s.maximum.getD 0 : Int) - s.outstanding

def funds (v2 redeem : Bool) (s : State) (hook : Int → Int) :=
  let use := fun x => if v2 then hook x else x
  if redeem then use ((s.balance.getD 0 : Nat) : Int)
  else if s.maximum.isSome then use (available s) else 0

def load (r : Rules) (s : State) (hook : Int → Int) (c : Context) (f : Facts) : Facts :=
  {f with
    maximum := s.maximum
    funds := funds (enabled r featureMPTokensV2.id) (c.src != c.issuer) s hook}

structure Created where
  code : Int
  state : State
  inserted : Option Nat
  charge : Bool
  deriving Repr, DecidableEq

def create (c : Context) (s : State) (page : Option Nat) (account : Bool) : Created :=
  if !c.crossing || !c.last || c.dst == c.issuer || s.balance.isSome then ⟨0,s,none,false⟩
  else match page with
  | none => ⟨121,s,none,false⟩
  | some p => ⟨if account then 0 else 144,{s with balance := some 0},some p,account⟩

structure Credit where
  amount : Nat
  before : Nat
  room : Int
  deriving Repr, DecidableEq

structure Edit where
  code : Int
  state : State
  hook : Option Credit
  deriving Repr, DecidableEq

def modulus : Nat := 2^64

def send (v2 redeem : Bool) (s : State) (n : Nat) : Edit :=
  match s.maximum with
  | none => ⟨160,s,none⟩
  | some k =>
    if redeem then
      match s.balance with
      | none => ⟨134,s,none⟩
      | some b =>
        if b < n then ⟨159,s,none⟩ else
        let z := {s with balance := some (b-n)}
        let hook := some (Credit.mk n b (available s))
        if s.outstanding < n then ⟨144,z,hook⟩ else
        ⟨0,{z with outstanding := s.outstanding - n},hook⟩
    else
      if v2 ∧ (k < n ∨ modulus ≤ s.outstanding + n) then ⟨128,s,none⟩ else
      let z := {s with outstanding := (s.outstanding + n) % modulus}
      match s.balance with
      | none => ⟨134,z,none⟩
      | some b =>
        if v2 ∧ modulus ≤ b + n then ⟨144,z,none⟩ else
        ⟨0,{z with balance := some ((b+n) % modulus)},some ⟨n,b,available s⟩⟩

def process (v2 : Bool) (c : Context) (s : State) (page : Option Nat)
    (account : Bool) (n : Nat) : Created × Edit :=
  let z := create c s page account
  (z,if z.code ≠ 0 then ⟨z.code,z.state,none⟩
     else send v2 (c.src != c.issuer) z.state n)

def outcomes (v2 : Bool) (c : Context) (s : State) (page : Option Nat)
    (account : Bool) (n : Nat) (f : Facts) : Facts :=
  let z := process v2 c s page account n
  {f with create := z.1.code,send := z.2.code}

variable {s : State} {c : Context} {f : Facts} {v2 redeem account : Bool}
    {page : Option Nat} {k b n : Nat}

theorem holder (s : State) (hook : Int → Int) (r : Rules) (f : Facts) (other : c.src ≠ c.issuer) :
    maxFlow c (load r s hook c f) = (funds (enabled r featureMPTokensV2.id) true s hook,true) := by
  simp [maxFlow,load,other,show (c.src != c.issuer) = true by simpa using other]

theorem issued (issuer : c.src = c.issuer) (earlier : c.previous = true)
    (r : Rules) (s : State) (hook : Int → Int) (f : Facts) :
    maxFlow c (load r s hook c f) = (Int.ofNat (s.maximum.getD 0),false) := by
  cases found : s.maximum <;> simp [maxFlow,load,issuer,earlier,found]

theorem sole (issuer : c.src = c.issuer) (first : c.previous = false)
    (found : s.maximum = some k) (r : Rules) (f : Facts) :
    maxFlow c (load r s id c f) = ((k : Int) - s.outstanding,false) := by
  cases on : enabled r featureMPTokensV2.id <;>
    simp [maxFlow,load,issuer,first,found,funds,available,on]

theorem charged : (create c s page account).charge = true ↔
    c.crossing = true ∧ c.last = true ∧ c.dst ≠ c.issuer ∧ s.balance = none ∧
      page.isSome = true ∧ account = true := by
  simp only [create]
  split
  · next h =>
      refine iff_of_false (fun no => Bool.false_ne_true no) ?_
      rintro ⟨a,b,d,n,_⟩
      simp [a,b,d,n] at h
  next h =>
    cases page <;> simp at h ⊢ <;> simp [h]

theorem delivered (a : Cache) :
    let z := process v2 c s page account a.moved
    let e := sendWithCreate c (outcomes v2 c s page account a.moved f) a
    e.code = z.2.code ∧ e.sent = (if z.1.code = 0 then some a.moved else none) ∧
      e.cache = (if z.2.code = 0 then a else clear a.redeems) := by
  by_cases h : (create c s page account).code = 0
  · simp [process,outcomes,sendWithCreate,h]
  · have must : c.crossing = true ∧ c.last = true := by
      by_cases x : c.crossing = true
      · by_cases y : c.last = true
        · exact ⟨x,y⟩
        · simp [create,y] at h
      · simp [create,x] at h
    simp [process,outcomes,sendWithCreate,h,must]

theorem redeem_iff : (send v2 true s n).code = 0 ↔ s.maximum.isSome = true ∧
    (∃ b, s.balance = some b ∧ n ≤ b) ∧ n ≤ s.outstanding := by
  cases h : s.maximum <;> cases g : s.balance <;> simp [send,h,g]
  (repeat' split) <;> simp_all <;> omega

theorem issue_iff : (send v2 false s n).code = 0 ↔
    ∃ k b, s.maximum = some k ∧ s.balance = some b ∧
      (v2 = true → n ≤ k ∧ s.outstanding + n < modulus ∧ b+n < modulus) := by
  cases h : s.maximum <;> cases g : s.balance <;> simp [send,h,g]
  · split <;> simp
  cases v2 <;> simp [send,h,g]
  (repeat' split) <;> simp_all <;> omega

theorem debit (ok : (send v2 true s n).code = 0) :
    ∃ b, s.balance = some b ∧ n ≤ b ∧ n ≤ s.outstanding ∧ send v2 true s n =
    ⟨0,{s with balance := some (b-n),outstanding := s.outstanding-n},
      some ⟨n,b,available s⟩⟩ := by
  obtain ⟨found,⟨a,bal,lo⟩,le⟩ := redeem_iff.mp ok
  obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp found
  exact ⟨_,bal,lo,le,by simp [send,h,bal,Nat.not_lt.mpr lo,Nat.not_lt.mpr le]⟩

theorem credit (ok : (send true false s n).code = 0) :
    ∃ b, s.balance = some b ∧ send true false s n =
    ⟨0,{s with balance := some (b+n),outstanding := s.outstanding+n},
      some ⟨n,b,available s⟩⟩ := by
  obtain ⟨m,a,limit,bal,room⟩ := issue_iff.mp ok
  obtain ⟨h,top,cap⟩ := room rfl
  exact ⟨_,bal,by simp [send,limit,bal,Nat.not_lt.mpr h,Nat.not_le.mpr top,
    Nat.not_le.mpr cap,Nat.mod_eq_of_lt top,Nat.mod_eq_of_lt cap]⟩

theorem balanced (ok : (send true redeem s n).code = 0) :
    let z := (send true redeem s n).state
    z.outstanding + s.balance.getD 0 = s.outstanding + z.balance.getD 0 := by
  cases redeem with
  | true =>
    obtain ⟨a,h,lo,le,eq⟩ := debit ok
    simp [eq,h];omega
  | false =>
    obtain ⟨a,h,eq⟩ := credit ok
    simp [eq,h];omega

theorem headroom (limit : s.maximum = some k) (balance : s.balance = some b)
    (legal : s.outstanding ≤ ceiling) (held : b ≤ ceiling)
    (small : n ≤ k) (maxOk : k ≤ ceiling) : (send true false s n).code = 0 := by
  apply issue_iff.mpr
  unfold modulus
  unfold ceiling at legal held maxOk
  exact ⟨k,b,limit,balance,fun _ => ⟨small,by omega,by omega⟩⟩

end XRPL.MptEndpointLedger
