import SignedClose
import ChannelTime
import CommonFlight

/-! Claim messages, signature-selection conditions and credential preclaim. -/
namespace XRPL.ChannelAuthorization
open CredentialPolicy (Id Time IDs Row)
open CommonFlight (first first_cons)
open CommonStages (ite_eq_iff)
open NativeWire (putBE putBE_length putBE_bytes getBE getBE_roundtrip)
open SignedClose (Primitives verify)
open PaymentPacket (keyOK)
open SignatureEncoding (Full ed_iff full_iff passes)
open FlightKey (weak be Bytes)
open AmendmentTable

abbrev Amount := Fin (2^62)
abbrev Key := List Nat

structure Rules where
  clean32 : Bool
  clean34 : Bool
  clean35 : Bool
  credentials : Bool
  sponsor : Bool
  cancelAfter : Bool
  sequence : Bool
  deriving Repr

def fromRules (r : Activation.Rules) : Rules :=
  ⟨Activation.enabled r fixCleanup3_2_0.id,Activation.enabled r fixCleanup3_4_0.id,
   Activation.enabled r fixCleanup3_5_0.id,Activation.enabled r featureCredentials.id,
   Activation.enabled r featureSponsor.id,Activation.enabled r fixPayChanCancelAfter.id,
   Activation.enabled r fixIncludeKeyletFields.id⟩

def message (id : Id) (a : Amount) :=
  [67,76,77,0] ++ (putBE 32 id.val ++ putBE 8 a.val)

def recover (xs : List Nat) : Option (Nat × Nat) := do
  let (tag,tail) ← getBE 4 xs
  if tag != 0x434c4d00 then none else
  let (id,tail) ← getBE 32 tail
  let (amount,tail) ← getBE 8 tail
  if !tail.isEmpty then none else some (id,amount)

variable {id j : Id} {a b : Amount} {q : Primitives} {key sig : Key} {r : Rules}

theorem size (id : Id) (a : Amount) : (message id a).length = 44 := by
  simp [message]

theorem byte_bound (id : Id) (a : Amount) : Bytes (message id a) := by
  simp only [Bytes,message,List.forall_mem_append]
  exact ⟨by simp,putBE_bytes 32 _,putBE_bytes 8 _⟩

theorem roundtrip (id : Id) (a : Amount) :
    recover (message id a) = some (id.val,a.val) := by
  have i : id.val < 256^32 := id.isLt
  have v : a.val < 256^8 := Nat.lt_trans a.isLt (by decide)
  have tag : [67,76,77,0] = putBE 4 0x434c4d00 := by decide
  have endPart : getBE 8 (putBE 8 a.val) = some (a.val,[]) := by
    simpa using getBE_roundtrip 8 a.val v []
  simp [recover,message,tag,getBE_roundtrip 4 0x434c4d00 (by decide),getBE_roundtrip 32 id.val i,endPart]

theorem injective : message id a = message j b ↔ id = j ∧ a = b := by
  constructor
  · intro h
    have e := congrArg recover h
    simp [roundtrip] at e
    exact ⟨Fin.ext e.1,Fin.ext e.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def validKey (r : Rules) (k : Key) := keyOK k && !(r.clean35 && weak k)

def authorized (q : Primitives) (k sig : Key) (id : Id) (a : Amount) :=
  if k.head? = some 0xed then
    sig.length = 64 ∧
    be (sig.drop 32).reverse < 2^252 + 27742317777372353535851937790883648493 ∧
    q.edwards k.tail (message id a) sig = true
  else
    (k.head? = some 2 ∨ k.head? = some 3) ∧ Full sig ∧
    q.secp k (SHAHalf.hash (TxMap.bytes (message id a))) sig = true

theorem crypto (good : keyOK key = true) (bs : Bytes sig) :
    verify q key sig (message id a) = true ↔ authorized q key sig id a := by
  by_cases ed : key.head? = some 0xed
  · simp [verify,passes,good,ed,authorized,ed_iff bs,and_assoc]
  have form : key.head? = some 2 ∨ key.head? = some 3 := by
    simp [keyOK,ed] at good
    exact good.2
  simp [verify,passes,good,ed,authorized,form,full_iff]

structure Claim where
  id : Id
  actor : Nat
  balance : Option Amount
  amount : Option Amount
  key : Option Key
  signature : Option Key
  close : Bool
  renew : Bool
  ids : IDs
  deriving Repr

def allowance (c : Claim) (b : Amount) := c.amount.getD b

def sign (q : Primitives) (r : Rules) (c : Claim) : Int :=
  match c.signature with
  | none => if r.clean35 && c.key.isSome then -299 else 0
  | some sig =>
    match c.key, c.balance with
    | some k, some b =>
      let n := allowance c b
      if b.val > n.val then -298
      else if !validKey r k then -299
      else if !verify q k sig (message c.id n) then -282 else 0
    | _,_ => -299

def positive : Option Amount → Bool
  | none => true
  | some v => decide (0 < v.val)

def limit (c : Claim) :=
  match c.balance, c.amount with
  | some x,some y => decide (x.val ≤ y.val)
  | _,_ => true

def extra (r : Rules) (c : Claim) := !c.ids.isSome || r.credentials

def flight (q : Primitives) (r : Rules) (c : Claim) :=
  first [if r.clean32 && c.id == 0 then -299 else 0,
    if positive c.balance && positive c.amount && limit c then 0 else -298,
    if c.close && c.renew then -299 else 0,sign q r c,CredentialPolicy.fields r.clean34 c.ids]

def keyCheck (r : Rules) (c : Claim) (stored : Option Key) : Int :=
  if c.signature.isSome && r.clean35 then
    match stored with
    | none => 138
    | some k => if weak k then 139 else 0
  else 0

def preclaim (r : Rules) (c : Claim) (stored : Option Key) (read : Id → Option Row) :=
  first [keyCheck r c stored, if r.credentials then CredentialPolicy.valid r.clean34 c.actor read c.ids else 0]

variable {c : Claim} {stored : Option Key} {read : Id → Option Row}

theorem flight_iff :
    flight q r c = 0 ↔ (r.clean32 = true → c.id ≠ 0) ∧
      positive c.balance = true ∧ positive c.amount = true ∧ limit c = true ∧
      (c.close = true → c.renew = false) ∧ sign q r c = 0 ∧
      CredentialPolicy.fields r.clean34 c.ids = 0 := by
  simp [flight,first_cons,ite_eq_iff,show first [] = 0 from rfl,and_assoc]

theorem unsigned (noneSig : c.signature = none) :
    sign q r c = 0 ↔ (r.clean35 = true → c.key = none) := by
  simp [sign,noneSig,ite_eq_iff]

theorem signed (h : c.signature = some sig) :
    sign q r c = 0 ↔ ∃ k n, c.key = some k ∧ c.balance = some n ∧
      n.val ≤ (allowance c n).val ∧ validKey r k = true ∧
      verify q k sig (message c.id (allowance c n)) = true := by
  cases hk : c.key <;> cases hb : c.balance <;> simp [sign,h,hk,hb,ite_eq_iff]

theorem key_iff :
    keyCheck r c stored = 0 ↔
      (c.signature.isSome = true → r.clean35 = true → ∃ k, stored = some k ∧ weak k = false) := by
  cases stored <;> cases hs : c.signature.isSome <;> cases hr : r.clean35 <;>
    simp [keyCheck,hs,hr,ite_eq_iff]

theorem preclaim_iff :
    preclaim r c stored read = 0 ↔ keyCheck r c stored = 0 ∧
      (r.credentials = true → CredentialPolicy.valid r.clean34 c.actor read c.ids = 0) := by
  cases h : r.credentials <;> simp [preclaim,h,first_cons,show first [] = 0 from rfl]

theorem credentials (enabled : extra r c = true) (flightOK : flight q r c = 0)
    (pc : preclaim r c stored read = 0) {ids : List Id} (present : c.ids = some ids) :
    CredentialPolicy.Shape r.clean34 ids ∧
      ∀ i ∈ ids, CredentialPolicy.Owned c.actor read i := by
  have f := (flight_iff.mp flightOK).2.2.2.2.2.2
  simp [extra,present] at enabled
  have v := (preclaim_iff.mp pc).2 enabled
  rw [present] at f v
  exact ⟨CredentialPolicy.fields_iff.mp f,(CredentialPolicy.valid_iff f).mp v⟩

end XRPL.ChannelAuthorization
