import ChannelAuthorization

/-! Decoded native XRP channels. Project the balances after the common charge.
    Reserve, directory and account observations are supplied at their call sites. -/
namespace XRPL.ChannelRules
open ChannelAuthorization
open CredentialPolicy (Id Time Row)
open CommonFlight (first first_cons)
open CommonStages (ite_eq_iff)
open SignedClose (Primitives)

structure Offer where
  src : Nat
  dst : Nat
  seq : Time
  amount : Amount
  key : Key
  delay : Time
  cancel : Option Time
  sourceTag : Option Time
  destinationTag : Option Time
  deriving Repr

structure Fund where
  id : Id
  actor : Nat
  amount : Amount
  expiry : Option Time
  deriving Repr

structure Line where
  offer : Offer
  issued : Option Time
  funds : Nat
  paid : Nat
  expiry : Option Time
  hasDestNode : Bool
  deriving Repr

structure View where
  r : Rules
  now : Time
  preFee : Int
  reserve : Nat
  reserveCheck : Int
  srcRead : Bool
  srcApply : Bool
  dstExists : Bool
  noIncoming : Bool
  tagRequired : Bool
  pseudo : Bool
  ownerInsert : Bool
  destInsert : Bool
  ownerRemove : Bool
  destRemove : Bool
  read : Id → Option Row
  cleanupError : Int
  depositAuth : Bool
  direct : Bool
  credentialCode : Int

def ended (r : Rules) (l : Line) (t : Time) :=
  ChannelTime.done r.clean32 t l.offer.cancel l.expiry

def createFlight (r : Rules) (o : Offer) : Int :=
  if o.amount.val = 0 then -298 else if o.src = o.dst then -279
  else if !validKey r o.key then -299 else 0

def reserveOld (v : View) (o : Offer) : Int :=
  if v.r.sponsor then 0 else
  if v.preFee < v.reserve then 141
  else if v.preFee < (v.reserve : Int) + o.amount.val then 129 else 0

def createPre (v : View) (o : Offer) : Int :=
  first [if v.srcRead then 0 else -96,reserveOld v o,
    if v.dstExists then 0 else 124,if v.noIncoming then 139 else 0,
    if v.tagRequired && o.destinationTag.isNone then 143 else 0,if v.pseudo then 139 else 0]

def reserveNew (v : View) (o : Offer) : Int :=
  if v.r.sponsor then
    first [v.reserveCheck,if v.preFee - o.amount.val < v.reserve then 129 else 0]
  else 0

def createApply (v : View) (o : Offer) : Int :=
  first [if v.srcApply then 0 else -192,
    if v.r.cancelAfter && ChannelTime.expired true v.now o.cancel then 148 else 0,
    reserveNew v o,if v.ownerInsert && v.destInsert then 0 else 121]

def createCode (v : View) (o : Offer) :=
  first [createFlight v.r o,createPre v o,createApply v o]

def closeCode (v : View) (l : Line) : Int :=
  if !v.ownerRemove || (l.hasDestNode && !v.destRemove) then -195
  else if !v.srcApply then -192 else 0

def fundFlight (r : Rules) (f : Fund) : Int :=
  if r.clean32 && f.id == 0 then -299 else if f.amount.val = 0 then -298 else 0

def addCode (v : View) (balance : Int) (l : Line) (f : Fund) : Int :=
  first [if l.offer.src ≠ f.actor then 139 else 0,
    if ChannelTime.permitted v.r.clean32 v.now l.offer.delay l.expiry f.expiry then 0
    else if v.r.clean32 then 139 else -296,
    if v.srcApply then 0 else -192,v.reserveCheck,
    if balance < (v.reserve : Int) + f.amount.val then 129 else 0,
    if v.dstExists then 0 else 124]

def fundCode (v : View) (balance : Int) (l : Option Line) (f : Fund) :=
  first [fundFlight v.r f,match l with
    | none => 140
    | some line => if ended v.r line v.now then closeCode v line else addCode v balance line f]

def stale (v : View) (c : Claim) :=
  (c.ids.getD []).any fun i => (v.read i).any (CredentialPolicy.expired v.now)

def deposit (v : View) (dst : Nat) (c : Claim) :=
  first [if c.ids.isSome then v.cleanupError else 0,if stale v c then 148 else 0,
    if v.depositAuth && c.actor != dst && !v.direct then
      if c.ids.isSome then v.credentialCode else 139 else 0]

def controls (v : View) (l : Line) (c : Claim) : Int :=
  if c.actor == l.offer.dst && c.signature.isNone then
    if v.r.clean32 then 139 else -282
  else if c.signature.isSome then
    if !PaymentPacket.keyOK l.offer.key then -195
    else if c.key ≠ some l.offer.key then (if v.r.clean32 then 139 else -272) else 0
  else 0

def payCode (v : View) (l : Line) (c : Claim) : Int :=
  match c.balance with
  | none => 0
  | some b =>
    first [controls v l c, if b.val > l.funds || b.val ≤ l.paid then 104 else 0,
      if v.dstExists then 0 else 124,deposit v l.offer.dst c]

def requested (l : Line) (c : Claim) := (c.balance.map Fin.val).getD l.paid

def immediate (l : Line) (c : Claim) :=
  c.close && (c.actor == l.offer.dst || requested l c == l.funds)

def useCode (v : View) (l : Line) (c : Claim) :=
  first [if c.actor == l.offer.src || c.actor == l.offer.dst then 0 else 139,
    payCode v l c,if c.renew && c.actor != l.offer.src then 139 else 0,
    if immediate l c then closeCode v l else 0]

def claimGuard (q : Primitives) (v : View) (l : Option Line) (c : Claim) :=
  first [if extra v.r c then 0 else -273,flight q v.r c,
    preclaim v.r c (l.map fun o => o.offer.key) v.read]

def claimCode (q : Primitives) (v : View) (l : Option Line) (c : Claim) :=
  first [claimGuard q v l c,match l with
    | none => 138
    | some line => if ended v.r line v.now then closeCode v line else useCode v line c]

variable {q : Primitives} {v : View} {l : Line} {b : Amount} {c : Claim} {f : Fund}
  {o : Offer} {balance : Int}

theorem blank : first [] = 0 := rfl

theorem reserve_iff :
    reserveOld v o = 0 ∧ reserveNew v o = 0 ↔
      (v.reserve : Int) + o.amount.val ≤ v.preFee ∧ (v.r.sponsor = true → v.reserveCheck = 0) := by
  cases h : v.r.sponsor <;>
    simp [reserveOld,reserveNew,h,first_cons,blank,ite_eq_iff] <;> omega

theorem create_iff :
    createCode v o = 0 ↔ o.amount.val ≠ 0 ∧ o.src ≠ o.dst ∧ validKey v.r o.key = true ∧
    v.srcRead = true ∧ (v.reserve : Int) + o.amount.val ≤ v.preFee ∧
    (v.r.sponsor = true → v.reserveCheck = 0) ∧ v.dstExists = true ∧ v.noIncoming = false ∧
    (v.tagRequired = true → o.destinationTag ≠ none) ∧ v.pseudo = false ∧ v.srcApply = true ∧
    (v.r.cancelAfter = true → ChannelTime.expired true v.now o.cancel = false) ∧
    v.ownerInsert = true ∧ v.destInsert = true := by
  simp only [createCode,createFlight,createPre,createApply,first_cons,blank]
  simp [ite_eq_iff]
  have h := reserve_iff (v := v) (o := o)
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨d,x,e,f,g,i⟩,j,k,y,m,n⟩
    have both := h.mp ⟨x,y⟩
    exact ⟨a,b,c,d,both.1,both.2,e,f,g,i,j,k,m,n⟩
  · rintro ⟨a,b,c,d,x,y,e,f,g,i,j,k,m,n⟩
    have both := h.mpr ⟨x,y⟩
    exact ⟨⟨a,b,c⟩,⟨d,both.1,e,f,g,i⟩,j,k,both.2,m,n⟩

theorem close_iff :
    closeCode v l = 0 ↔ v.ownerRemove = true ∧
      (l.hasDestNode = true → v.destRemove = true) ∧ v.srcApply = true := by
  simp [closeCode,ite_eq_iff,and_assoc]

theorem funded (live : ended v.r l v.now = false) :
    fundCode v balance (some l) f = 0 ↔ (v.r.clean32 = true → f.id ≠ 0) ∧
      f.amount.val ≠ 0 ∧ l.offer.src = f.actor ∧
      ChannelTime.permitted v.r.clean32 v.now l.offer.delay l.expiry f.expiry = true ∧
      v.srcApply = true ∧ v.reserveCheck = 0 ∧ (v.reserve : Int) + f.amount.val ≤ balance ∧
      v.dstExists = true := by
  cases h : v.r.clean32 <;> simp [fundCode,fundFlight,live,addCode,first_cons,blank,ite_eq_iff,h,and_assoc]

theorem expired_fund (past : ended v.r l v.now = true) :
    fundCode v balance (some l) f = 0 ↔ fundFlight v.r f = 0 ∧ closeCode v l = 0 := by
  simp [fundCode,first_cons,blank,past]

theorem deposit_iff :
    deposit v l.offer.dst c = 0 ↔ (c.ids.isSome = true → v.cleanupError = 0) ∧
      stale v c = false ∧ (v.depositAuth = true → c.actor ≠ l.offer.dst → v.direct = false →
        c.ids.isSome = true ∧ v.credentialCode = 0) := by
  simp only [deposit,first_cons,blank]
  simp [ite_eq_iff]

theorem controls_iff :
    controls v l c = 0 ↔ (c.actor = l.offer.dst → c.signature.isSome = true) ∧
      (c.signature.isSome = true → PaymentPacket.keyOK l.offer.key = true ∧ c.key = some l.offer.key) := by
  cases h : c.signature <;> cases r : v.r.clean32 <;>
    simp [controls,h,r,ite_eq_iff]

theorem pay_iff (req : c.balance = some b) :
    payCode v l c = 0 ↔ controls v l c = 0 ∧ b.val ≤ l.funds ∧ l.paid < b.val ∧
      v.dstExists = true ∧ deposit v l.offer.dst c = 0 := by
  simp [payCode,req,first_cons,blank,ite_eq_iff,and_assoc]

theorem change_iff (live : ended v.r l v.now = false) :
    claimCode q v (some l) c = 0 ↔ claimGuard q v (some l) c = 0 ∧
      (c.actor = l.offer.src ∨ c.actor = l.offer.dst) ∧ payCode v l c = 0 ∧
      (c.renew = true → c.actor = l.offer.src) ∧ (immediate l c = true → closeCode v l = 0) := by
  simp [claimCode,first_cons,blank,useCode,live]
  by_cases h : c.actor = l.offer.src <;> simp [h]

theorem expired_claim (past : ended v.r l v.now = true) :
    claimCode q v (some l) c = 0 ↔ claimGuard q v (some l) c = 0 ∧ closeCode v l = 0 := by
  simp [claimCode,first_cons,blank,past]

theorem guard_iff {stored : Option Line} :
    claimGuard q v stored c = 0 ↔ extra v.r c = true ∧ flight q v.r c = 0 ∧
      preclaim v.r c (stored.map fun o => o.offer.key) v.read = 0 := by
  simp [claimGuard,first_cons,blank,ite_eq_iff]


theorem signed_payment (live : ended v.r l v.now = false) (ok : claimCode q v (some l) c = 0)
    (req : c.balance = some b) (receiver : c.actor = l.offer.dst)
    (bytes : ∀ s, c.signature = some s → FlightKey.Bytes s) :
    ∃ sig, c.signature = some sig ∧ c.key = some l.offer.key ∧
      validKey v.r l.offer.key = true ∧ b.val ≤ (allowance c b).val ∧
      authorized q l.offer.key sig c.id (allowance c b) ∧
      l.paid < b.val ∧ b.val ≤ l.funds := by
  have result := (change_iff live).mp ok
  obtain ⟨ctrl,upper,lower,_⟩ := (pay_iff req).mp result.2.2.1
  obtain ⟨present,matchKey⟩ := controls_iff.mp ctrl
  have sigOK := present receiver
  obtain ⟨shape,key⟩ := matchKey sigOK
  have passed := (guard_iff.mp result.1).2.1
  obtain ⟨sig,hs⟩ := Option.isSome_iff_exists.mp sigOK
  obtain ⟨k,n,hk,hn,amt,good,cryptoOK⟩ := (signed hs).mp (flight_iff.mp passed).2.2.2.2.2.1
  rw [key] at hk
  rw [req] at hn
  cases hk
  cases hn
  exact ⟨sig,hs,key,good,amt,(crypto shape (bytes _ hs)).mp cryptoOK,lower,upper⟩

theorem paid_credentials (live : ended v.r l v.now = false)
    (ok : claimCode q v (some l) c = 0) (req : c.balance = some b)
    {ids : List Id} (present : c.ids = some ids) :
    CredentialPolicy.Shape v.r.clean34 ids ∧ ∀ id ∈ ids,
        ∃ row, v.read id = some row ∧ row.subject = c.actor ∧ row.accepted = true ∧
          CredentialPolicy.expired v.now row = false := by
  have result := (change_iff live).mp ok
  obtain ⟨enabled,fl,pc⟩ := guard_iff.mp result.1
  have dep := (pay_iff req).mp result.2.2.1
  have alive := (deposit_iff.mp dep.2.2.2.2).2.1
  obtain ⟨shape,all⟩ := credentials enabled fl pc present
  refine ⟨shape,?_⟩
  intro i mem
  obtain ⟨row,hit,own,accepted⟩ := all i mem
  simp [stale,present] at alive
  have h := alive i mem
  exact ⟨row,hit,own,accepted,by simpa [hit] using h⟩

theorem increases (live : ended v.r l v.now = false) (ok : claimCode q v (some l) c = 0)
    (backed : l.paid ≤ l.funds) :
    l.paid ≤ requested l c ∧ requested l c ≤ l.funds ∧
      (c.balance.isSome = true ↔ l.paid < requested l c) := by
  cases req : c.balance with
  | none => simp [requested,req,backed]
  | some b =>
    obtain ⟨_,upper,lower,_⟩ := (pay_iff req).mp ((change_iff live).mp ok).2.2.1
    simp [requested,req,lower,upper,Nat.le_of_lt lower]

theorem deferred_close (live : ended v.r l v.now = false) (ok : claimCode q v (some l) c = 0)
    (closing : c.close = true) (defer : immediate l c = false) (backed : l.paid ≤ l.funds) :
    c.actor = l.offer.src ∧ requested l c < l.funds ∧ c.renew = false := by
  have whom := ((change_iff live).mp ok).2.1
  have guard := (guard_iff.mp ((change_iff live).mp ok).1).2.1
  have flags := (flight_iff.mp guard).2.2.2.2.1 closing
  simp [immediate,closing] at defer
  exact ⟨whom.resolve_right defer.1, Nat.lt_of_le_of_ne (increases live ok backed).2.1 defer.2,flags⟩

theorem absent_fund (v : View) (balance : Int) (f : Fund) : fundCode v balance none f ≠ 0 := by
  simp [fundCode,first_cons]

theorem absent_claim (q : Primitives) (v : View) (c : Claim) : claimCode q v none c ≠ 0 := by
  simp [claimCode,first_cons]

end XRPL.ChannelRules
