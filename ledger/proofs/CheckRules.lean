import FeeSettings
import TreeUpdate

/-! Transaction-specific decisions for ordinary unsponsored native XRP checks.
    Amounts are drops. Times are ledger epoch seconds. -/
namespace XRPL.CheckRules
open SHAMap
open RootCodec (Row)
open StoredPolicy (Fees)

/-- The sequence is the actual sequence proxy value for key derivation. -/
structure Draft where
  src : Nat
  dst : Nat
  seq : Nat
  sendMax : Int
  expiration : Option Nat := none
  sourceTag : Option Nat := none
  destinationTag : Option Nat := none
  invoice : Option Digest := none

structure Check extends Draft where
  ownerNode : Nat
  destinationNode : Nat

structure Request where
  actor : Nat
  id : Key
  amount : Option Int := none
  deliverMin : Option Int := none

structure Context where
  fees : Fees
  parentTime : Nat
  cleanup : Bool

def input (src seq : Nat) : Blob := [0,0x43] ++ Finality.be 20 src ++ Finality.be 4 seq
def key (h : Hash) (d : Draft) : Key := h (input d.src d.seq)

theorem key_length (src seq : Nat) : (input src seq).length = 26 := by simp [input]

theorem input_unique {a b c d : Nat}
    (ha : a < 2^160) (hb : b < 2^32) (hc : c < 2^160) (hd : d < 2^32)
    (eq : input a b = input c d) : a = c ∧ b = d := by
  simp only [input,List.append_assoc,List.append_cancel_left_eq] at eq
  obtain ⟨src,seq⟩ := List.append_inj eq (by simp)
  exact ⟨Finality.be_unique ha hc src,Finality.be_unique hb hd seq⟩

theorem collision {h : Hash} {a b : Draft}
    (ha : a.src < 2^160) (hb : b.src < 2^160) (sa : a.seq < 2^32) (sb : b.seq < 2^32)
    (diff : a.src ≠ b.src ∨ a.seq ≠ b.seq) (same : key h a = key h b) :
    input a.src a.seq ≠ input b.src b.seq ∧ h (input a.src a.seq) = h (input b.src b.seq) := by
  refine ⟨fun eq => ?_,same⟩
  obtain ⟨left,right⟩ := input_unique ha sa hb sb eq
  exact diff.elim (fun ne => ne left) (fun ne => ne right)

def expired (parent : Nat) (expiration : Option Nat) : Bool :=
  expiration.any (fun t => decide (t ≤ parent))

theorem expired_iff (parent : Nat) (expiration : Option Nat) :
    expired parent expiration = true ↔ ∃ t, expiration = some t ∧ t ≤ parent := by
  cases expiration <;> simp [expired]

theorem live_iff (parent : Nat) (expiration : Option Nat) :
    expired parent expiration = false ↔ ∀ t, expiration = some t → parent < t := by
  cases expiration <;> simp [expired]

theorem boundary (parent : Nat) : expired parent (some parent) = true := by simp [expired]

theorem expiration_stable {t v : Nat} {expiry : Option Nat} (later : t ≤ v)
    (old : expired t expiry = true) : expired v expiry = true := by
  obtain ⟨d,eq,le⟩ := (expired_iff ..).mp old
  exact (expired_iff ..).mpr ⟨d,eq,Nat.le_trans le later⟩

def legal (value : Int) : Bool := decide (0 < value ∧ value ≤ Accounting.cap)
def disallow (a : Row) : Bool := decide (a.flags &&& 0x08000000 ≠ 0)
def missingTag (a : Row) (tag : Option Nat) : Bool := StoredPolicy.tagRequired a && tag.isNone

theorem legal_iff (n : Int) : legal n = true ↔ NativeWire.legal false n := by
  simp [legal,NativeWire.legal,Accounting.cap]

theorem tag_mask (a : Row) (tag : Option Nat) :
    missingTag a tag = true ↔ a.flags &&& 0x00020000 ≠ 0 ∧ tag = none := by
  simp [missingTag,(StoredPolicy.masks a).2.1]

def createFlight (d : Draft) : Int :=
  if d.src = d.dst then -275
  else if !legal d.sendMax then -298
  else if d.expiration == some 0 then -296 else 0

def createClaim (parent : Nat) (d : Draft) (dst : Option Row) (pseudo : Bool) : Int :=
  match dst with
  | none => 124
  | some y =>
    if disallow y || pseudo then 139
    else if missingTag y d.destinationTag then 143
    else if expired parent d.expiration then 148 else 0

def reserve (f : Fees) (owners : Nat) : Int := ↑(f.baseReserve + f.ownerIncrement * owners)
def liquid (f : Fees) (a : Row) : Int := max 0 (a.balance - reserve f a.owners)
def available (f : Fees) (a : Row) : Int := liquid f a + f.ownerIncrement
def released (f : Fees) (a : Row) : Int := max 0 (a.balance - reserve f (a.owners - 1))

/-- The unsponsored create path tests the balance before common fee debit. -/
def createApply (f : Fees) (beforeFee : Int) (source : Option Row)
    (destinationPage ownerPage : Option Nat) : Int :=
  match source with
  | none => -192
  | some x =>
    if beforeFee < reserve f (x.owners + 1) then 141
    else if destinationPage.isNone then 121
    else if ownerPage.isNone then 121 else 0

theorem ite_eq (p : Prop) [Decidable p] (a b c : Int) :
    (if p then a else b) = c ↔ (p ∧ a = c) ∨ (¬p ∧ b = c) := by
  by_cases h : p <;> simp [h]

theorem create_flight (d : Draft) :
    createFlight d = 0 ↔ d.src ≠ d.dst ∧ NativeWire.legal false d.sendMax ∧
      d.expiration ≠ some 0 := by simp [createFlight,ite_eq,legal_iff]

theorem create_claim (parent : Nat) (d : Draft) (dst : Option Row) (pseudo : Bool) :
    createClaim parent d dst pseudo = 0 ↔ ∃ y, dst = some y ∧ disallow y = false ∧
      pseudo = false ∧ missingTag y d.destinationTag = false ∧
      expired parent d.expiration = false := by
  cases dst <;> simp [createClaim,ite_eq,and_assoc]

theorem create_apply (f : Fees) (beforeFee : Int) (source : Option Row) (dp op : Option Nat) :
    createApply f beforeFee source dp op = 0 ↔ ∃ x, source = some x ∧
      reserve f (x.owners + 1) ≤ beforeFee ∧ dp.isSome = true ∧ op.isSome = true := by
  cases source <;> cases dp <;> cases op <;> simp [createApply,ite_eq]

def keyFlight (cleanup : Bool) (id : Key) : Int :=
  if cleanup && TreeUpdate.sameKey id zeroDigest then -299 else 0

theorem key_flight (cleanup : Bool) (id : Key) :
    keyFlight cleanup id = 0 ↔ (cleanup = true → id ≠ zeroDigest) := by
  simp [keyFlight,ite_eq,TreeUpdate.sameKey_iff]

def cashFlight (cleanup : Bool) (q : Request) : Int :=
  if keyFlight cleanup q.id ≠ 0 then -299
  else if q.amount.isSome == q.deliverMin.isSome then -299
  else if !legal (q.amount.getD (q.deliverMin.getD 0)) then -298 else 0

inductive Demand where
  | exact (amount : Int)
  | minimum (amount : Int)
  deriving DecidableEq, Repr

def value : Demand → Int
  | .exact a | .minimum a => a

def parse (q : Request) : Option Demand :=
  match q.amount,q.deliverMin with
  | some n,none => some (.exact n)
  | none,some n => some (.minimum n)
  | _,_ => none

theorem cash_flight (cleanup : Bool) (q : Request) :
    cashFlight cleanup q = 0 ↔ (cleanup = true → q.id ≠ zeroDigest) ∧
      ∃ d, parse q = some d ∧ NativeWire.legal false (value d) := by
  rw [← key_flight]
  cases a : q.amount <;> cases m : q.deliverMin <;>
    simp [cashFlight,parse,a,m,ite_eq,legal_iff,value]

theorem amount_xor (q : Request) :
    parse q = none ↔ q.amount.isSome = q.deliverMin.isSome := by
  cases a : q.amount <;> cases m : q.deliverMin <;> simp [parse,a,m]

def cancelClaim (parent actor : Nat) (entry : Option Check) : Int :=
  match entry with
  | none => 140
  | some c =>
    if !expired parent c.expiration && actor != c.src && actor != c.dst then 139 else 0

theorem cancel_permission (parent actor : Nat) (c : Check) :
    cancelClaim parent actor (some c) = 0 ↔
      expired parent c.expiration = true ∨ actor = c.src ∨ actor = c.dst := by
  cases exp : expired parent c.expiration <;> by_cases src : actor = c.src <;>
    simp [cancelClaim,exp,src,ite_eq]

theorem outsider_cancel {actor : Nat} {c : Check} (src : actor ≠ c.src) (dst : actor ≠ c.dst)
    (parent : Nat) :
    cancelClaim parent actor (some c) = 0 ↔ ∃ t, c.expiration = some t ∧ t ≤ parent := by
  simp [cancel_permission,src,dst,expired_iff]

def cashClaim (ctx : Context) (actor : Nat) (d : Demand) (entry : Option Check)
    (source destination : Option Row) : Int :=
  match entry with
  | none => 140
  | some c =>
    if actor ≠ c.dst then 139
    else if c.src = c.dst then 144
    else match source,destination with
      | some x,some y =>
        if missingTag y c.destinationTag then 143
        else if expired ctx.parentTime c.expiration then 148
        else if value d > c.sendMax then 101
        else if value d > available ctx.fees x then 101 else 0
      | _,_ => 140

theorem cash_claim (ctx : Context) (actor : Nat) (d : Demand) (c : Check) (x y : Row) :
    cashClaim ctx actor d (some c) (some x) (some y) = 0 ↔
      actor = c.dst ∧ c.src ≠ c.dst ∧ missingTag y c.destinationTag = false ∧
      expired ctx.parentTime c.expiration = false ∧ value d ≤ c.sendMax ∧
      value d ≤ available ctx.fees x := by
  simp [cashClaim,ite_eq]

def deliver (sendMax funds : Int) : Demand → Int
  | .exact n => n
  | .minimum n => max n (min sendMax funds)

def delivered (sendMax funds : Int) : Demand → Option Int
  | .exact _ => none
  | .minimum n => some (deliver sendMax funds (.minimum n))

def cleanupCode (destinationRemoved ownerRemoved : Bool) : Int :=
  if !destinationRemoved then -195 else if !ownerRemoved then -195 else 0

def cashApply (f : Fees) (d : Demand) (c : Check) (x : Row)
    (destinationRemoved ownerRemoved : Bool) : Int :=
  if released f x < deliver c.sendMax (released f x) d then 104
  else cleanupCode destinationRemoved ownerRemoved

theorem cleanup_iff (dst src : Bool) : cleanupCode dst src = 0 ↔ dst = true ∧ src = true := by
  simp [cleanupCode,ite_eq]


theorem reserve_eq (f : Fees) (x : Row) : reserve f x.owners = StoredPolicy.reserve f x := rfl

theorem reserve_nonnegative (f : Fees) (owners : Nat) : 0 ≤ reserve f owners := by
  unfold reserve
  omega

theorem increment (f : Fees) (n : Nat) :
    reserve f (n+1) = reserve f n + f.ownerIncrement := by
  simp [reserve,Nat.mul_add,Int.add_assoc]

theorem release_increment (f : Fees) {x : Row} (live : 0 < x.owners) :
    reserve f x.owners = reserve f (x.owners - 1) + f.ownerIncrement := by
  have eq := increment f (x.owners - 1)
  rw [Nat.sub_add_cancel live] at eq
  exact eq

theorem release_le (f : Fees) {x : Row} (live : 0 < x.owners) :
    released f x ≤ available f x := by
  unfold released available liquid
  rw [release_increment f live]
  omega

theorem funded_equal (f : Fees) {x : Row} (live : 0 < x.owners)
    (funded : reserve f x.owners ≤ x.balance) : released f x = available f x := by
  have eq := release_increment f live
  unfold released available liquid
  omega

theorem deliver_test (limit funds : Int) (d : Demand) :
    deliver limit funds d ≤ funds ↔ value d ≤ funds := by
  cases d <;> simp [deliver,value] <;> omega

theorem cash_apply (f : Fees) (d : Demand) (c : Check) (x : Row) (dst src : Bool) :
    cashApply f d c x dst src = 0 ↔
      value d ≤ released f x ∧ dst = true ∧ src = true := by
  simp [cashApply,ite_eq,cleanup_iff,deliver_test]

theorem cash_unfunded (f : Fees) (d : Demand) (c : Check) (x : Row) (dst src : Bool) :
    cashApply f d c x dst src = 104 ↔ released f x < value d := by
  have no : cleanupCode dst src ≠ 104 := by cases dst <;> cases src <;> decide
  have eq := not_congr (deliver_test c.sendMax (released f x) d)
  simp only [Int.not_le] at eq
  simp [cashApply,ite_eq,no,eq]

theorem amount_bounds {limit funds : Int} {d : Demand}
    (positive : 0 < value d) (cap : value d ≤ limit) (funded : value d ≤ funds) :
    0 < deliver limit funds d ∧ value d ≤ deliver limit funds d ∧
      deliver limit funds d ≤ limit ∧ deliver limit funds d ≤ funds := by
  cases d <;> simp only [value,deliver] at * <;> omega

theorem minimum_exact {limit funds n : Int} (fits : n ≤ limit) (paid : n ≤ funds) :
    deliver limit funds (.minimum n) = min limit funds ∧
    delivered limit funds (.minimum n) = some (min limit funds) := by
  have h : max n (min limit funds) = min limit funds := by omega
  simp [delivered,deliver,h]

theorem maximal {limit funds n : Int} (fits : n ≤ limit) (paid : n ≤ funds) :
    ∀ m, n ≤ m → m ≤ limit → m ≤ funds → m ≤ deliver limit funds (.minimum n) := by
  rw [(minimum_exact fits paid).1]
  omega

theorem reserve_after {f : Fees} {x : Row} {n : Int} (pos : 0 < n) (fits : n ≤ released f x) :
    reserve f (x.owners - 1) ≤ x.balance - n ∧ n ≤ x.balance := by
  have lo := reserve_nonnegative f (x.owners - 1)
  unfold released at fits
  omega

theorem neutral {f : Fees} {x y : Row} {n : Int} (pos : 0 < n) (fits : n ≤ released f x)
    (nonneg : 0 ≤ y.balance) (supply : x.balance + y.balance ≤ Accounting.cap)
    (frame : List Accounting.Entry) (total : Int) :
    Accounting.Commit ⟨.account x.balance :: .account y.balance :: frame,total⟩
      ⟨.account (x.balance-n) :: .account (y.balance+n) :: frame,total⟩ 0 0 := by
  have enough := (reserve_after pos fits).2
  simpa using Accounting.direct_commit (src := x.balance) (dst := y.balance)
    (amount := n) (fee := 0) (reserve := 0) frame total (by omega)
    pos (by omega) nonneg supply

/-- This compares the two liquidity formulas with a stable view. -/
theorem shortfall_window {f : Fees} {x : Row} (live : 0 < x.owners)
    {n : Int} (pos : 0 < n) :
    n ≤ available f x ∧ released f x < n ↔
      n ≤ (f.ownerIncrement : Int) ∧ x.balance < n + reserve f (x.owners - 1) := by
  have eq := release_increment f live
  unfold available liquid released
  omega

theorem cannot_cash_expired {ctx : Context} {actor : Nat} {d : Demand} {c : Check} {x y : Row}
    (paid : cashClaim ctx actor d (some c) (some x) (some y) = 0) {later : Nat}
    (other : Nat) (foreign : other ≠ c.src ∧ other ≠ c.dst)
    (cancel : cancelClaim later other (some c) = 0) :
    ∃ t, c.expiration = some t ∧ ctx.parentTime < t ∧ t ≤ later := by
  have before := (live_iff ..).mp ((cash_claim ..).mp paid).2.2.2.1
  obtain ⟨time,eq,after⟩ := (outsider_cancel foreign.1 foreign.2 later).mp cancel
  exact ⟨time,eq,before time eq,after⟩

#print axioms create_claim
#print axioms cash_flight
#print axioms cash_claim
#print axioms cash_apply
#print axioms reserve_after
#print axioms shortfall_window

end XRPL.CheckRules
