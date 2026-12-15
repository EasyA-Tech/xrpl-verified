import VaultWords

/-! The ABI returns an optional signed scalar as two independent words.
    Interpret that scalar exactly when the input and its adjustment fit. -/
namespace XRPL.VaultFeeWords
open InvariantWords (fits W word exact_word)
open VaultWords (bit zero)
open VaultTerms VaultData
open VaultJournal (Delta Scan)
open VaultMath (Asset native)
open VaultDelta (recover plus normalize)
open FreezeLines (ID)

def encode (d : Option Delta) : W × W := (bit d.isSome,word (d.elim 0 Delta.value))

def scalar (c : Context) (a : Asset) (id : ID) (d : Option Delta) : W × W :=
  let f := fix34 c
  let s := id == c.sender
  let n := c.nominal == id
  let paid := c.paidBy == some id
  let v := word (d.elim 0 Delta.value)
  (vault_present d.isSome (native a) f s n paid v (word c.fee),
   vault_delta d.isSome (native a) f s n paid v (word c.fee))

def adjust (c : Context) (a : Asset) (id : ID) :=
  native a && (if fix34 c then c.paidBy == some id else id == c.sender && c.nominal == id)

def clean (c : Context) (a : Asset) (id : ID) :=
  native a && (fix34 c || (id == c.sender && c.nominal == id))

def updated (c : Context) (a : Asset) (id : ID) (x : Delta) :=
  if adjust c a id then plus c x else x

theorem branch (c : Context) (a : Asset) (id : ID) (x : Delta) :
    recover c a id x = if clean c a id then normalize (updated c a id x) else some x := by
  cases v : native a <;> cases h : fix34 c <;>
    simp [recover,clean,updated,adjust,v,h]
  by_cases e : id = c.sender <;> by_cases t : c.nominal = id <;> simp_all

theorem retain {c : Context} {a : Asset} {id : ID} {x : Delta} (n : clean c a id = false) :
    updated c a id x = x := by
  cases v : native a <;> cases h : fix34 c <;>
    simp [clean,updated,adjust,v,h] at *
  intro u v; exact (n u v).elim

theorem returned {x : Delta} (ok : fits x.value) :
    encode (normalize x) = (bit (word x.value != 0#64),word x.value) := by
  simp only [bne,zero ok]
  cases w : x.value == 0 <;> simp [encode,normalize,w]
  exact congrArg word ((beq_iff_eq.mp w).symm)

theorem sum (c : Context) (a : Asset) (id : ID) (x : Delta)
    (add : c.env.math.add .ambient x.value c.fee = x.value + c.fee) :
    (if adjust c a id then word x.value + word c.fee else word x.value) =
    word (updated c a id x).value := by
  unfold updated
  split <;> simp [plus,add,word,BitVec.ofInt_add]

theorem representation (c : Context) (a : Asset) (id : ID) (x : Delta)
    (add : c.env.math.add .ambient x.value c.fee = x.value + c.fee)
    (ok : fits (updated c a id x).value) :
    scalar c a id (some x) = encode (recover c a id x) := by
  change (bit (true && (!clean c a id || ((if adjust c a id then word x.value + word c.fee
    else word x.value) != 0#64))), if adjust c a id then word x.value + word c.fee
    else word x.value) = _
  rw [sum c a id x add,branch]
  cases h : clean c a id
  · simp [retain h,encode]
  simp [returned ok]

theorem party (c : Context) (s : Scan) (a : Asset) (id : ID)
    (add : ∀ x, c.env.math.add .ambient x c.fee = x + c.fee)
    (ok : ∀ x ∈ VaultDelta.deltaAssets c s a id, fits (updated c a id x).value) :
    scalar c a id (VaultDelta.deltaAssets c s a id) = encode (VaultDelta.party c s a id) := by
  unfold VaultDelta.party
  cases h : VaultDelta.deltaAssets c s a id with
  | none => rfl
  | some x => exact representation c a id x (add x.value) (ok x h)

end XRPL.VaultFeeWords
