import EscrowCondition
import DepositEntry
import CheckLedger

/-! Native escrow, ordinary accounts and no bytecode or credential fields. -/
namespace XRPL.EscrowRules
open SHAMap EscrowCondition
open RootCodec (Row)
open CheckRules (reserve missingTag ite_eq)
open CheckLedger (first first_zero)

structure Context where
  fees : StoredPolicy.Fees
  parent : Nat
  cleanup35 : Bool := false
  smart : Bool := false
  token : Bool := false
  includeSeq : Bool := false

structure Terms where
  src : Nat
  dst : Nat
  amount : Int
  finish : Option Nat := none
  cancel : Option Nat := none
  lock : Option Blob := none
  sourceTag : Option Nat := none
  destinationTag : Option Nat := none

structure Entry extends Terms where
  storedSeq : Option Nat
  ownerNode : Nat
  destinationNode : Option Nat

structure Ref where
  owner : Nat
  seq : Nat

structure Request where
  actor : Nat
  ref : Ref
  cb : Option Blob := none
  fb : Option Blob := none

def input (r : Ref) : Blob := [0,0x75] ++ Finality.be 20 r.owner ++ Finality.be 4 r.seq

def key (h : Hash) (r : Ref) : Key := h (input r)

def bounded (r : Ref) := r.owner < 2^160 ∧ r.seq < 2^32

theorem key_length (r : Ref) : (input r).length = 26 := by simp [input]

theorem distinct_check (r : Ref) (x n : Nat) : input r ≠ CheckRules.input x n := by
  intro eq
  have h := congrArg (fun bs => bs[1]?) eq
  change (some (0x75 : Byte)) = some (0x43 : Byte) at h
  contradiction

theorem input_unique {r s : Ref} (a : bounded r) (b : bounded s) (eq : input r = input s) :
    r = s := by
  simp only [input,List.append_assoc,List.append_cancel_left_eq] at eq
  obtain ⟨src,seq⟩ := List.append_inj eq (by simp)
  have x := Finality.be_unique a.1 b.1 src
  have y := Finality.be_unique a.2 b.2 seq
  cases r; cases s; simp_all

theorem owner_binding {h : Hash} {r s : Ref} (a : bounded r) (b : bounded s)
    (localHash : h (input r) = h (input s) → input r = input s) (eq : key h r = key h s) :
    r.owner = s.owner ∧ r.seq = s.seq := by rw [input_unique a b (localHash eq)]; simp

def after (now : Nat) (mark : Option Nat) : Bool := mark.any (fun t => decide (t < now))

def createTime (now : Nat) (t : Terms) : Int :=
  if after now t.cancel then 139 else if after now t.finish then 139 else 0

def finishTime (now : Nat) (t : Terms) : Int :=
  if t.finish.isSome && !after now t.finish then 139
  else if after now t.cancel then 139 else 0

def cancelTime (now : Nat) (t : Terms) : Int :=
  if t.cancel.isNone then 139 else if !after now t.cancel then 139 else 0

theorem after_iff (now : Nat) (mark : Option Nat) :
    after now mark = true ↔ ∃ t, mark = some t ∧ t < now := by
  cases mark <;> simp [after]

theorem before_iff (now : Nat) (mark : Option Nat) :
    after now mark = false ↔ ∀ t, mark = some t → now ≤ t := by
  cases mark <;> simp [after]

theorem create_time (now : Nat) (t : Terms) :
    createTime now t = 0 ↔ (∀ c, t.cancel = some c → now ≤ c) ∧
      ∀ f, t.finish = some f → now ≤ f := by
  simp [createTime,ite_eq,before_iff]

theorem finish_time (now : Nat) (t : Terms) :
    finishTime now t = 0 ↔ (∀ f, t.finish = some f → f < now) ∧
      ∀ c, t.cancel = some c → now ≤ c := by
  cases e : t.finish <;> simp [finishTime,e,ite_eq,before_iff]

theorem cancel_time (now : Nat) (t : Terms) :
    cancelTime now t = 0 ↔ ∃ c, t.cancel = some c ∧ c < now := by
  cases e : t.cancel <;> simp [cancelTime,e,ite_eq,after_iff]

theorem disjoint {t : Terms} {f c : Nat} (paid : finishTime f t = 0)
    (back : cancelTime c t = 0) : f < c := by
  obtain ⟨k,eq,before⟩ := (cancel_time ..).mp back
  exact Nat.lt_of_le_of_lt (((finish_time ..).mp paid).2 _ eq) before

theorem at_finish {t : Terms} {f : Nat} (eq : t.finish = some f) :
    finishTime f t = 139 := by simp [finishTime,eq,after]

theorem at_cancel {t : Terms} {c : Nat} (eq : t.cancel = some c) :
    cancelTime c t = 139 ∧ (finishTime c t = 0 ↔ ∀ f, t.finish = some f → f < c) := by
  simp [cancelTime,finish_time,eq,after]

theorem cancel_forever {t : Terms} {a b : Nat} (valid : cancelTime a t = 0) (future : a ≤ b) :
    cancelTime b t = 0 ∧ finishTime b t ≠ 0 := by
  obtain ⟨c,eq,old⟩ := (cancel_time ..).mp valid
  exact ⟨(cancel_time ..).mpr ⟨c,eq,Nat.lt_of_lt_of_le old future⟩,
    fun h => Nat.not_lt.mpr future (disjoint h valid)⟩

def order (finish cancel : Option Nat) : Bool :=
  match finish,cancel with
  | none,none => false
  | some f,some c => decide (f < c)
  | _,_ => true

theorem order_iff (f c : Option Nat) : order f c = true ↔
    (f ≠ none ∨ c ≠ none) ∧ ∀ u v, f = some u → c = some v → u < v := by
  cases f <;> cases c <;> simp [order]

def createFlight (t : Terms) : Int :=
  if t.amount ≤ 0 then -298
  else if !order t.finish t.cancel then -296
  else if t.finish.isNone && t.lock.isNone then -299
  else if t.lock.any (fun cb => (condition cb).isNone) then -299 else 0

theorem create_flight (t : Terms) :
    createFlight t = 0 ↔ 0 < t.amount ∧ order t.finish t.cancel = true ∧
      (t.finish = none → t.lock ≠ none) ∧ ∀ cb, t.lock = some cb → (condition cb).isSome = true := by
  cases e : t.lock <;> simp [createFlight,e,ite_eq,Option.isSome_iff_ne_none]

theorem no_finish {t : Terms} (ok : createFlight t = 0) (missing : t.finish = none) :
    ∃ c cb, t.cancel = some c ∧ t.lock = some cb ∧ (condition cb).isSome = true := by
  obtain ⟨_,ord,req,parsed⟩ := (create_flight _).mp ok
  have cancel := ((order_iff ..).mp ord).1.resolve_left (fun ne => ne missing)
  obtain ⟨c,eq⟩ := Option.ne_none_iff_exists'.mp cancel
  obtain ⟨cb,hit⟩ := Option.ne_none_iff_exists'.mp (req missing)
  exact ⟨c,cb,eq,hit,parsed _ hit⟩

theorem lock_window {t : Terms} {f c : Nat} (ok : createFlight t = 0)
    (start : t.finish = some f) (stop : t.cancel = some c) :
    f < c ∧ finishTime c t = 0 ∧ cancelTime c t = 139 ∧ cancelTime (c+1) t = 0 := by
  have lt := ((order_iff ..).mp ((create_flight t).mp ok).2.1).2 _ _ start stop
  exact ⟨lt,(at_cancel stop).2.mpr (by simpa [start]),(at_cancel stop).1,
    (cancel_time ..).mpr ⟨c,stop,Nat.lt_succ_self _⟩⟩

def createClaim (dst : Option Row) (pseudo : Bool) : Int :=
  if dst.isNone then 124 else if pseudo then 139 else 0

theorem create_claim (dst : Option Row) (pseudo : Bool) :
    createClaim dst pseudo = 0 ↔ dst.isSome = true ∧ pseudo = false := by
  cases dst <;> simp [createClaim,ite_eq]

def funds (f : StoredPolicy.Fees) (x : Row) (amount : Int) : Int :=
  let need := reserve f (x.owners+1)
  if x.balance < need then 141
  else if x.balance - amount < need then 129 else 0

theorem funds_iff (f : StoredPolicy.Fees) (x : Row) {amount : Int} (pos : 0 < amount) :
    funds f x amount = 0 ↔ amount + reserve f (x.owners+1) ≤ x.balance := by
  simp [funds,ite_eq]
  omega

theorem funds_short (f : StoredPolicy.Fees) (x : Row) (amount : Int) :
    (funds f x amount = 141 ↔ x.balance < reserve f (x.owners+1)) ∧
    (funds f x amount = 129 ↔ reserve f (x.owners+1) ≤ x.balance ∧
      x.balance < amount + reserve f (x.owners+1)) := by
  simp [funds,ite_eq]
  omega

def createApply (ctx : Context) (t : Terms) (src dst : Option Row) (op dp : Option Nat) : Int :=
  first (createTime ctx.parent t) (match src with
  | none => -192
  | some x => first (funds ctx.fees x t.amount) (match dst with
    | none => 124
    | some y =>
      if missingTag y t.destinationTag then 143
      else if op.isNone then 121
      else if t.src != t.dst && dp.isNone then 121 else 0))

theorem create_apply (ctx : Context) (t : Terms) (x y : Row) (op dp : Option Nat)
    (pos : 0 < t.amount) :
    createApply ctx t (some x) (some y) op dp = 0 ↔
      createTime ctx.parent t = 0 ∧ t.amount + reserve ctx.fees (x.owners+1) ≤ x.balance ∧
      missingTag y t.destinationTag = false ∧ op.isSome = true ∧
      (t.src ≠ t.dst → dp.isSome = true) := by
  simp [createApply,first_zero,funds_iff _ _ pos,ite_eq,Option.isSome_iff_ne_none]

def finishFlight (h : Hash) (fix : Bool) (q : Request) : Int :=
  match q.cb,q.fb with
  | none,none => 0
  | some cb,some fb => parseGate fix (check h cb fb) cb fb
  | _,_ => -299

theorem finish_flight (h : Hash) (fix : Bool) (q : Request) :
    finishFlight h fix q = 0 ↔ (q.cb = none ∧ q.fb = none) ∨
      ∃ cb fb, q.cb = some cb ∧ q.fb = some fb ∧
        (fix = true → (condition cb).isSome = true ∧ (fulfillment fb).isSome = true) := by
  cases c : q.cb <;> cases f : q.fb <;> simp [finishFlight,c,f]
  exact syntax_eq (cached := none) (h := h) (by simp [coherent]) fix

def conditionGate (h : Hash) (q : Request) (stored : Option Blob) : Int :=
  match q.cb,q.fb with
  | none,_ => if stored.isSome then 146 else 0
  | some _,none => 144
  | some cb,some fb =>
    if !check h cb fb then 146 else if stored != some cb then 146 else 0

def opens (h : Hash) (q : Request) (stored : Option Blob) : Prop :=
  (stored = none ∧ q.cb = none ∧ q.fb = none) ∨
    ∃ cb fb xs, stored = some cb ∧ q.cb = some cb ∧ q.fb = some fb ∧
      fulfillment fb = some xs ∧ condition cb = some (List.ofFn (h xs),xs.length)

theorem opens_iff (h : Hash) (fix : Bool) (q : Request) (stored : Option Blob) :
    finishFlight h fix q = 0 ∧ conditionGate h q stored = 0 ↔ opens h q stored := by
  cases c : q.cb <;> cases f : q.fb <;> simp [opens,conditionGate,c,f,finishFlight,ite_eq]
  rename_i cb fb
  by_cases valid : check h cb fb = true
  · simp [valid,parseGate]
    constructor
    · intro e; exact ⟨cb,e,rfl,(check_iff ..).mp valid⟩
    · rintro ⟨_,hit,rfl,_⟩; exact hit
  · simp [valid]
    rintro _ _ rfl xs eq ne
    exact valid ((check_iff ..).mpr ⟨xs,eq,ne⟩)

theorem locked {h : Hash} {q : Request} {cb : Blob} (passed : opens h q (some cb)) :
    q.cb = some cb ∧ ∃ fb xs, q.fb = some fb ∧ fulfillment fb = some xs ∧
      xs.length ≤ 128 ∧ condition cb = some (List.ofFn (h xs),xs.length) := by
  rcases passed with ⟨no,_⟩ | ⟨c,fb,xs,e,hc,hf,hx,hit⟩
  · contradiction
  cases Option.some.inj e
  exact ⟨hc,fb,xs,hf,hx,fulfillment_length hx,hit⟩

def deposit (actor dest : Nat) (y : Option Row) (approved : Bool) : Int :=
  match y with
  | none => 124
  | some a =>
    if StoredPolicy.restricted a && actor != dest && !approved then 139 else 0

theorem deposit_ok (actor dest : Nat) (y : Row) (approved : Bool) :
    deposit actor dest (some y) approved = 0 ↔
      (StoredPolicy.restricted y = true → actor ≠ dest → approved = true) := by
  simp [deposit,ite_eq]

theorem deposit_stored (actor dest : Nat) (y : Row) (h : Hash) (tree : Tree)
    (wt : DepositEntry.WellTyped h tree actor dest) :
    deposit actor dest (some y) (StoredPolicy.approved h tree actor dest) = 0 ↔
      (StoredPolicy.restricted y = true → actor ≠ dest →
        ∃ r, DepositEntry.read h tree actor dest = some r) := by
  rw [deposit_ok,(DepositEntry.wellTyped_iff).mp wt]

def finishGates (smart : Bool) (dep cond : Int) : Int :=
  if smart then first dep cond else first cond dep

theorem finish_gates (smart : Bool) (dep cond : Int) :
    finishGates smart dep cond = 0 ↔ dep = 0 ∧ cond = 0 := by
  cases smart <;> simp [finishGates,first_zero,and_comm]

theorem priority_switch (dep cond : Int) (d : dep ≠ 0) (c : cond ≠ 0) :
    finishGates true dep cond = dep ∧ finishGates false dep cond = cond := by
  simp [finishGates,first,d,c]

def targetClaim (early present : Bool) : Int :=
  if early && !present then 138 else 0

def missingApply (early : Bool) : Int := if early then 144 else 138

theorem missing_result (early : Bool) :
    first (targetClaim early false) (missingApply early) = 138 := by cases early <;> rfl

theorem target_present (early : Bool) : targetClaim early true = 0 := by cases early <;> rfl

def cleanup (owner destination : Bool) (e : Entry) : Int :=
  if !owner then -195 else if e.destinationNode.isSome && !destination then -195 else 0

theorem cleanup_ok (owner destination : Bool) (e : Entry) :
    cleanup owner destination e = 0 ↔ owner = true ∧
      (e.destinationNode.isSome = true → destination = true) := by
  simp [cleanup,ite_eq]

def finishApply (h : Hash) (ctx : Context) (q : Request) (e : Entry) (y : Option Row)
    (approved owner destination : Bool) : Int :=
  first (finishTime ctx.parent e.toTerms)
    (first (finishGates ctx.smart (deposit q.actor e.dst y approved) (conditionGate h q e.lock))
      (cleanup owner destination e))

theorem can_finish (h : Hash) (ctx : Context) (q : Request) (e : Entry) (y : Option Row)
    (approved owner destination : Bool) :
    first (finishFlight h ctx.cleanup35 q) (finishApply h ctx q e y approved owner destination) = 0 ↔
      finishTime ctx.parent e.toTerms = 0 ∧ opens h q e.lock ∧
      deposit q.actor e.dst y approved = 0 ∧ cleanup owner destination e = 0 := by
  simp only [first_zero,finishApply,finish_gates,← opens_iff h ctx.cleanup35]
  constructor
  · rintro ⟨f,t,⟨d,c⟩,cl⟩; exact ⟨t,⟨f,c⟩,d,cl⟩
  · rintro ⟨t,⟨f,c⟩,d,cl⟩; exact ⟨f,t,⟨d,c⟩,cl⟩

def cancelApply (ctx : Context) (e : Entry) (owner destination : Bool) : Int :=
  first (cancelTime ctx.parent e.toTerms) (cleanup owner destination e)

theorem can_cancel (ctx : Context) (e : Entry) (owner destination : Bool) :
    cancelApply ctx e owner destination = 0 ↔
      cancelTime ctx.parent e.toTerms = 0 ∧ cleanup owner destination e = 0 := first_zero ..

theorem timing_exclusive {h : Hash} {ctx : Context} {q : Request} {e : Entry} {y : Option Row}
    {approved owner destination : Bool}
    (pay : first (finishFlight h ctx.cleanup35 q)
      (finishApply h ctx q e y approved owner destination) = 0)
    (c : Context) (earlier : c.parent ≤ ctx.parent) (o d : Bool) :
    cancelApply c e o d = 139 := by
  have eq := ((can_finish ..).mp pay).1
  have no : cancelTime c.parent e.toTerms ≠ 0 := fun h => Nat.not_lt.mpr earlier (disjoint eq h)
  have reject : cancelTime c.parent e.toTerms = 139 := by
    unfold cancelTime at *
    split <;> try rfl
    split <;> simp_all
  simp [cancelApply,reject,first]

theorem priority_example (h : Hash) (ctx : Context) (q : Request) (e : Entry)
    (time : finishTime ctx.parent e.toTerms = 0) (bad : conditionGate h q e.lock = 146) :
    finishApply h {ctx with smart := true} q e none false true true = 124 ∧
    finishApply h {ctx with smart := false} q e none false true true = 146 := by
  simp [finishApply,finishGates,deposit,bad,time,first]

#print axioms lock_window
#print axioms funds_iff
#print axioms opens_iff
#print axioms deposit_stored
#print axioms can_finish
#print axioms timing_exclusive

end XRPL.EscrowRules
