import EscrowRules

/-! Functional native escrow edits. Directory entries are page locators. -/
namespace XRPL.EscrowLedger
open SHAMap EscrowRules
open RootCodec (Row)
open CheckLedger (put put_same put_other first first_zero first_mem)

structure Ledger where
  accounts : Nat → Option Row
  escrows : Key → Option Entry
  dirs : Nat → Key → Option Nat
  approved : Nat → Nat → Bool

structure Outcome where
  code : Int
  state : Ledger

def commit (s : Ledger) (code : Int) (next : Ledger) : Outcome :=
  ⟨code,if code = 0 then next else s⟩

theorem atomic (s v : Ledger) {code : Int} (bad : code ≠ 0) :
    commit s code v = ⟨code,s⟩ := by simp [commit,bad]

def record (ctx : Context) (t : Terms) (seq : Nat) (op dp : Option Nat) : Entry :=
  ⟨t,if ctx.includeSeq then some seq else none,op.getD 0,if t.src = t.dst then none else dp⟩

def locked (x : Row) (n : Int) : Row :=
  {x with balance := x.balance - n, owners := x.owners+1}

def released (x : Row) (owner credit : Bool) (n : Int) : Row :=
  { x with
    balance := if credit then x.balance + n else x.balance
    owners := if owner then x.owners-1 else x.owners}

def uncount (x : Row) : Row := { x with owners := x.owners - 1 }
def pay (x : Row) (n : Int) : Row := { x with balance := x.balance + n }

theorem release_order (x : Row) (owner credit : Bool) (n : Int) :
    let u := fun y => if owner then uncount y else y
    let v := fun y => if credit then pay y n else y
    u (v x) = released x owner credit n ∧ v (u x) = released x owner credit n := by
  cases owner <;> cases credit <;> exact ⟨rfl,rfl⟩

theorem self_inverse (x : Row) (n : Int) :
    released (locked x n) true true n = x := by simp [released,locked]

def openAt (s : Ledger) (k : Key) (e : Entry) : Ledger :=
  { s with
    accounts := fun a =>
      if a = e.src then (s.accounts a).map (fun x => locked x e.amount) else s.accounts a
    escrows := put s.escrows k (some e)
    dirs := fun a =>
      if a = e.src then put (s.dirs a) k (some e.ownerNode)
      else if a = e.dst then put (s.dirs a) k e.destinationNode else s.dirs a }

def releaseAt (s : Ledger) (k : Key) (e : Entry) (toAddr : Nat) : Ledger :=
  { s with
    accounts := fun a =>
      (s.accounts a).map (fun x => released x (a == e.src) (a == toAddr) e.amount)
    escrows := put s.escrows k none
    dirs := fun a =>
      if a = e.src ∨ (a = e.dst ∧ e.destinationNode.isSome = true)
      then put (s.dirs a) k none else s.dirs a }

def ownLink (s : Ledger) (k : Key) (e : Entry) : Bool :=
  s.dirs e.src k == some e.ownerNode

def destLink (s : Ledger) (k : Key) (e : Entry) : Bool :=
  s.dirs e.dst k == e.destinationNode

def linked (s : Ledger) (k : Key) (e : Entry) : Prop :=
  s.escrows k = some e ∧ s.dirs e.src k = some e.ownerNode ∧
  (e.destinationNode.isSome = true → s.dirs e.dst k = e.destinationNode)

def absent (s : Ledger) (k : Key) (e : Entry) : Prop :=
  s.escrows k = none ∧ s.dirs e.src k = none ∧
  (e.destinationNode.isSome = true → s.dirs e.dst k = none)

def frame (s v : Ledger) (k : Key) (e : Entry) : Prop :=
  v.approved = s.approved ∧
  (∀ a, a ≠ e.src → a ≠ e.dst → v.accounts a = s.accounts a ∧ v.dirs a = s.dirs a) ∧
  ∀ j, j ≠ k → v.escrows j = s.escrows j ∧ ∀ a, v.dirs a j = s.dirs a j

theorem open_links (s : Ledger) (k : Key) {e : Entry}
    (self : e.src = e.dst → e.destinationNode = none) : linked (openAt s k e) k e := by
  by_cases eq : e.src = e.dst
  · simp [linked,openAt,put_same,eq,self eq]
  · simp [linked,openAt,put_same,Ne.symm eq]

theorem release_links (s : Ledger) (k : Key) (e : Entry) (a : Nat) :
    absent (releaseAt s k e a) k e := by
  refine ⟨put_same ..,by simp [releaseAt,put_same],?_⟩
  intro h
  simp [releaseAt,put_same,h]

theorem open_frame (s : Ledger) (k : Key) (e : Entry) : frame s (openAt s k e) k e := by
  refine ⟨rfl,?_,?_⟩
  · intro a src dst; simp [openAt,src,dst]
  · intro j ne
    refine ⟨put_other _ ne _,?_⟩
    intro a
    simp only [openAt]
    split <;> try split
    all_goals simp [put_other _ ne]

theorem release_frame (s : Ledger) (k : Key) (e : Entry) {a : Nat} (toAddr : a = e.src ∨ a = e.dst) :
    frame s (releaseAt s k e a) k e := by
  refine ⟨rfl,?_,?_⟩
  · intro b src dst
    have ne : b ≠ a := by rcases toAddr with rfl | rfl <;> assumption
    cases h : s.accounts b <;> simp [releaseAt,h,src,dst,ne,released]
  · intro j ne
    refine ⟨put_other _ ne _,?_⟩
    intro b
    simp only [releaseAt]
    split <;> simp [put_other _ ne]

def createCode (ctx : Context) (s : Ledger) (t : Terms) (pseudo : Bool) (op dp : Option Nat) : Int :=
  first (createFlight t) (first (createClaim (s.accounts t.dst) pseudo)
    (createApply ctx t (s.accounts t.src) (s.accounts t.dst) op dp))

def create (h : Hash) (ctx : Context) (s : Ledger) (t : Terms) (seq : Nat)
    (pseudo : Bool) (op dp : Option Nat) : Outcome :=
  commit s (createCode ctx s t pseudo op dp)
    (openAt s (key h ⟨t.src,seq⟩) (record ctx t seq op dp))

theorem create_ok (ctx : Context) (s : Ledger) (t : Terms) (pseudo : Bool) (op dp : Option Nat) :
    createCode ctx s t pseudo op dp = 0 ↔
      createFlight t = 0 ∧ createTime ctx.parent t = 0 ∧ pseudo = false ∧
      ∃ x y, s.accounts t.src = some x ∧ s.accounts t.dst = some y ∧
      t.amount + CheckRules.reserve ctx.fees (x.owners+1) ≤ x.balance ∧
      CheckRules.missingTag y t.destinationTag = false ∧ op.isSome = true ∧
      (t.src ≠ t.dst → dp.isSome = true) := by
  simp only [createCode,first_zero,create_claim]
  by_cases ok : createFlight t = 0
  · have pos := ((create_flight t).mp ok).1
    cases src : s.accounts t.src <;> cases dst : s.accounts t.dst <;>
      simp [ok,create_apply _ _ _ _ _ _ pos,createApply,first_zero,funds_iff _ _ pos,
        CheckRules.ite_eq,Option.isSome_iff_ne_none,and_assoc,and_comm,and_left_comm]
  · simp [ok]

theorem create_effect {h : Hash} {ctx : Context} {s : Ledger} {t : Terms} {seq : Nat}
    {pseudo : Bool} {op dp : Option Nat} (ok : (create h ctx s t seq pseudo op dp).code = 0) :
    let v := (create h ctx s t seq pseudo op dp).state
    let k := key h ⟨t.src,seq⟩
    let e := record ctx t seq op dp
    linked v k e ∧ frame s v k e ∧ 0 < e.amount ∧
    ∃ x, s.accounts e.src = some x ∧ v.accounts e.src = some (locked x e.amount) ∧
      CheckRules.reserve ctx.fees (x.owners+1) ≤ x.balance - e.amount := by
  change createCode ctx s t pseudo op dp = 0 at ok
  obtain ⟨flt,_,_,x,_,src,_,bound,_⟩ := (create_ok ..).mp ok
  simp only [create,commit,ok,if_true]
  refine ⟨open_links _ _ ?_,open_frame ..,((create_flight _).mp flt).1,x,src,?_,?_⟩
  · simp [record]; intro; simp_all
  · simp [openAt,record,src]
  · simp only [record]; omega

inductive Close where
  | finish (q : Request)
  | cancel (actor : Nat) (ref : Ref)

def target : Close → Ref
  | .finish q => q.ref
  | .cancel _ r => r

def payee (e : Entry) : Close → Nat
  | .finish _ => e.dst
  | .cancel .. => e.src

def presentCode (sha : Hash) (ctx : Context) (s : Ledger) (k : Key) (e : Entry) : Close → Int
  | .finish q =>
    first (finishFlight sha ctx.cleanup35 q)
      (finishApply sha ctx q e (s.accounts e.dst) (s.approved q.actor e.dst)
        (ownLink s k e) (destLink s k e))
  | .cancel _ _ => cancelApply ctx e (ownLink s k e) (destLink s k e)

def absentCode (sha : Hash) (ctx : Context) : Close → Int
  | .finish q =>
    let early := ctx.token || ctx.smart
    first (finishFlight sha ctx.cleanup35 q)
      (first (targetClaim early false) (missingApply early))
  | .cancel .. => first (targetClaim ctx.token false) (missingApply ctx.token)

def settle (h sha : Hash) (ctx : Context) (s : Ledger) (a : Close) : Outcome :=
  let k := key h (target a)
  match s.escrows k with
  | none => ⟨absentCode sha ctx a,s⟩
  | some e => commit s (presentCode sha ctx s k e a) (releaseAt s k e (payee e a))

theorem absent_error (sha : Hash) (ctx : Context) (a : Close) : absentCode sha ctx a ≠ 0 := by
  cases a <;> simp [absentCode,missing_result,first_zero]

theorem settle_ok (h sha : Hash) (ctx : Context) (s : Ledger) (a : Close) :
    (settle h sha ctx s a).code = 0 ↔ ∃ e, s.escrows (key h (target a)) = some e ∧
      presentCode sha ctx s (key h (target a)) e a = 0 := by
  cases hit : s.escrows (key h (target a)) <;> simp [settle,hit,absent_error,commit]

theorem settle_failure {h sha : Hash} {ctx : Context} {s : Ledger} {a : Close}
    (fail : (settle h sha ctx s a).code ≠ 0) : (settle h sha ctx s a).state = s := by
  cases hit : s.escrows (key h (target a)) <;> simp [settle,hit,commit] at *
  exact fun h => (fail h).elim

theorem settle_effect {h sha : Hash} {ctx : Context} {s : Ledger} {a : Close} {e : Entry}
    (ok : (settle h sha ctx s a).code = 0) (hit : s.escrows (key h (target a)) = some e) :
    (settle h sha ctx s a).state = releaseAt s (key h (target a)) e (payee e a) := by
  simp [settle,hit,commit] at *
  exact fun h => (h ok).elim

theorem finish_ok (h sha : Hash) (ctx : Context) (s : Ledger) (q : Request) :
    (settle h sha ctx s (.finish q)).code = 0 ↔
      ∃ e y, linked s (key h q.ref) e ∧ finishTime ctx.parent e.toTerms = 0 ∧
        opens sha q e.lock ∧ s.accounts e.dst = some y ∧
        (StoredPolicy.restricted y = true → q.actor ≠ e.dst → s.approved q.actor e.dst = true) := by
  rw [settle_ok]
  simp only [target,presentCode,can_finish,cleanup_ok,ownLink,destLink,beq_iff_eq,linked]
  constructor
  · rintro ⟨e,hit,t,proof,d,o,r⟩
    cases y : s.accounts e.dst with
    | none => simp [y,deposit] at d
    | some row =>
      rw [y,deposit_ok] at d
      exact ⟨e,row,⟨hit,o,r⟩,t,proof,y,d⟩
  · rintro ⟨e,y,⟨hit,o,r⟩,t,proof,hy,d⟩
    exact ⟨e,hit,t,proof,by rw [hy,deposit_ok]; exact d,o,r⟩

theorem cancel_ok (h sha : Hash) (ctx : Context) (s : Ledger) (actor : Nat) (r : Ref) :
    (settle h sha ctx s (.cancel actor r)).code = 0 ↔
      ∃ e, linked s (key h r) e ∧ cancelTime ctx.parent e.toTerms = 0 := by
  simp only [settle_ok,target,presentCode,can_cancel,cleanup_ok,ownLink,destLink,beq_iff_eq,linked]
  constructor
  · rintro ⟨e,hit,t,o,d⟩; exact ⟨e,⟨hit,o,d⟩,t⟩
  · rintro ⟨e,⟨hit,o,d⟩,t⟩; exact ⟨e,hit,t,o,d⟩

theorem cancel_actor (h sha : Hash) (ctx : Context) (s : Ledger) (a b : Nat) (r : Ref) :
    settle h sha ctx s (.cancel a r) = settle h sha ctx s (.cancel b r) := by
  simp [settle,target,presentCode,absentCode,payee]

theorem exclusive {h sha : Hash} {ctx : Context} {s : Ledger} {q : Request}
    (pay : (settle h sha ctx s (.finish q)).code = 0)
    (other : Context) (time : other.parent ≤ ctx.parent) (actor : Nat) :
    (settle h sha other s (.cancel actor q.ref)).code ≠ 0 := by
  obtain ⟨e,_,⟨entry,_⟩,timeOK,_⟩ := (finish_ok ..).mp pay
  intro back
  obtain ⟨z,⟨hit,_⟩,ct⟩ := (cancel_ok ..).mp back
  cases Option.some.inj (entry.symm.trans hit)
  exact Nat.not_lt.mpr time (disjoint timeOK ct)

theorem clears {h sha : Hash} {ctx : Context} {s : Ledger} {a : Close}
    (ok : (settle h sha ctx s a).code = 0) :
    let k := key h (target a)
    let v := (settle h sha ctx s a).state
    ∃ e, linked s k e ∧ absent v k e ∧ frame s v k e := by
  obtain ⟨e,hit,win⟩ := (settle_ok ..).mp ok
  dsimp only
  rw [settle_effect ok hit]
  have party : payee e a = e.src ∨ payee e a = e.dst := by cases a <;> simp [payee]
  refine ⟨e,⟨hit,?_⟩,release_links ..,release_frame _ _ _ party⟩
  cases a with
  | finish q =>
    have cleanup := ((can_finish ..).mp win).2.2.2
    simpa only [cleanup_ok,ownLink,destLink,beq_iff_eq] using cleanup
  | cancel actor r =>
    have cleanup := ((can_cancel ..).mp win).2
    simpa only [cleanup_ok,ownLink,destLink,beq_iff_eq] using cleanup

theorem charged (s : Ledger) (k : Key) (e : Entry) {x : Row}
    (src : s.accounts e.src = some x) :
    (openAt s k e).accounts e.src = some (locked x e.amount) := by
  simp [openAt,src]

theorem credited (s : Ledger) (k : Key) (e : Entry) (a : Nat) {y : Row}
    (recipient : s.accounts a = some y) :
    (releaseAt s k e a).accounts a = some (released y (a == e.src) true e.amount) := by
  simp [releaseAt,recipient]

theorem discharged (s : Ledger) (k : Key) (e : Entry) (a : Nat) {x : Row}
    (src : s.accounts e.src = some x) :
    (releaseAt s k e a).accounts e.src = some (released x true (e.src == a) e.amount) := by
  simp [releaseAt,src]

theorem lock_accounting {ctx : Context} {s : Ledger} {t : Terms} {x : Row}
    {pseudo : Bool} {op dp : Option Nat} (ok : createCode ctx s t pseudo op dp = 0)
    (src : s.accounts t.src = some x) (good : RootCodec.Valid x) (room : x.owners+1 < 2^32) :
    Accounting.accepts (Accounting.lockEscrow x.balance t.amount) 0 0 = true ∧
    RootCodec.Valid (locked x t.amount) ∧
    StoredPolicy.reserve ctx.fees (locked x t.amount) ≤ (locked x t.amount).balance := by
  obtain ⟨hf,_,_,u,_,hs,_,bound,_⟩ := (create_ok ..).mp ok
  cases Option.some.inj (src.symm.trans hs)
  have pos := ((create_flight _).mp hf).1
  have lo := CheckRules.reserve_nonnegative ctx.fees (x.owners+1)
  have hi := good.balance.2
  obtain ⟨acc,res⟩ := Accounting.escrow_lock pos bound lo hi
  exact ⟨acc,⟨good.address,good.flags,good.sequence,room,by simp only [locked]; omega,
    good.previousLedger⟩,res⟩

theorem release_accounting {h sha : Hash} {ctx : Context} {s : Ledger} {a : Close} {e : Entry}
    {y : Row} (ok : (settle h sha ctx s a).code = 0) (hit : s.escrows (key h (target a)) = some e)
    (dst : s.accounts (payee e a) = some y) (pos : 0 < e.amount) (good : RootCodec.Valid y)
    (cap : y.balance + e.amount ≤ Accounting.cap) :
    Accounting.accepts (Accounting.freeEscrow y.balance e.amount) 0 0 = true ∧
    ∃ z, (settle h sha ctx s a).state.accounts (payee e a) = some z ∧ RootCodec.Valid z ∧
      z.balance = y.balance + e.amount ∧ y.balance < z.balance := by
  obtain ⟨acc,gain⟩ := Accounting.escrow_release pos cap good.balance.1
  rw [settle_effect ok hit]
  refine ⟨acc,_,credited _ _ _ _ dst,⟨good.address,good.flags,good.sequence,?_,?_,good.previousLedger⟩,
    rfl,gain⟩
  · have hi := good.owners
    simp only [released]
    split <;> omega
  · have lo := good.balance.1
    unfold Accounting.cap at cap
    simp only [released,if_true]
    omega

theorem create_codes (ctx : Context) (s : Ledger) (t : Terms) (pseudo : Bool) (op dp : Option Nat) :
    createCode ctx s t pseudo op dp ∈ [0,-298,-296,-299,124,139,-192,141,129,143,121] := by
  refine first_mem ?_ (first_mem ?_ ?_)
  · unfold createFlight
    repeat' first | split | decide
  · unfold createClaim
    repeat' first | split | decide
  · unfold createApply
    refine first_mem ?_ ?_
    · unfold createTime
      repeat' first | split | decide
    · split
      · decide
      refine first_mem ?_ ?_
      · simp only [funds]
        repeat' first | split | decide
      · repeat' first | split | decide

def finishCodes : List Int := [0,-299,138,139,124,146,-195]

theorem flight_codes (sha : Hash) (fix : Bool) (q : Request) :
    finishFlight sha fix q ∈ finishCodes := by
  unfold finishFlight
  split
  · decide
  · unfold EscrowCondition.parseGate
    split <;> decide
  · decide

theorem finish_codes (h sha : Hash) (ctx : Context) (s : Ledger) (q : Request) :
    (settle h sha ctx s (.finish q)).code ∈ finishCodes := by
  cases found : s.escrows (key h q.ref) with
  | none =>
    simp only [settle,target,found,absentCode,missing_result]
    exact first_mem (flight_codes ..) (by decide)
  | some e =>
    simp only [settle,target,found,commit,presentCode,finishApply]
    by_cases ok : finishFlight sha ctx.cleanup35 q = 0
    case neg =>
      rw [CheckLedger.priority ok]
      exact flight_codes ..
    rw [ok,show ∀ n : Int, first 0 n = n from fun _ => rfl]
    refine first_mem ?_ (first_mem ?_ ?_)
    · unfold finishTime
      repeat' first | split | decide
    · have dep : deposit q.actor e.dst (s.accounts e.dst) (s.approved q.actor e.dst) ∈ finishCodes := by
        unfold deposit
        repeat' first | split | decide
      have cond : conditionGate sha q e.lock ∈ finishCodes := by
        cases cb : q.cb <;> cases fb : q.fb <;> simp only [conditionGate,cb,fb]
        all_goals repeat' first | split | decide
        simp [finishFlight,cb,fb] at ok
      unfold finishGates
      split
      · exact first_mem dep cond
      · exact first_mem cond dep
    · unfold cleanup
      repeat' first | split | decide

theorem cancel_codes (h sha : Hash) (ctx : Context) (s : Ledger) (actor : Nat) (r : Ref) :
    (settle h sha ctx s (.cancel actor r)).code ∈ [0,138,139,-195] := by
  cases found : s.escrows (key h r) with
  | none =>
    simp only [settle,target,found,absentCode,missing_result]
    decide
  | some e =>
    simp only [settle,target,found,presentCode,cancelApply,commit]
    refine first_mem ?_ ?_
    · unfold cancelTime
      repeat' first | split | decide
    · unfold cleanup
      repeat' first | split | decide

#print axioms create_effect
#print axioms finish_ok
#print axioms cancel_ok
#print axioms exclusive
#print axioms clears
#print axioms lock_accounting
#print axioms release_accounting
#print axioms finish_codes
end XRPL.EscrowLedger
