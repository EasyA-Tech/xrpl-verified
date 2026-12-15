import CheckRules

/-! A functional directory projection records one page locator per linked item.
    Account rows are post-common-processing, before the check-specific edits. -/
namespace XRPL.CheckLedger
open CheckRules SHAMap
open RootCodec (Row)

structure Ledger where
  accounts : Nat → Option Row
  checks : Key → Option Check
  dirs : Nat → Key → Option Nat

structure Attempt where
  code : Int
  candidate : Ledger
  amount : Int := 0
  metadata : Option Int := none

structure Outcome where
  code : Int
  state : Ledger
  amount : Int
  metadata : Option Int

def commit (s : Ledger) (a : Attempt) : Outcome :=
  if a.code = 0 then ⟨0,a.candidate,a.amount,a.metadata⟩ else ⟨a.code,s,0,none⟩

theorem commit_code (s : Ledger) (a : Attempt) : (commit s a).code = a.code := by
  unfold commit
  split <;> simp_all

theorem atomic (s : Ledger) (a : Attempt) (fail : a.code ≠ 0) :
    commit s a = ⟨a.code,s,0,none⟩ := by simp [commit,fail]

theorem applied (s : Ledger) (a : Attempt) (ok : a.code = 0) :
    commit s a = ⟨0,a.candidate,a.amount,a.metadata⟩ := by simp [commit,ok]

def first (a b : Int) : Int := if a = 0 then b else a

theorem first_zero (a b : Int) : first a b = 0 ↔ a = 0 ∧ b = 0 := by
  by_cases h : a = 0 <;> simp [first,h]

theorem priority {a : Int} (bad : a ≠ 0) (b : Int) : first a b = a := if_neg bad

def put {α : Type} (old : Key → α) (k : Key) (v : α) (j : Key) : α :=
  if TreeUpdate.sameKey j k then v else old j

theorem put_same {α : Type} (old : Key → α) (k : Key) (v : α) :
    put old k v k = v := by simp [put,TreeUpdate.sameKey_iff]

theorem put_other {α : Type} (old : Key → α) {k j : Key} (ne : j ≠ k) (v : α) :
    put old k v j = old j := by simp [put,TreeUpdate.sameKey_iff,ne]

def opening (x : Row) : Row := { x with owners := x.owners + 1 }

def debit (x : Row) (n : Int) : Row :=
  { x with owners := x.owners - 1, balance := x.balance - n }

def credit (y : Row) (n : Int) : Row := { y with balance := y.balance + n }

def install (s : Ledger) (k : Key) (c : Check) : Ledger :=
  ⟨fun a => if a = c.src then (s.accounts a).map opening else s.accounts a,
   put s.checks k (some c),
   fun a => if a = c.src then put (s.dirs a) k (some c.ownerNode)
       else if a = c.dst then put (s.dirs a) k (some c.destinationNode) else s.dirs a⟩

def remove (s : Ledger) (k : Key) (c : Check) (n : Int) : Ledger :=
  ⟨fun a => if a = c.src then (s.accounts a).map (fun x => debit x n)
       else if a = c.dst then (s.accounts a).map (fun y => credit y n) else s.accounts a,
   put s.checks k none,
   fun a => if a = c.src ∨ a = c.dst then put (s.dirs a) k none else s.dirs a⟩

def linked (s : Ledger) (k : Key) (c : Check) : Prop :=
  s.checks k = some c ∧ s.dirs c.src k = some c.ownerNode ∧
    s.dirs c.dst k = some c.destinationNode

def absent (s : Ledger) (k : Key) (c : Check) : Prop :=
  s.checks k = none ∧ s.dirs c.src k = none ∧ s.dirs c.dst k = none

def unchanged (s v : Ledger) (k : Key) (c : Check) : Prop :=
  (∀ a, a ≠ c.src → a ≠ c.dst → v.accounts a = s.accounts a ∧ v.dirs a = s.dirs a) ∧
  (∀ j, j ≠ k → v.checks j = s.checks j ∧ ∀ a, v.dirs a j = s.dirs a j)

theorem install_linked (s : Ledger) (k : Key) {c : Check} (diff : c.src ≠ c.dst) :
    linked (install s k c) k c := by simp [linked,install,diff.symm,put_same]

theorem remove_absent (s : Ledger) (k : Key) (c : Check) (n : Int) :
    absent (remove s k c n) k c := by simp [absent,remove,put_same]

theorem install_frame (s : Ledger) (k : Key) (c : Check) : unchanged s (install s k c) k c := by
  constructor
  · intro a hs hd
    simp [install,hs,hd]
  · intro j ne
    refine ⟨put_other _ ne _,?_⟩
    intro a
    simp only [install]
    split <;> try split
    all_goals simp [put_other _ ne]

theorem remove_frame (s : Ledger) (k : Key) (c : Check) (n : Int) :
    unchanged s (remove s k c n) k c := by
  constructor
  · intro a hs hd
    simp [remove,hs,hd]
  · intro j ne
    refine ⟨put_other _ ne _,?_⟩
    intro a
    simp only [remove]
    split <;> simp [put_other _ ne]

def record (d : Draft) (dp op : Option Nat) : Check :=
  ⟨d,op.getD 0,dp.getD 0⟩

def create (h : Hash) (ctx : Context) (s : Ledger) (d : Draft) (beforeFee : Int)
    (pseudo : Bool) (dp op : Option Nat) : Attempt :=
  { code := first (createFlight d) (first (createClaim ctx.parentTime d (s.accounts d.dst) pseudo)
        (createApply ctx.fees beforeFee (s.accounts d.src) dp op))
    candidate := install s (key h d) (record d dp op) }

theorem create_ok (h : Hash) (ctx : Context) (s : Ledger) (d : Draft) (beforeFee : Int)
    (pseudo : Bool) (dp op : Option Nat) :
    (create h ctx s d beforeFee pseudo dp op).code = 0 ↔
      createFlight d = 0 ∧ createClaim ctx.parentTime d (s.accounts d.dst) pseudo = 0 ∧
      createApply ctx.fees beforeFee (s.accounts d.src) dp op = 0 := by
  simp only [create,first_zero]

theorem create_effect {h : Hash} {ctx : Context} {s : Ledger} {d : Draft} {beforeFee : Int}
    {pseudo : Bool} {dp op : Option Nat} (ok : (create h ctx s d beforeFee pseudo dp op).code = 0) :
    let a := create h ctx s d beforeFee pseudo dp op
    let v := (commit s a).state
    let c := record d dp op
    linked v (key h d) c ∧ unchanged s v (key h d) c ∧ v.accounts d.dst = s.accounts d.dst ∧
    (commit s a).amount = 0 ∧ (commit s a).metadata = none ∧
    ∃ x, s.accounts d.src = some x ∧ v.accounts d.src = some (opening x) ∧
      reserve ctx.fees (x.owners + 1) ≤ beforeFee ∧ dp = some c.destinationNode ∧
      op = some c.ownerNode := by
  obtain ⟨hf,_,ha⟩ := (create_ok ..).mp ok
  have diff := ((create_flight _).mp hf).1
  obtain ⟨x,src,fund,dpSome,opSome⟩ := (create_apply ..).mp ha
  dsimp only
  rw [applied _ _ ok]
  refine ⟨install_linked _ _ (c := record d dp op) diff,install_frame _ _ _,?_,rfl,rfl,
    x,src,?_,fund,?_,?_⟩
  · simp [create,install,record,diff.symm]
  · simp [create,install,record,src]
  · cases dp <;> simp_all [record]
  · cases op <;> simp_all [record]

def ownerLink (s : Ledger) (k : Key) (c : Check) : Bool :=
  s.dirs c.src k == some c.ownerNode

def destLink (s : Ledger) (k : Key) (c : Check) : Bool :=
  s.dirs c.dst k == some c.destinationNode

def cancel (ctx : Context) (s : Ledger) (actor : Nat) (k : Key) : Attempt :=
  let flight := keyFlight ctx.cleanup k
  match s.checks k with
  | none => { code := first flight 140, candidate := s }
  | some c =>
    { code := first flight (first (cancelClaim ctx.parentTime actor (some c))
        (cleanupCode (c.src == c.dst || destLink s k c) (ownerLink s k c)))
      candidate := remove s k c 0 }

theorem cancel_ok (ctx : Context) (s : Ledger) (actor : Nat) (k : Key) :
    (cancel ctx s actor k).code = 0 ↔
    ∃ c, s.checks k = some c ∧ (ctx.cleanup = true → k ≠ zeroDigest) ∧
      (expired ctx.parentTime c.expiration = true ∨ actor = c.src ∨ actor = c.dst) ∧
      (c.src = c.dst ∨ s.dirs c.dst k = some c.destinationNode) ∧
      s.dirs c.src k = some c.ownerNode := by
  cases found : s.checks k <;> simp [cancel,found,first_zero,key_flight,cancel_permission,
    cleanup_iff,destLink,ownerLink]

theorem cancel_effect {ctx : Context} {s : Ledger} {actor : Nat} {k : Key} {c : Check}
    (found : s.checks k = some c) (ok : (cancel ctx s actor k).code = 0) :
    commit s (cancel ctx s actor k) = ⟨0,remove s k c 0,0,none⟩ := by
  rw [applied _ _ ok]
  simp [cancel,found]

theorem cancel_accounts (s : Ledger) (k : Key) (c : Check) (a : Nat) :
    (remove s k c 0).accounts a =
      if a = c.src then (s.accounts a).map (fun x => {x with owners := x.owners - 1})
      else s.accounts a := by
  cases eq : s.accounts a <;> simp [remove,eq,debit,credit]

/-- A demand is read only after preflight has established the unique amount field. -/
def demand (q : Request) : Demand := (parse q).getD (.exact 0)

def cash (ctx : Context) (s : Ledger) (q : Request) : Attempt :=
  let flight := cashFlight ctx.cleanup q
  let d := demand q
  match s.checks q.id with
  | none => { code := first flight 140, candidate := s }
  | some c =>
    let claim := cashClaim ctx q.actor d (some c) (s.accounts c.src) (s.accounts c.dst)
    match s.accounts c.src with
    | none => { code := first flight claim, candidate := s }
    | some x =>
      let n := deliver c.sendMax (released ctx.fees x) d
      { code := first flight (first claim (cashApply ctx.fees d c x
              (destLink s q.id c) (ownerLink s q.id c)))
        candidate := remove s q.id c n
        amount := n
        metadata := delivered c.sendMax (released ctx.fees x) d }

theorem missing_source (ctx : Context) (actor : Nat) (d : Demand) (c : Check)
    (y : Option Row) : cashClaim ctx actor d (some c) none y ≠ 0 := by
  cases y <;> simp [cashClaim,CheckRules.ite_eq]

theorem missing_destination (ctx : Context) (actor : Nat) (d : Demand) (c : Check) (x : Row) :
    cashClaim ctx actor d (some c) (some x) none ≠ 0 := by
  simp [cashClaim,CheckRules.ite_eq]

theorem cash_ok (ctx : Context) (s : Ledger) (q : Request) :
    (cash ctx s q).code = 0 ↔
      ∃ c x y, s.checks q.id = some c ∧ s.accounts c.src = some x ∧ s.accounts c.dst = some y ∧
        cashFlight ctx.cleanup q = 0 ∧
        cashClaim ctx q.actor (demand q) (some c) (some x) (some y) = 0 ∧
        cashApply ctx.fees (demand q) c x (destLink s q.id c) (ownerLink s q.id c) = 0 := by
  cases found : s.checks q.id with
  | none => simp [cash,found,first_zero]
  | some c =>
    cases src : s.accounts c.src with
    | none => simp [cash,found,src,first_zero,missing_source]
    | some x =>
      cases dst : s.accounts c.dst <;>
        simp [cash,found,src,dst,first_zero,missing_destination]

theorem cash_effect {ctx : Context} {s : Ledger} {q : Request} {c : Check} {x : Row}
    (found : s.checks q.id = some c) (src : s.accounts c.src = some x)
    (ok : (cash ctx s q).code = 0) :
    let n := deliver c.sendMax (released ctx.fees x) (demand q)
    commit s (cash ctx s q) =
      ⟨0,remove s q.id c n,n,delivered c.sendMax (released ctx.fees x) (demand q)⟩ := by
  rw [applied _ _ ok]
  simp [cash,found,src]

theorem cash_accounts {s : Ledger} (k : Key) {c : Check} {x y : Row} (n : Int)
    (diff : c.src ≠ c.dst) (src : s.accounts c.src = some x) (dst : s.accounts c.dst = some y) :
    (remove s k c n).accounts c.src = some (debit x n) ∧
    (remove s k c n).accounts c.dst = some (credit y n) := by
  simp [remove,src,dst,diff.symm]


/-- Apply the successful preflight and both liquidity gates before reading either edit. -/
theorem cash_settles {ctx : Context} {s : Ledger} {q : Request} (ok : (cash ctx s q).code = 0) :
    let out := commit s (cash ctx s q)
    ∃ c x y, linked s q.id c ∧ s.accounts c.src = some x ∧ s.accounts c.dst = some y ∧
      q.actor = c.dst ∧ c.src ≠ c.dst ∧ expired ctx.parentTime c.expiration = false ∧
      missingTag y c.destinationTag = false ∧ parse q = some (demand q) ∧
      0 < out.amount ∧ value (demand q) ≤ out.amount ∧ out.amount ≤ c.sendMax ∧
      out.amount ≤ released ctx.fees x ∧ reserve ctx.fees (x.owners-1) ≤ x.balance-out.amount ∧
      out.state.accounts c.src = some (debit x out.amount) ∧
      out.state.accounts c.dst = some (credit y out.amount) ∧
      absent out.state q.id c ∧ unchanged s out.state q.id c ∧
      out.metadata = delivered c.sendMax (released ctx.fees x) (demand q) := by
  obtain ⟨c,x,y,hx,src,dst,hf,hc,ha⟩ := (cash_ok ..).mp ok
  obtain ⟨_,m,eq,legal⟩ := (cash_flight ..).mp hf
  have demand_eq : demand q = m := by simp [demand,eq]
  rw [← demand_eq] at eq legal
  obtain ⟨actor,diff,tag,time,limit,_⟩ := (cash_claim ..).mp hc
  obtain ⟨funded,dp,op⟩ := (cash_apply ..).mp ha
  have positive : 0 < value (demand q) := legal.1
  obtain ⟨hp,lo,hi,paid⟩ := amount_bounds positive limit funded
  simp only [destLink,ownerLink,beq_iff_eq] at dp op
  dsimp only
  rw [cash_effect hx src ok]
  exact ⟨c,x,y,⟨hx,op,dp⟩,src,dst,actor,diff,time,tag,eq,hp,lo,hi,paid,
    (reserve_after hp paid).1,(cash_accounts q.id _ diff src dst).1,
    (cash_accounts q.id _ diff src dst).2,remove_absent ..,remove_frame ..,rfl⟩

theorem sum (x y : Row) (n : Int) :
    (debit x n).balance + (credit y n).balance = x.balance + y.balance := by
  simp only [debit,credit]
  omega

theorem valid_opening {x : Row} (good : RootCodec.Valid x) (fits : x.owners+1 < 2^32) :
    RootCodec.Valid (opening x) :=
  ⟨good.address,good.flags,good.sequence,fits,good.balance,good.previousLedger⟩

theorem valid_debit {x : Row} {n : Int} (good : RootCodec.Valid x)
    (positive : 0 ≤ n) (fits : n ≤ x.balance) : RootCodec.Valid (debit x n) := by
  have hi := good.balance.2
  have count := good.owners
  exact ⟨good.address,good.flags,good.sequence,by simp only [debit]; omega,
    by simp only [debit]; omega,good.previousLedger⟩

theorem valid_credit {x y : Row} {n : Int} (good : RootCodec.Valid y)
    (positive : 0 ≤ n) (fits : n ≤ x.balance)
    (total : x.balance + y.balance ≤ Accounting.cap) : RootCodec.Valid (credit y n) := by
  have lo := good.balance.1
  unfold Accounting.cap at total
  exact ⟨good.address,good.flags,good.sequence,good.owners,
    by simp only [credit]; omega,good.previousLedger⟩

theorem cash_accounting {ctx : Context} {s : Ledger} {q : Request}
    (ok : (cash ctx s q).code = 0) {c : Check} {x y : Row}
    (found : s.checks q.id = some c) (src : s.accounts c.src = some x)
    (dst : s.accounts c.dst = some y) (gx : RootCodec.Valid x) (gy : RootCodec.Valid y)
    (supply : x.balance + y.balance ≤ Accounting.cap) (frame : List Accounting.Entry)
    (total : Int) :
    let out := commit s (cash ctx s q)
    ∃ x' y', out.state.accounts c.src = some x' ∧ out.state.accounts c.dst = some y' ∧
      RootCodec.Valid x' ∧ RootCodec.Valid y' ∧
      x'.balance + y'.balance = x.balance + y.balance ∧
      Accounting.Commit ⟨.account x.balance :: .account y.balance :: frame,total⟩
        ⟨.account x'.balance :: .account y'.balance :: frame,total⟩ 0 0 := by
  obtain ⟨c',a,b,⟨h,_,_⟩,ha,hb,_,_,_,_,_,pos,_,_,fits,_,sa,sb,_⟩ := cash_settles ok
  obtain rfl := Option.some.inj (h.symm.trans found)
  obtain rfl := Option.some.inj (ha.symm.trans src)
  obtain rfl := Option.some.inj (hb.symm.trans dst)
  have enough := (reserve_after pos fits).2
  exact ⟨_,_,sa,sb,valid_debit gx (Int.le_of_lt pos) enough,
    valid_credit gy (Int.le_of_lt pos) enough supply,sum ..,neutral pos fits gy.balance.1 supply frame total⟩

theorem cash_failed_cleanup {ctx : Context} {s : Ledger} {q : Request} {c : Check} {x y : Row}
    (found : s.checks q.id = some c) (src : s.accounts c.src = some x)
    (dst : s.accounts c.dst = some y) (hf : cashFlight ctx.cleanup q = 0)
    (hc : cashClaim ctx q.actor (demand q) (some c) (some x) (some y) = 0)
    (paid : value (demand q) ≤ released ctx.fees x)
    (bad : ¬linked s q.id c) : commit s (cash ctx s q) = ⟨-195,s,0,none⟩ := by
  have enough := (deliver_test c.sendMax _ _).mpr paid
  have code : (cash ctx s q).code = -195 := by
    simp only [cash,found,src,dst,hf,hc,first,if_true,cashApply,Int.not_lt.mpr enough,if_false]
    simp only [linked,found,true_and] at bad
    simp [cleanupCode,destLink,ownerLink,CheckRules.ite_eq]
    exact fun hd hs => bad ⟨hs,hd⟩
  rw [atomic _ _ (by rw [code]; decide),code]

/-- The defensive doApply lookup and helper errors are explicit, even though
    a successful preclaim on this same state makes the missing lookups impossible. -/
def recheck (s : Ledger) (q : Request) : Int :=
  match s.checks q.id with
  | none => 105
  | some c => if (s.accounts c.src).isSome && (s.accounts q.actor).isSome then 0 else 105

def transferGate (isOpen : Bool) (sender receiver : Option Row) (n : Int) : Int :=
  match sender,receiver with
  | some x, some _ => if x.balance < n then (if isOpen then -395 else 105) else 0
  | _,_ => -192

theorem same_view {s : Ledger} {q : Request} {ctx : Context} {c : Check} {x y : Row}
    (found : s.checks q.id = some c) (src : s.accounts c.src = some x)
    (dst : s.accounts c.dst = some y)
    (hc : cashClaim ctx q.actor (demand q) (some c) (some x) (some y) = 0) :
    recheck s q = 0 := by
  have actor := ((cash_claim ..).mp hc).1
  simp [recheck,found,actor,src,dst]

theorem transfer_passes (isOpen : Bool) {ctx : Context} {q : Request} {c : Check} {x y : Row}
    (hf : cashFlight ctx.cleanup q = 0)
    (hc : cashClaim ctx q.actor (demand q) (some c) (some x) (some y) = 0)
    (enough : value (demand q) ≤ released ctx.fees x) :
    transferGate isOpen (some x) (some y) (deliver c.sendMax (released ctx.fees x) (demand q)) = 0 := by
  obtain ⟨_,m,eq,legal⟩ := (cash_flight ..).mp hf
  have pos : 0 < value (demand q) := by
    rw [demand,eq]
    exact legal.1
  have limit := ((cash_claim ..).mp hc).2.2.2.2.1
  obtain ⟨hp,_,_,fund⟩ := amount_bounds pos limit enough
  simp [transferGate,Int.not_lt.mpr (reserve_after hp fund).2]

theorem first_mem {a b : Int} {codes : List Int} (ha : a ∈ codes) (hb : b ∈ codes) :
    first a b ∈ codes := by unfold first; split <;> assumption

theorem create_codes (h : Hash) (ctx : Context) (s : Ledger) (d : Draft) (beforeFee : Int)
    (pseudo : Bool) (dp op : Option Nat) :
    (create h ctx s d beforeFee pseudo dp op).code ∈
      [0,-275,-298,-296,124,139,143,148,-192,141,121] := by
  refine first_mem ?_ (first_mem ?_ ?_)
  · unfold createFlight
    repeat' first | split | decide
  · unfold createClaim
    repeat' first | split | decide
  · unfold createApply
    repeat' first | split | decide

theorem cancel_codes (ctx : Context) (s : Ledger) (actor : Nat) (k : Key) :
    (cancel ctx s actor k).code ∈ [0,-299,140,139,-195] := by
  cases found : s.checks k <;> simp only [cancel,found]
  · refine first_mem ?_ (by decide)
    unfold keyFlight
    split <;> decide
  · refine first_mem ?_ (first_mem ?_ ?_)
    · unfold keyFlight
      split <;> decide
    · simp only [cancelClaim]
      split <;> decide
    · unfold cleanupCode
      repeat' first | split | decide

def cashCodes : List Int := [0,-299,-298,140,139,144,143,148,101,104,-195]

theorem cash_codes (ctx : Context) (s : Ledger) (q : Request) : (cash ctx s q).code ∈ cashCodes := by
  have hf : cashFlight ctx.cleanup q ∈ cashCodes := by
    unfold cashFlight
    repeat' first | split | decide
  cases found : s.checks q.id with
  | none =>
    simp only [cash,found]
    exact first_mem hf (by decide)
  | some c =>
    have hc : cashClaim ctx q.actor (demand q) (some c) (s.accounts c.src) (s.accounts c.dst)
        ∈ cashCodes := by
      simp only [cashClaim]
      repeat' first | split | decide
    cases src : s.accounts c.src <;> simp only [cash,found,src] at *
    · exact first_mem hf hc
    · refine first_mem hf (first_mem hc ?_)
      unfold cashApply cleanupCode
      repeat' first | split | decide

#print axioms create_effect
#print axioms cancel_ok
#print axioms cash_settles
#print axioms cash_accounting
#print axioms cash_failed_cleanup
#print axioms cash_codes

end XRPL.CheckLedger
