import TicketCreate

/-! Financial projection of the TicketCreate state transition. Source rows
    here are the required AccountRoot fields before metadata threading. -/
namespace XRPL.TicketFee
open TicketBook (State)
open TicketCreate (Context Request Decision route run)
open Accounting (cap)

/-- The seven common fields. Other account fields remain in the state. -/
def row (s : State) : RootCodec.Row := s.source.row

def put (s : State) (x : RootCodec.Row) : State :=
  {s with source := {s.source with row := x}}

def initial (x : RootCodec.Row) : State := {source := {row := x}}

def charged (s : State) (c : Context) (r : Request) : Int :=
  (route s c r).charge s r

variable {s : State} {c : Context} {r : Request}

theorem row_put (s : State) (x : RootCodec.Row) : row (put s x) = x := rfl

theorem put_row (s : State) : put s (row s) = s := rfl

theorem put_put (s : State) (x y : RootCodec.Row) : put (put s x) y = put s y := rfl

theorem put_frame (s : State) (x : RootCodec.Row) :
    (put s x).count = s.count ∧ (put s x).rows = s.rows ∧
    (put s x).prior = s.prior ∧ (put s x).others = s.others ∧
    (put s x).source.sponsor = s.source.sponsor ∧
    (put s x).source.sponsoredOwners = s.source.sponsoredOwners ∧
    (put s x).source.sponsoringOwners = s.source.sponsoringOwners ∧
    (put s x).source.sponsoringAccounts = s.source.sponsoringAccounts :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initial_ok (x : RootCodec.Row) :
    row (initial x) = x ∧ TicketBook.Coherent (initial x) := by
  refine ⟨rfl,?_⟩
  constructor <;> simp [initial,Authorization.WellFormed,TicketBook.project,TicketBook.ids,
    TicketBook.field]

theorem loss (s : State) (c : Context) (r : Request) :
    (row s).balance - (row (run s c r)).balance = charged s c r := by
  unfold charged
  cases h : route s c r with
  | exclude code => rw [TicketCreate.discarded h]; simp [Decision.charge]
  | feeOnly code => rw [(TicketCreate.fee_effect h).1]; simp [Decision.charge,row,TicketBook.post]; omega
  | full => rw [(TicketCreate.full_effect h).1]; simp [Decision.charge,row,TicketBook.post]; omega

theorem balance (s : State) (c : Context) (r : Request) :
    (row (run s c r)).balance = (row s).balance - charged s c r := by
  have := loss s c r
  omega

theorem full (h : route s c r = .full) :
    (row s).balance - (row (run s c r)).balance = r.tx.fee := by
  rw [loss,charged,h]
  rfl

theorem reset {code : Int} (h : route s c r = .feeOnly code) :
    (row s).balance - (row (run s c r)).balance = min r.tx.fee (row s).balance := by
  rw [loss,charged,h]
  simp [Decision.charge,TicketCreate.claim,Accounting.resetFee,row]
  split <;> omega

theorem rejected {code : Int} (h : route s c r = .exclude code) :
    run s c r = s ∧ charged s c r = 0 ∧
      (row s).balance - (row (run s c r)).balance = 0 := by
  simp [TicketCreate.discarded h,charged,h,Decision.charge]

theorem requested (ok : (route s c r).committed = true) :
    0 ≤ r.tx.fee ∧ r.tx.fee ≤ cap := by
  have flight := ((TicketCreate.gate_iff ..).mp (TicketCreate.accepted ok).1).1
  obtain ⟨_,_,pass,_⟩ := (CommonFlight.invoke_iff ..).mp flight
  have legal := ((CommonFlight.preflight1_iff ..).mp pass).2.2.2.1
  simpa [TicketCreate.header,CommonFlight.fee_iff,cap] using legal

theorem committed (ok : (route s c r).committed = true) (hb : 0 ≤ (row s).balance) :
    charged s c r = min r.tx.fee (row s).balance := by
  cases h : route s c r with
  | exclude code => simp [h,Decision.committed] at ok
  | feeOnly code => exact (loss s c r).symm.trans (reset h)
  | full =>
    have pass := ((TicketCreate.local_iff ..).mp ((TicketCreate.route_full ..).mp h).2.2.1).1
    have funded := ((TicketCreate.fee_iff hb).mp pass).2.2
    rw [← loss,full h]
    unfold row
    omega

theorem charge_formula (s : State) (c : Context) (r : Request) (hb : 0 ≤ (row s).balance) :
    charged s c r = if (route s c r).committed then min r.tx.fee (row s).balance else 0 := by
  cases h : (route s c r).committed
  · cases d : route s c r <;> simp [charged,d,Decision.charge,Decision.committed] at h ⊢
  · exact committed h hb

theorem bounds (s : State) (c : Context) (r : Request) (hb : 0 ≤ (row s).balance) :
    0 ≤ charged s c r ∧ charged s c r ≤ (row s).balance ∧ charged s c r ≤ cap ∧
      ((route s c r).committed = true → charged s c r ≤ r.tx.fee) := by
  rw [charge_formula s c r hb]
  split
  · rename_i ok
    have := requested ok
    omega
  · simp_all [cap]

theorem shortfall_iff (ok : (route s c r).committed = true) (hb : 0 ≤ (row s).balance) :
    charged s c r < r.tx.fee ↔ TicketCreate.checkFee s r = 136 := by
  have hf := requested ok
  have nonneg : ¬ TicketCreate.checkFee s r < 0 := by
    intro bad
    rw [(TicketCreate.fee_rejected (TicketCreate.accepted ok).1 bad).1] at ok
    contradiction
  have short : (row s).balance < r.tx.fee → 0 < (row s).balance := by
    intro low
    have bad : ¬ (r.tx.fee > cap ∨ r.tx.fee < 0) := by omega
    have nz : r.tx.fee ≠ 0 := by omega
    unfold row at *
    simp [TicketCreate.checkFee,CommonStages.checkFee,CommonStages.spendable,
      CommonStages.paymentFunds,bad,nz,low] at nonneg
    split at nonneg <;> omega
  rw [committed ok hb,TicketCreate.shortfall]
  unfold row at *
  omega


theorem loss_cap_iff (hb : 0 ≤ (row s).balance) (upper : (row s).balance ≤ cap) :
    charged s c r = cap ↔ (route s c r).committed = true ∧ r.tx.fee = cap ∧
      (row s).balance = cap := by
  rw [charge_formula s c r hb]
  split
  · rename_i ok
    have := requested ok
    simp only [ok,true_and]
    omega
  · simp_all [cap]

theorem reserve_floor (h : route s c r = .full) (hb : 0 ≤ (row s).balance) :
    max 0 (TicketCreate.required s c r - r.tx.fee) ≤ (row (run s c r)).balance := by
  obtain ⟨fee,_,_,reserve,_⟩ :=
    (TicketCreate.local_iff ..).mp ((TicketCreate.route_full ..).mp h).2.2.1
  have paid := ((TicketCreate.fee_iff hb).mp fee).2.2
  have eq := full h
  unfold row at *
  omega

theorem core (s : State) (c : Context) (r : Request) :
    let y := row (run s c r)
    y.address = (row s).address ∧ y.flags = (row s).flags ∧
    y.previousLedger = (row s).previousLedger ∧ y.previousID = (row s).previousID := by
  cases h : (route s c r).committed
  · simp [run,TicketCreate.finish,h]
  · rw [TicketCreate.committed_post h]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem balances_elsewhere (s : State) (c : Context) (r : Request) (k : Nat) :
    ((run s c r).others k).map (fun a => a.row.balance) =
      (s.others k).map (fun a => a.row.balance) := by
  cases h : (route s c r).committed
  · simp [run,TicketCreate.finish,h]
  · rw [TicketCreate.committed_post h]
    cases h' : s.others k with
    | none => simp [TicketBook.post,h']
    | some a =>
      obtain ⟨b,hit,eq,_⟩ := TicketBook.others_framed s c.cosign r.tx
        (TicketCreate.minted s c r) c.pages ((route s c r).charge s r) k a h'
      rw [hit]
      exact congrArg some eq

theorem owner_move (n : Nat) (delta : Int) :
    KeyManagement.move n delta < 2^32 :=
  Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)

theorem release_width (a : AccountCreation.Account) (id who n : Nat) (byID : Option Nat)
    (ok : a.row.owners < 2^32) :
    (TicketBook.release a id who byID n).row.owners < 2^32 := by
  rw [(TicketBook.release_counters a id who n byID).1]
  split
  · exact owner_move ..
  · exact ok

theorem available_width (s : State) (cosign : Bool) (p : Authorization.Proxy)
    (ok : (row s).owners < 2^32) :
    (TicketBook.available s cosign p).row.owners < 2^32 := by
  cases p with
  | seq _ => exact ok
  | ticket k =>
    simp only [TicketBook.available,TicketBook.freed]
    split
    · apply release_width
      exact ok
    · apply release_width
      apply release_width
      exact ok

theorem valid_after (hs : RootCodec.Valid (row s)) (c : Context) (r : Request) :
    RootCodec.Valid (row (run s c r)) := by
  cases ok : (route s c r).committed with
  | false => simpa [run,TicketCreate.finish,ok] using hs
  | true =>
    have h := bounds s c r hs.balance.1
    have bal : 0 ≤ (row (run s c r)).balance ∧ (row (run s c r)).balance ≤ cap := by
      rw [balance]
      have upper := hs.balance.2
      unfold cap
      omega
    refine ⟨?_,?_,?_,?_,bal,?_⟩
    all_goals rw [TicketCreate.committed_post ok]
    · exact hs.address
    · exact hs.flags
    · exact Nat.mod_lt _ (by decide)
    · simp only [row,TicketBook.post]
      split
      · exact available_width s c.cosign _ hs.owners
      · exact owner_move ..
    · exact hs.previousLedger

theorem decoded (hs : RootCodec.Valid (row s)) (c : Context) (r : Request) :
    let y := row (run s c r)
    RootCodec.decode (RootCodec.encode y) = some y ∧
      (RootCodec.project y).balance = (row s).balance - charged s c r :=
  ⟨RootCodec.decode_encode (valid_after hs c r),balance s c r⟩

theorem decoded_step {bs : SHAMap.Blob} {x : RootCodec.Row}
    (read : RootCodec.decode bs = some x) (c : Context) (r : Request) :
    let t := run (initial x) c r
    RootCodec.Valid (row t) ∧ (row t).balance = x.balance - charged (initial x) c r ∧
    (row t).address = x.address ∧ (row t).flags = x.flags := by
  have valid : RootCodec.Valid (row (initial x)) := (RootCodec.decode_iff.mp read).1
  have h := core (initial x) c r
  exact ⟨valid_after valid c r,balance (initial x) c r,h.1,h.2.1⟩



/-- Balance-only entry for the payer before and after the modeled operation. -/
def payer (s : State) := Accounting.Entry.account (row s).balance

def accountChange (s : State) (c : Context) (r : Request) :=
  Accounting.change (payer s) (payer (run s c r))

theorem change_eq (s : State) (c : Context) (r : Request) :
    accountChange s c r = Accounting.feeChange .ordinary (row s).balance (charged s c r) := by
  unfold accountChange payer
  rw [balance]
  rfl

/-- Native-value projection of added or deleted tickets and removed proposals.
    Directory writes and non-balance fields are outside this projection. -/
def added (s : State) (c : Context) (r : Request) := TicketCreate.minted s c r

def removed (s : State) (c : Context) (r : Request) :=
  let p := TicketBook.proxy r.tx
  TicketBook.taken p + (TicketBook.linked s c.cosign p).isSome.toNat

def objects (add drop : Nat) :=
  List.replicate add (Accounting.insertEntry .other) ++
  List.replicate drop (Accounting.erase .other .other)

def journal (s : State) (c : Context) (r : Request) :=
  if (route s c r).committed then
    accountChange s c r :: objects (added s c r) (removed s c r)
  else []

theorem object_checks (add drop : Nat) : Accounting.accepts (objects add drop) 0 0 = true := by
  have ins (n : Nat) : Accounting.accepts
      (List.replicate n (Accounting.insertEntry .other)) 0 0 = true := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [List.replicate_succ]
      exact Accounting.accepts_with_neutral (charges := [Accounting.insertEntry .other]) (by decide) ih
  have del (n : Nat) : Accounting.accepts
      (List.replicate n (Accounting.erase .other .other)) 0 0 = true := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [List.replicate_succ]
      exact Accounting.accepts_with_neutral (charges := [Accounting.erase .other .other]) (by decide) ih
  exact Accounting.accepts_with_neutral (ins add) (del drop)

theorem checked_cons {x : Accounting.Change} {fee auth : Int} (add drop : Nat)
    (pass : Accounting.accepts [x] fee auth = true) :
    Accounting.accepts (x :: objects add drop) fee auth = true :=
  Accounting.accepts_with_neutral pass (object_checks add drop)

theorem journal_iff (ok : (route s c r).committed = true)
    (hb : 0 ≤ (row s).balance) (upper : (row s).balance ≤ cap) :
    Accounting.accepts (journal s c r) (charged s c r) r.tx.fee = true ↔ charged s c r < cap := by
  constructor
  · intro pass
    exact ((Accounting.accepts_iff ..).mp pass).2.1
  intro small
  obtain ⟨low,funded,_,limit⟩ := bounds s c r hb
  rw [journal,if_pos ok,change_eq]
  apply checked_cons
  exact Accounting.fee_accounting (payer := .ordinary) upper low small funded (limit ok)

theorem limit_check (ok : (route s c r).committed = true)
    (hb : 0 ≤ (row s).balance) (upper : (row s).balance ≤ cap) :
    Accounting.accepts (journal s c r) (charged s c r) r.tx.fee = true ↔
      r.tx.fee < cap ∨ (row s).balance < cap := by
  rw [journal_iff ok hb upper,committed ok hb]
  omega

theorem zero_journal (no : (route s c r).committed = false) :
    journal s c r = [] ∧ run s c r = s := by
  simp [journal,no,run,TicketCreate.finish]

theorem proof_of_commit (ok : (route s c r).committed = true)
    (hb : 0 ≤ (row s).balance) (upper : (row s).balance ≤ cap)
    (small : r.tx.fee < cap ∨ (row s).balance < cap)
    (frame : List Accounting.Entry) (header : Int) :
    let effects := objects (added s c r) (removed s c r)
    Accounting.Commit
      ⟨payer s :: Accounting.oldEntries effects ++ frame,header⟩
      ⟨payer (run s c r) :: Accounting.newEntries effects ++ frame,header - charged s c r⟩
      (charged s c r) r.tx.fee := by
  apply Accounting.Commit.apply (journal s c r) frame
  · rw [journal,if_pos ok]
    exact List.Perm.refl _
  · rw [journal,if_pos ok]
    exact List.Perm.refl _
  · exact (limit_check ok hb upper).mpr small
  · rfl



abbrev Attempt := Context × Request

/-- Re-evaluate each next request on the preceding result, including exclusions. -/
def settle (s : State) : List Attempt → State × Int
  | [] => (s,0)
  | (c,r) :: xs =>
    let next := settle (run s c r) xs
    (next.1,charged s c r + next.2)

def offered (s : State) : List Attempt → Int
  | [] => 0
  | (c,r) :: xs =>
    (if (route s c r).committed then r.tx.fee else 0) + offered (run s c r) xs

theorem history_loss (s : State) (xs : List Attempt) :
    (row s).balance - (row (settle s xs).1).balance = (settle s xs).2 := by
  induction xs generalizing s with
  | nil => simp [settle]
  | cons op xs ih =>
    obtain ⟨c,r⟩ := op
    have step := loss s c r
    have rest := ih (run s c r)
    simp only [settle]
    omega

theorem history_bounds (hs : RootCodec.Valid (row s)) (xs : List Attempt) :
    RootCodec.Valid (row (settle s xs).1) ∧ 0 ≤ (settle s xs).2 ∧
    (settle s xs).2 ≤ (row s).balance ∧ (settle s xs).2 ≤ offered s xs := by
  induction xs generalizing s with
  | nil => simpa [settle,offered] using And.intro hs hs.balance.1
  | cons op xs ih =>
    obtain ⟨c,r⟩ := op
    obtain ⟨valid,lo,hi,limit⟩ := ih (valid_after hs c r)
    have eq := balance s c r
    obtain ⟨small,_,_,paid⟩ := bounds s c r hs.balance.1
    have cost : charged s c r ≤ (if (route s c r).committed then r.tx.fee else 0) := by
      split
      · exact paid ‹_›
      · rename_i no
        rw [charge_formula s c r hs.balance.1,if_neg no]
        exact Int.le_refl _
    simp only [settle,offered]
    exact ⟨valid,by omega,by omega,by omega⟩

theorem exhausted (hs : RootCodec.Valid (row s)) (zero : (row s).balance = 0)
    (xs : List Attempt) :
    (settle s xs).2 = 0 ∧ (row (settle s xs).1).balance = 0 := by
  have eq := history_loss s xs
  obtain ⟨_,lo,hi,_⟩ := history_bounds hs xs
  omega

theorem mixed :
    let c := TicketCreate.ctx
    let a := TicketCreate.openTwo
    let b := TicketCreate.spend
    let xs := [(c,a),({c with large := true},b),(c,b)]
    (settle TicketCreate.sample xs).2 = 20 ∧
      (row (settle TicketCreate.sample xs).1).balance = 1190 ∧
      TicketBook.ids (settle TicketCreate.sample xs).1 = [11] := by
  decide

theorem capped :
    let c := TicketCreate.ctx
    let s := TicketCreate.two
    let r := {TicketCreate.spend with tx := {TicketCreate.spend.tx with fee := 1300}}
    route s c r = .feeOnly 136 ∧ charged s c r = 1200 ∧ (row (run s c r)).balance = 0 := by
  decide

#print axioms loss
#print axioms shortfall_iff
#print axioms bounds
#print axioms valid_after
#print axioms limit_check
#print axioms proof_of_commit
#print axioms history_loss
#print axioms history_bounds


end XRPL.TicketFee
