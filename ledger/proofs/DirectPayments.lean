import Authorization
import Accounting
import Ordering

/- One sender with a fixed signer list and one distinct existing recipient.
   Input contains only direct native payments. This is a projection of the
   successfully applied subsequence. None means outside this submodel. -/
namespace XRPL.DirectPayments
open XRPL.Authorization XRPL.Ordering

structure Policy where
  sender : BitVec 160
  quorum : BitVec 32
  roots : Roots
  entries : List Entry

structure Data where
  signatures : List Signer
  amount : Int
  fee : Int
  reserve : Int
  ticketAllowed : Bool

abbrev Payment := Tx Data

structure State where
  src : Int
  dst : Int
  header : Int
  counter : Counter

def ledger (frame : List Accounting.Entry) (s : State) : Accounting.State :=
  ⟨.account s.src :: .account s.dst :: frame,s.header⟩

def sequence (t : Payment) := if t.ticket then 0 else t.value.toNat
def ticketID (t : Payment) := if t.ticket then some t.value.toNat else none
def token (t : Payment) := decode (sequence t) (ticketID t)

theorem token_matches (t : Payment) : (token t).number = t.value.toNat := by
  cases ht : t.ticket <;> simp [token, sequence, ticketID, decode, ht, Proxy.number]

def authorized (p : Policy) (t : Payment) : Prop :=
  t.account = p.sender ∧ Ordered t.data.signatures ∧
  (∀ signer ∈ t.data.signatures, signer.id ≠ p.sender.toNat ∧ signer.verified = true ∧
    Valid p.roots p.entries signer) ∧ p.quorum.toNat ≤ total p.entries t.data.signatures

def gate (p : Policy) (s : State) (t : Payment) : Bool :=
  (t.account == p.sender) &&
  approve32 p.sender.toNat p.quorum p.roots p.entries t.data.signatures &&
  check s.counter t.data.ticketAllowed (sequence t) (ticketID t) &&
  decide (first s.counter (token t) + 0 < 2^32) &&
  decide (t.data.amount + max t.data.reserve t.data.fee ≤ s.src ∧
    0 < t.data.amount ∧ 0 ≤ t.data.fee ∧ 0 ≤ s.dst ∧ s.src + s.dst ≤ Accounting.cap)

def update (s : State) (t : Payment) : State :=
  ⟨s.src - t.data.fee - t.data.amount,s.dst + t.data.amount,s.header - t.data.fee,
    advance32 s.counter (token t) 0⟩

def execute (p : Policy) (s : State) : List Payment → Option State
  | [] => some s
  | t::ts => if gate p s t then execute p (update s t) ts else none

def fees (ts : List Payment) := (ts.map (fun t => t.data.fee)).sum
def paid (ts : List Payment) := (ts.map (fun t => t.data.amount)).sum
def used (ts : List Payment) := ts.map (fun t => t.value.toNat)

/-- Decompose an executable run into independently checked projections.
    The frame is arbitrary and remains unchanged. -/
theorem project {p : Policy} {s u : State} {ts : List Payment}
    (sorted : Sorted p.entries) (ok : execute p s ts = some u)
    (frame : List Accounting.Entry) :
    Authorization.Trace s.counter (used ts) u.counter ∧
    Accounting.Trace (ledger frame s) (ledger frame u) (fees ts) (fees ts) ∧
    (∀ t ∈ ts, authorized p t) ∧
    u.dst = s.dst + paid ts ∧ u.src + paid ts + fees ts = s.src := by
  induction ts generalizing s with
  | nil =>
    simp only [execute,Option.some.injEq] at ok
    subst u
    exact ⟨.done _, .empty _, by simp, by simp [paid], by simp [paid,fees]⟩
  | cons t ts ih =>
    rw [execute] at ok
    split at ok
    · rename_i hg
      obtain ⟨ids,books,auth,credit,debit⟩ := ih ok
      simp only [gate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hg
      obtain ⟨⟨⟨⟨owner,sign⟩,seq⟩,fits⟩,bal,pos,fee,dst,cap⟩ := hg
      obtain ⟨_,_,order,verified,valid,quorum⟩ :=
        (approve32_iff _ _ _ _ _ sorted).mp sign
      refine ⟨?_,?_,List.forall_mem_cons.mpr ⟨?_,auth⟩,?_,?_⟩
      · change Authorization.Trace _ (t.value.toNat :: used ts) _
        rw [← token_matches]
        exact .commit (count:=0) seq fits ids
      · simp only [fees,List.map_cons,List.sum_cons]
        exact Accounting.Trace.next (Accounting.direct_commit frame s.header bal pos fee dst cap) books
      · exact ⟨owner,order,fun x hx =>
          ⟨(verified x hx).1,(verified x hx).2.2,valid x hx⟩,quorum⟩
      · simp only [update,paid,List.map_cons,List.sum_cons] at credit ⊢
        omega
      · simp only [update,paid,fees,List.map_cons,List.sum_cons] at debit ⊢
        omega
    · contradiction

theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons,ih]
  | swap a b zs => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Arrival order, multisignature checks, fee burn, the replay guard and
    balances are linked in one conditional result over arbitrary finite lists. -/
theorem successful_payments {p : Policy} {s u : State} {xs ys : List Payment}
    {salt : BitVec 256} (sorted : Sorted p.entries) (initial : WellFormed s.counter)
    (distinct : (xs.map Tx.txid).Nodup) (same : xs.Perm ys)
    (ok : execute p s (canon salt xs) = some u) (frame : List Accounting.Entry) :
    execute p s (canon salt ys) = some u ∧
    (used xs).Nodup ∧ (∀ k ∈ used xs, Spent u.counter k) ∧
    (∀ t ∈ xs, authorized p t) ∧
    0 ≤ fees xs ∧ u.header + fees xs = s.header ∧
    Accounting.total (ledger frame u).entries + fees xs =
      Accounting.total (ledger frame s).entries ∧
    u.dst = s.dst + paid xs ∧ u.src + paid xs + fees xs = s.src := by
  have perm := canon_perm salt xs
  have idPerm : (used (canon salt xs)).Perm (used xs) := perm.map _
  have feeEq : fees (canon salt xs) = fees xs := sum_perm (perm.map (fun t => t.data.fee))
  have paidEq : paid (canon salt xs) = paid xs := sum_perm (perm.map (fun t => t.data.amount))
  obtain ⟨ids,books,auth,credit,debit⟩ := project sorted ok frame
  obtain ⟨nodup,_,spent⟩ := trace_no_replay ids initial
  obtain ⟨pos,_,supply,burn,_⟩ := Accounting.trace_accounting books
  rw [feeEq] at burn pos supply debit
  rw [paidEq] at credit debit
  rw [← canon_invariant (distinct_ids_suffice salt xs distinct) same]
  exact ⟨ok,idPerm.nodup_iff.mp nodup,fun k hk => spent k (idPerm.mem_iff.mpr hk),
    fun t ht => auth t (perm.mem_iff.mpr ht),pos,burn,supply,credit,debit⟩

def testPolicy : Policy := ⟨100, 3, fun _ => none, [⟨1,1⟩,⟨2,2⟩]⟩
def start : State := ⟨10000000,2000000,12000000,⟨9,fun k => k == 7⟩⟩
def payment (ticket : Bool) (n : BitVec 32) (id : BitVec 256) : Payment :=
  ⟨100,ticket,n,id,⟨[⟨1,1,true⟩,⟨2,2,true⟩],1000000,30,2000000,true⟩⟩

/-- Ticket arrives before sequence. Both payments succeed in canonical order. -/
example :
    (execute testPolicy start (canon 0 [payment true 7 1,payment false 9 2])).map
      (fun u => (u.src,u.dst,u.header,u.counter.next,u.counter.live 7)) =
      some (7999940,4000000,11999940,10,false) := by
  have dist := distinct_ids_suffice 0 [payment true 7 1,payment false 9 2] (by decide)
  rw [canon_invariant dist (List.Perm.swap _ _ [])]
  unfold canon
  rw [List.mergeSort_of_sorted (by simp; decide)]
  decide

example : (execute testPolicy start [payment true 7 1,payment true 7 2]).isSome = false := by decide

#print axioms successful_payments
#print axioms project
end XRPL.DirectPayments
