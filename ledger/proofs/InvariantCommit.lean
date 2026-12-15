import InvariantView
import StatePush

/-! Select and forward the single final attempt of a closed-ledger invocation. -/
namespace XRPL.InvariantCommit
open InvariantView (Context Attempt Ready inspect changes finish commands)
open InvariantDispatch (Allowed Correct Scope)
open InvariantFallback (Entry Reset Config Candidate resetToFeeClaim checked
  firstPass run ResetSafe applied_iff certified)
open StateTable (Base Table Command domain)
open SHAMap (Key)

structure Retry where
  code : Int
  fee : Int
  view : Attempt

structure Plan where
  entry : Entry
  original : Attempt
  soft : Retry
  metadata : Retry
  firstLarge : Bool
  secondLarge : Bool
  dry : Bool

def reset (x : Context) (r : Retry) (claim : Int) : Reset :=
  ⟨r.code,r.fee,inspect x r.view claim r.fee⟩

def config (x : Context) (p : Plan) : Config :=
  ⟨inspect x p.original p.entry.code p.entry.fee,reset x p.soft 147,reset x p.metadata 145,
    p.firstLarge,p.secondLarge,false,p.dry⟩

def result (x : Context) (p : Plan) := run p.entry (config x p)

def selected (x : Context) (p : Plan) : Attempt :=
  if p.firstLarge then p.metadata.view
  else if InvariantDispatch.check .full p.entry.code (config x p).tests = 147 then p.soft.view
  else p.original

variable {x : Context} {p : Plan} {a : Candidate}

theorem reset_test {z : Reset} {code : Int} (legal : Allowed code)
    (pass : InvariantFallback.Certified (resetToFeeClaim code z)) :
    (resetToFeeClaim code z).code = code ∧ (resetToFeeClaim code z).fee = z.fee ∧
    (resetToFeeClaim code z).tests = z.tests ∧ Correct .protocolOnly z.tests := by
  obtain ⟨s,scope,_,good⟩ := pass
  by_cases eq : z.result = 0
  · simp [resetToFeeClaim,eq] at scope good
    subst s
    simp [resetToFeeClaim,eq,(InvariantDispatch.legal_iff legal).mpr good,good]
  simp [resetToFeeClaim,eq] at scope

theorem identity_of_pass (legal : Allowed p.entry.code) (safe : ResetSafe (config x p))
    (applied : result x p = .applied a) :
    a.tests = inspect x (selected x p) a.code a.fee := by
  have cert := certified legal safe applied
  obtain ⟨_,_,_,_,orig|size⟩ := applied_iff.mp applied
  · rw [orig.2] at cert ⊢
    have eq : p.firstLarge = false := orig.1
    unfold checked firstPass at cert ⊢
    simp only [selected,eq,Bool.false_eq_true,if_false]
    by_cases resetNow : InvariantDispatch.check .full p.entry.code (config x p).tests = 147
    · simp only [resetNow,if_true] at cert ⊢
      obtain ⟨cc,ff,pp,_⟩ := reset_test (.inr (by decide : (100:Int) ≤ 147)) cert
      rw [cc,ff,pp]
      rfl
    simp only [if_neg resetNow] at cert ⊢
    obtain ⟨s,scope,_,good⟩ := cert
    simp at scope
    subst s
    rw [(InvariantDispatch.legal_iff legal).mpr good]
    rfl
  · rw [size.2.2.2] at cert ⊢
    have eq : p.firstLarge = true := size.1
    obtain ⟨cc,ff,pp,_⟩ := reset_test (.inr (by decide : (100:Int) ≤ 145)) cert
    rw [selected,if_pos eq,cc,ff,pp]
    rfl

structure Posted (x : Context) (p : Plan) (a : Candidate) : Prop where
  legal : Allowed p.entry.code
  safe : ResetSafe (config x p)
  applied : result x p = .applied a
  ready : Ready x (selected x p) a.code a.fee

theorem selected_pass (h : Posted x p a) :
    ∃ s, a.scope = some s ∧ Correct s (inspect x (selected x p) a.code a.fee) := by
  obtain ⟨s,scope,_,ok⟩ := certified h.legal h.safe h.applied
  rw [identity_of_pass h.legal h.safe h.applied] at ok
  exact ⟨s,scope,ok⟩

def operations (x : Context) (p : Plan) (a : Candidate) := commands (selected x p) a.fee
def outgoing (x : Context) (p : Plan) (a : Candidate) := finish (selected x p) a.fee

theorem single_charge (h : Posted x p a) :
    InvariantFallback.Outcome.burn false (result x p) = a.fee ∧
    StateTable.run x.base (operations x p a) = some (outgoing x p a) ∧
    StateTable.burns (operations x p a) = a.fee ∧
    (outgoing x p a).destroyed = a.fee ∧
    Accounting.accepts (changes x (selected x p)) a.fee x.authorized = true := by
  obtain ⟨_,_,ok⟩ := selected_pass h
  exact ⟨by rw [h.applied]; rfl,InvariantView.finish_execution h.ready ok,
    InvariantView.single_burn h.ready ok,rfl,InvariantView.accepted h.ready ok⟩

def target (x : Context) (p : Plan) (a : Candidate) :=
  StateTable.result x.base (outgoing x p a)
def support (x : Context) (p : Plan) (a : Candidate) := StateTable.touched (operations x p a)

theorem no_unannounced (h : Posted x p a) {k : Key} (absent : k ∉ support x p a) :
    target x p a k = x.base k :=
  (StateTable.frame_outside (single_charge h).2.1 absent).2.1

theorem raw (h : Posted x p a) :
    let t := outgoing x p a
    let ks := StateTable.order (support x p a)
    ∃ u, StateTable.run x.base (StatePush.flush t ks) = some u ∧
      StateTable.result x.base u = target x p a ∧
      StateTable.Registered x.base u ∧ u.destroyed = a.fee := by
  have hit := (single_charge h).2.1
  have cover := StateTable.covers hit []
  rw [domain,List.append_nil] at cover
  exact StatePush.flush_initial (StateTable.run_valid hit) (StateTable.order_unique _) cover

theorem common_keys {ks : List Key} (incl : ∀ k ∈ support x p a, k ∈ ks) :
    domain (operations x p a) ks = StateTable.order ks := by
  refine StateJournal.strict_ext StateTable.rank _ _ (StateTable.ascending _) (StateTable.ascending _) ?_
  intro k
  rw [StateTable.mem_domain,StateTable.mem_order]
  exact ⟨fun h => h.elim (incl k) id,Or.inr⟩

theorem committed (h : Posted x p a) {ks : List Key} (incl : ∀ k ∈ support x p a, k ∈ ks)
    (hd : Int) :
    Accounting.Commit (StateJournal.state x.base (StateTable.order ks) hd)
      (StateJournal.state (target x p a) (StateTable.order ks) (hd-a.fee)) a.fee x.authorized := by
  obtain ⟨_,hit,_,_,ok⟩ := single_charge h
  apply StateJournal.committed (StateTable.run_valid hit)
  rw [← common_keys incl,StateJournal.same_visits hit ks []]
  unfold outgoing operations
  rw [InvariantView.same_journal]
  exact ok

/-- Rejected trials and dry runs have no committed table and no burn. -/
def didCommit : InvariantFallback.Outcome → Bool
  | .applied _ => true
  | _ => false

theorem excluded (h : didCommit (result x p) = false) :
    InvariantFallback.Outcome.burn false (result x p) = 0 := by
  cases eq : result x p <;> simp [eq,didCommit,InvariantFallback.Outcome.burn] at h ⊢

inductive History : Base → Base → List Key → Int → Int → Prop where
  | nil (b : Base) : History b b [] 0 0
  | skip {x p u ks f b}
      (h : didCommit (result x p) = false) (tail : History x.base u ks f b) :
      History x.base u ks ((result x p).burn false + f) b
  | cons {x p a u ks f b}
      (h : Posted x p a) (tail : History (target x p a) u ks f b) :
      History x.base u (support x p a ++ ks) ((result x p).burn false + f) (x.authorized+b)

variable {b u : Base} {ks : List Key} {fees auth : Int}

theorem outside (h : History b u ks fees auth) {k : Key} (absent : k ∉ ks) : u k = b k := by
  induction h with
  | nil => rfl
  | skip _ _ ih => exact ih absent
  | cons head _ ih =>
    simp only [List.mem_append,not_or] at absent
    exact (ih absent.2).trans (no_unannounced head absent.1)

theorem trace (h : History b u ks fees auth) (hd : Int) (roster : List Key)
    (cover : ∀ k ∈ ks, k ∈ roster) :
    Accounting.Trace (StateJournal.state b (StateTable.order roster) hd)
      (StateJournal.state u (StateTable.order roster) (hd-fees)) fees auth := by
  induction h generalizing hd with
  | nil => rw [Int.sub_zero]; exact .empty _
  | skip no _ ih =>
    rw [excluded no,Int.zero_add]
    exact ih hd cover
  | @cons x p a u ks f budget head _ ih =>
    rw [(single_charge head).1,← Int.sub_sub]
    exact .next (committed head (fun k m => cover k (List.mem_append_left _ m)) hd)
      (ih _ (fun k m => cover k (List.mem_append_right _ m)))

theorem reconciliation (h : History b u ks fees auth) (extra : List Key) :
    let keys := StateTable.order (ks ++ extra)
    0 ≤ fees ∧ fees ≤ auth ∧
    Accounting.total (StateJournal.snapshot u keys) + fees =
      Accounting.total (StateJournal.snapshot b keys) ∧
    (Accounting.accountsInRange (StateJournal.snapshot b keys) →
      Accounting.accountsInRange (StateJournal.snapshot u keys)) := by
  have t := trace h 0 (ks ++ extra) (fun k m => List.mem_append_left extra m)
  obtain ⟨f,a,sum,_,acct⟩ := Accounting.trace_accounting t
  exact ⟨f,a,sum,acct⟩

theorem header (h : History b u ks fees auth) (extra : List Key) (hd : Int)
    (initial : Accounting.total (StateJournal.snapshot b (StateTable.order (ks ++ extra))) ≤ hd)
    (supply : hd ≤ Accounting.cap)
    (last : 0 ≤ Accounting.total (StateJournal.snapshot u (StateTable.order (ks ++ extra)))) :
    0 ≤ hd-fees ∧ hd-fees ≤ hd ∧ Arithmetic.checkedSub hd fees = some (hd-fees) ∧
    hd - Accounting.total (StateJournal.snapshot b (StateTable.order (ks ++ extra))) =
      hd - fees - Accounting.total (StateJournal.snapshot u (StateTable.order (ks ++ extra))) := by
  obtain ⟨pos,_,eq,_⟩ := reconciliation h extra
  unfold Accounting.cap at supply
  have fit : Arithmetic.fits hd := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  rw [Arithmetic.checkedSub_exact fit]
  exact ⟨by omega,by omega,Arithmetic.expected_some.mpr ⟨by
    unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega,rfl⟩,by omega⟩

end XRPL.InvariantCommit
