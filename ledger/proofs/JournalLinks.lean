import EntryHistory
import LoanHistory

/-! Identify all supplied finalizer arguments explicitly. Lift per-entry
    loan and public-token consequences through the committed view. -/
namespace XRPL.JournalLinks
open JournalChecks
open InvariantView (Context Attempt)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)
open InvariantCommit (Posted target)
open InvariantDispatch (Check protocol)
open GuardRoute (Stage applyAt)
open EntryHistory (Image visit after kind)
open SHAMap (Key)

def supplied : List Check :=
  [.ValidMPTIssuance,.ValidAMM,.ValidLoanBroker,.ValidVault,.ValidConfidentialMPToken]

def computed := protocol.filter fun k => !supplied.contains k

theorem inventory : computed.length = 28 ∧ computed.Nodup ∧
    supplied.length = 5 ∧ supplied.Nodup := by decide

theorem partition (k : Check) : k ∈ computed ↔ k ≠ .transaction ∧ k ∉ supplied := by
  cases k <;> decide

def answer (x : Context) (d : Data) (s : Stage) (t : Attempt) (rc fee : Int) :=
  InvariantView.finalize x (applyAt (overlay x d) s t rc) rc fee

theorem outside (x : Context) (d : Data) (s : Stage) (t : Attempt) (rc fee : Int)
    (k : Check) (outside : k ∉ computed) :
    answer x d s t rc fee k = t.remaining.finalize k := by
  cases k <;> first | rfl | exact (outside (by decide)).elim

theorem override (x : Context) (d : Data) (s : Stage) (t : Attempt) (rc fee : Int)
    (f : Check → Option Bool) (k : Check) (inside : k ∈ computed) :
    answer x d s {t with remaining := {t.remaining with finalize := f}} rc fee k =
      answer x d s t rc fee k := by
  cases k <;> first | rfl | exact ((by decide : ¬_ ∈ computed) inside).elim

theorem footprint (x : Context) (d : Data) (s : Stage) (t : Attempt) (rc fee : Int)
    (f : Check → Option Bool) :
    answer x d s {t with remaining := {t.remaining with finalize := f}} rc fee =
      answer x d s t rc fee ↔
      ∀ k, k = .transaction ∨ k ∈ supplied → f k = t.remaining.finalize k := by
  constructor
  · intro eq k h
    have out : k ∉ computed := fun m => h.elim (partition k |>.mp m).1 (partition k |>.mp m).2
    have same := congrFun eq k
    rw [outside _ _ _ _ _ _ k out,outside _ _ _ _ _ _ k out] at same
    exact same
  intro agree
  funext k
  by_cases hit : k ∈ computed
  · exact override x d s t rc fee f k hit
  rw [outside _ _ _ _ _ _ k hit,outside _ _ _ _ _ _ k hit]
  apply agree
  by_cases tx : k = .transaction
  · exact .inl tx
  exact .inr (Classical.byContradiction fun h => hit ((partition k).mpr ⟨tx,h⟩))

variable {x : Context} {d : Data} {i : InputViews} {a : Candidate}
  {v : Image} {c : Accounting.Change} {k : Key}

theorem loan (h : Posted x (model x d i) a)
    (reads : EntryHistory.Agrees x d i v) (hit : visit x (view x d i) k = some c)
    (old : (x.base k).isSome = true) (live : (target x (model x d i) a k).isSome = true)
    (tag : kind (view x d i) k c = 137) :
    LoanHistory.Edit x.rules k (v k) (after x d i v k) x.tx a.code := by
  have keep := EntryHistory.nondeleted h hit live
  have present : c.before.isSome = true := by rw [(EntryHistory.active h hit).1]; exact old
  let o := obs x d i
  let t := view x d i
  let y : InvariantLoan.Row := (k,⟨c,t.lookups k⟩,o.fields k,o.debt k)
  have mem : y ∈ loans x t o := projections h hit (fun j => (o.fields j,o.debt j))
  have fixed : FieldPolicy.check x.rules ((loans x t o).map InvariantLoan.shared) = true := by
    rw [same_entries]; exact (accepted h).stable
  refine ⟨y,⟨⟨keep,tag⟩,loans x t o,mem,(accepted h).loan,fixed⟩,present,rfl,
    reads k c hit keep present,?_⟩
  simp only [after,hit,keep,Bool.false_eq_true,if_false]
  rfl

theorem default_change (h : Posted x (model x d i) a)
    (reads : EntryHistory.Agrees x d i v) (hit : visit x (view x d i) k = some c)
    (old : (x.base k).isSome = true) (live : (target x (model x d i) a k).isSome = true)
    (tag : kind (view x d i) k c = 137)
    (on : FieldPolicy.active x.rules = true) (modern : FieldPolicy.v11 x.rules = true)
    (changed : FieldPolicy.defaulted (v k) ≠ FieldPolicy.defaulted (after x d i v k)) :
    x.tx = 82 ∧ FieldPolicy.defaulted (v k) = false ∧
      FieldPolicy.defaulted (after x d i v k) = true := by
  have edit := loan h reads hit old live tag
  have sticky := ((LoanHistory.frozen on edit).2 rfl modern).2
  refine ⟨LoanHistory.default_actor modern edit changed,?_⟩
  cases s : FieldPolicy.defaulted (v k) <;>
    cases e : FieldPolicy.defaulted (after x d i v k) <;> simp_all only [ne_eq,not_true_eq_false,
      Bool.false_eq_true,not_false_eq_true,true_and,imp_self]

theorem failed_token (h : Posted x (model x d i) a)
    (failed : a.code ≠ 0) (tx : x.tx ≠ 31) (ordinary : x.tx ∉ InvariantMPTBalance.confidential)
    (fix : Activation.Active x.rules AmendmentTable.fixCleanup3_4_0.id)
    (j : MPTIndex.Issue) (b : FreezeLines.ID)
    (width : (MPTIndex.accounts (holders x (view x d i) (obs x d i) a.code).rows j).length < 65536)
    (member : b ∈ MPTIndex.accounts (holders x (view x d i) (obs x d i) a.code).rows j) :
    let t := view x d i
    let o := obs x d i
    let ctx := holders x t o a.code
    let xs := InvariantMPTBalance.items (balances x t o)
    InvariantMPTBalance.net j xs = 0 ∧
    InvariantMPTBalance.read j true xs = InvariantMPTBalance.read j false xs ∧
    MPTTransfer.moved ctx j b = false := by
  have good := (meaning h).balances ⟨ordinary,.inl fix⟩
  obtain ⟨eq,n⟩ := good.2 j
  rw [n failed,Int.add_zero] at eq
  exact ⟨n failed,eq,MPTTransfer.no_movement (accepted h).token tx
    (Activation.enabled_iff.mpr fix) failed width member⟩

end XRPL.JournalLinks
