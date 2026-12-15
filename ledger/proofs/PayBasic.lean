import PayGuards

/-! The first six predicates for any finite journal of ordinary root
    updates with a conserved net change, including zero fees. -/
namespace XRPL.PayBasic
open PayRows
open InvariantView (Context Attempt changes records)
open InvariantCleanup (Event typeOK removed)
open InvariantWords (fits)
open RootCodec (Row)
open Accounting (cap bounded balancesOK)

structure Priced (x : Context) (t : Attempt) (z : Roots) : Prop extends Ordinary x t z where
  prior : ∀ kc ∈ events x t, RootCodec.Valid (z.old kc.1)
  size : (changes x t).length < 2^32
  fee : 0 ≤ x.authorized ∧ x.authorized < cap
  net : Accounting.visit 0 (changes x t) = -x.authorized

variable {x : Context} {t : Attempt} {z : Roots}

theorem in_word {n : Int} (ok : 0 ≤ n ∧ n ≤ cap) : fits n := by
  unfold fits; unfold cap at ok; omega

theorem auth (h : Priced x t z) : fits x.authorized :=
  in_word ⟨h.fee.1,Int.le_of_lt h.fee.2⟩

theorem within {a b : Row} (ha : RootCodec.Valid a) (hb : RootCodec.Valid b) :
    bounded (change a b) ∧ balancesOK (change a b) = true ∧ GuardBounds.Observed (change a b) := by
  have va := ha.balance
  have vb := hb.balance
  refine ⟨?_,?_,?_⟩
  · simp [bounded,change,Accounting.debit,Accounting.credit,Accounting.held,cap]; omega
  · simp [balancesOK,change,Accounting.accountOK,cap,va.1,va.2,vb.1,vb.2]
  exact ⟨fun _ e => by cases e; exact in_word va,in_word vb⟩

theorem valid (h : Priced x t z) :
    ∀ c ∈ changes x t, bounded c ∧ balancesOK c = true ∧ GuardBounds.Observed c := by
  rw [changes,← StateTable.event_changes]
  intro c m
  obtain ⟨kc,hit,rfl⟩ := List.mem_map.mp m
  rw [h.edits kc hit]
  exact within (h.prior kc hit) (h.bounded kc hit)

theorem cash (h : Priced x t z) :
    InvariantFold.verdict (changes x t) x.authorized x.authorized = true := by
  have bound : InvariantFold.Fields (changes x t) :=
    ⟨by have := h.size; omega,fun c mem => (valid h c mem).1⟩
  apply (InvariantFold.verdict_iff bound (auth h) (auth h)).mpr
  rw [h.net]
  exact ⟨⟨h.fee.1,h.fee.2,Int.le_refl _⟩,by have := h.fee; omega,
    List.all_eq_true.mpr (fun c m => (valid h c m).2.1)⟩

theorem types (h : Ordinary x t z) :
    (records x t).all typeOK = true ∧ (records x t).filter removed = [] := by
  constructor
  · apply List.all_eq_true.mpr
    intro v mem
    obtain ⟨a,b,rfl⟩ := PayGuards.entry h mem
    rfl
  apply List.filter_eq_nil_iff.mpr
  intro v mem
  obtain ⟨a,b,rfl⟩ := PayGuards.entry h mem
  intro h; contradiction

theorem basic (h : Priced x t z) (rc : Int) : ProtocolIff.Six x t rc x.authorized := by
  have cashOK := cash h
  simp only [InvariantFold.verdict,Bool.and_eq_true] at cashOK
  obtain ⟨a,b⟩ := types h.toOrdinary
  refine ⟨cashOK.1.1,?_,?_,a,cashOK.2,cashOK.1.2⟩
  · rw [InvariantCleanup.deleteCheck,InvariantCleanup.counted,InvariantCleanup.count,b,h.tx]
    simp [InvariantCleanup.deletionOK,InvariantCleanup.must,InvariantCleanup.may]
  simp [InvariantCleanup.cleanup,b]

theorem ready (h : Priced x t z) (go : StateTable.run x.base t.ops = some t.table)
    (fresh : t.table.destroyed = 0) (rc : Int) : InvariantView.Ready x t rc x.authorized := by
  refine ⟨go,fresh,h.size,fun c m => (valid h c m).1,auth h,auth h,?_⟩
  simp [h.tx,InvariantCleanup.sweep,InvariantCleanup.must,InvariantCleanup.may]

theorem width (h : Ordinary x t z) {height : Nat} (bound : height < 2^32)
    (o : GuardView.Observations) : GuardMachine.Width x height o t := by
  have align := GuardView.aligned x t o
  refine ⟨bound,?_,?_⟩
  · intro e m
    obtain ⟨a,b,w⟩ := PayGuards.rooted h align.1 e m
    simp [GuardCreation.Width,InvariantCreation.created,w,PayGuards.root,change,
      InvariantCleanup.target,InvariantCleanup.tag]
  intro e m
  obtain ⟨a,b,w⟩ := PayGuards.rooted h align.2.1 e m
  simp [GuardEscrow.Width,w,PayGuards.root,change,InvariantCleanup.source,
    InvariantCleanup.target,InvariantCleanup.tag]

end XRPL.PayBasic
