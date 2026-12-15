import PayInput

/-! Journal construction, sorted callbacks and initial/terminal validity
    for both kinds of state table used in a direct XRP Payment. -/
namespace XRPL.PayStage
open PayInput (Case Ready context)
open GuardRoute (Stage)
open ProtocolExact (Journal attempt)
open PayRows (Roots events lookup change)
open RootEffects (send credit debit)
open PayBasic (Priced)
open PayGuards (Sequences Enabled)
open InvariantView (changes)
open SHAMap (Key)
open TreeUpdate (sameKey sameKey_iff)
open RootCodec (Row)

def select (c : Case) (u v : Row) (k : Key) := if sameKey k c.src then u else v

def images (c : Case) : PayChecks.Images := fun s =>
  ⟨select c c.a c.b,match s with
   | .original => select c (send c.a c.p) (credit c.b c.p)
   | _ => select c (debit c.a c.p c.p.fee) c.b⟩

def ops (c : Case) : Stage → List StateTable.Command
  | .original => PayOps.pay c.src c.dst c.a.balance c.b.balance c.p.amount c.p.fee
  | _ => PayOps.reset c.src c.a.balance c.p.fee

def table (c : Case) : Stage → StateTable.Table
  | .original => PayOps.payTable c.src c.dst c.a.balance c.b.balance c.p.amount c.p.fee
  | _ => PayOps.resetTable c.src c.a.balance c.p.fee

def journal (c : Case) (s : Stage) : Journal :=
  ⟨ops c s,table c s,fun k => lookup ((images c s).new k)⟩

def trial (c : Case) (s : Stage) := attempt (journal c s)

def trace (c : Case) : Stage → List (Key × Accounting.Change)
  | .original => PayOps.payEvents c.src c.dst c.a.balance c.b.balance c.p.amount c.p.fee
  | _ => PayOps.resetEvents c.src c.a.balance c.p.fee

def source (c : Case) : Stage → Key × Accounting.Change
  | .original => (c.src,change c.a (send c.a c.p))
  | _ => (c.src,change c.a (debit c.a c.p c.p.fee))

def destination (c : Case) := (c.dst,change c.b (credit c.b c.p))

variable {c : Case} {s : Stage}

theorem run (h : Ready c) (s : Stage) : StateTable.run c.base (ops c s) = some (table c s) := by
  cases s with
  | original => exact PayOps.pay_run h.source h.dest h.distinct
  | _ => exact PayOps.reset_run h.source

theorem fresh (c : Case) (s : Stage) : (table c s).destroyed = 0 := by cases s <;> rfl

theorem visited (h : Ready c) (s : Stage) :
    events (context c) (trial c s) = trace c s := by
  cases s with
  | original => exact PayOps.pay_events h.source h.dest h.distinct
  | _ => exact PayOps.reset_events h.source

theorem ordered (h : Ready c) (kc : Key × Accounting.Change) :
    kc ∈ events (context c) (trial c s) ↔ kc = source c s ∨ s = .original ∧ kc = destination c := by
  rw [visited h]
  cases s with
  | original =>
    simp only [trace,PayOps.payEvents,PayOps.ordered,source,destination,change,send,debit,credit,
      PayOps.change,true_and]
    split <;> simp [or_comm]
  | _ => simp [trace,PayOps.resetEvents,PayOps.change,source,change,debit,(PayInput.funded h).2]

theorem count (h : Ready c) (s : Stage) :
    (changes (context c) (trial c s)).length = if s = .original then 2 else 1 := by
  have e : (events (context c) (trial c s)).map Prod.snd = changes (context c) (trial c s) :=
    StateTable.event_changes ..
  rw [← e,List.length_map,visited h]
  cases s with
  | original => exact PayOps.pay_size ..
  | _ => rfl

theorem net (h : Ready c) (s : Stage) :
    Accounting.visit 0 (changes (context c) (trial c s)) = -c.p.fee := by
  cases s with
  | original => exact PayCommit.pay_net h.source h.dest h.distinct
  | _ => exact (PayCommit.reset_net (fee := c.p.fee) h.source).trans (congrArg Neg.neg (PayInput.funded h).2)

theorem self (c : Case) (u v : Row) : select c u v c.src = u := by simp [select,sameKey_iff]

theorem other (h : Ready c) (u v : Row) : select c u v c.dst = v := by
  simp [select,sameKey_iff,Ne.symm h.distinct]

theorem origin (c : Case) (s : Stage) : (source c s).1 = c.src ∧
    (source c s).2 = change ((images c s).old c.src) ((images c s).new c.src) := by
  cases s <;> simp [source,images,self]

theorem snapshots (h : Ready c) (s : Stage) (kc : Key × Accounting.Change)
    (mem : kc ∈ events (context c) (trial c s)) :
    kc.2 = change ((images c s).old kc.1) ((images c s).new kc.1) ∧
    RootCodec.Valid ((images c s).old kc.1) ∧ RootCodec.Valid ((images c s).new kc.1) := by
  obtain ⟨sendOK,creditOK,debitOK⟩ := PayInput.writes h
  rcases (ordered h kc).mp mem with rfl | ⟨rfl,rfl⟩
  · rw [(origin c s).1,(origin c s).2]
    cases s <;> simp [images,self,h.oldA,sendOK,debitOK]
  simp [images,destination,other h,h.oldB,creditOK]

theorem priced (h : Ready c) (s : Stage) :
    Priced (context c) (trial c s) (images c s) := by
  exact ⟨⟨rfl,fun kc m => (snapshots h s kc m).1,fun _ => rfl,
      fun kc m => (snapshots h s kc m).2.2⟩,
    fun kc m => (snapshots h s kc m).2.1,by rw [count h]; split <;> decide,
    PayInput.fee h,net h s⟩

theorem sequence (h : Ready c) (s : Stage) :
    Sequences (context c) (trial c s) (images c s) ↔
      (s = .original → Enabled (context c) → c.b.sequence ≠ 0) := by
  constructor
  · intro ok eq enabled
    subst s
    have nz := ok enabled (destination c) ((ordered h _).mpr (.inr ⟨rfl,rfl⟩))
    simpa [images,destination,other h,credit] using nz
  intro ok enabled kc m
  rcases (ordered h kc).mp m with rfl | ⟨rfl,rfl⟩
  · rw [(origin c s).1]
    cases s <;> simp [images,self,send,debit]
  simpa [images,destination,other h,credit] using ok rfl enabled

end XRPL.PayStage
