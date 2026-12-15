import OfferCancel

/-! Stateful interpretation of the ordered removals in offerDelete.
    The staging view and the caller's choice to keep it are separate. -/
namespace XRPL.OfferDetach
open OfferCancel

abbrev Remove (α : Type) := α → Ref → Nat → α × Bool

structure Trace (α : Type) where
  staged : α
  bits : List Bool

variable {α : Type}

def trace (rm : Remove α) (s : α) (index : Nat) : List Ref → Trace α
  | [] => ⟨s,[]⟩
  | p::ps =>
    let next := rm s p index
    if next.2 then
      let later := trace rm next.1 index ps
      ⟨later.staged,true :: later.bits⟩
    else ⟨next.1,[false]⟩

def trial (rm : Remove α) (s : α) (r : Row) := trace rm s r.index (refs r)

def result (rm : Remove α) (s : α) (r : Row) := offerDelete (some r) (trial rm s r).bits

def commit (keep : Bool) (s : α) (t : Trace α) := if keep then t.staged else s

def clean (rm : Remove α) (s : α) (r : Row) (keep : Bool) :=
  keep = true → (result rm s r).code = 0

/-- Independent specification. Each successful call supplies the state of
    the next call. A false return stops the sequence. -/
def run (rm : Remove α) (s : α) (index : Nat) : List Ref → Option α
  | [] => some s
  | p::ps =>
    if (rm s p index).2 then run rm (rm s p index).1 index ps else none

variable {rm : Remove α} {s u : α} {index : Nat} {ps : List Ref} {r : Row} {keep : Bool}

theorem trace_cons (p : Ref) (h : (rm s p index).2 = true) :
    trace rm s index (p::ps) =
    let later := trace rm (rm s p index).1 index ps
    ⟨later.staged,true :: later.bits⟩ := by simp [trace,h]

theorem trace_stop (p : Ref) (h : (rm s p index).2 = false) :
    trace rm s index (p::ps) = ⟨(rm s p index).1,[false]⟩ := by simp [trace,h]

theorem run_cons {p : Ref} : run rm s index (p::ps) = some u ↔
    (rm s p index).2 = true ∧ run rm (rm s p index).1 index ps = some u := by
  cases h : (rm s p index).2 <;> simp [run,h]

theorem run_append {a b : List Ref} :
    run rm s index (a ++ b) = (run rm s index a).bind (fun mid => run rm mid index b) := by
  induction a generalizing s with
  | nil => rfl
  | cons p ps ih =>
    cases h : (rm s p index).2 <;> simp [run,h,ih]

theorem run_iff : run rm s index ps = some u ↔
    Ready ps (trace rm s index ps).bits ∧ (trace rm s index ps).staged = u := by
  induction ps generalizing s with
  | nil => simp [trace,run,Ready]
  | cons p ps ih =>
    rw [run_cons]
    cases h : (rm s p index).2 <;> simp [trace,h,Ready,List.replicate_succ,ih]

theorem success (ok : run rm s index ps = some u) :
    trace rm s index ps = ⟨u,List.replicate ps.length true⟩ := by
  induction ps generalizing s with
  | nil =>
    have eq := Option.some.inj ok
    exact congrArg (fun a => Trace.mk a []) eq
  | cons p ps ih =>
    obtain ⟨yes,pass⟩ := run_cons.mp ok
    simp [trace,yes,ih pass,List.replicate_succ]

theorem stopped (no : run rm s index ps = none) :
    ∃ pre p post mid, ps = pre ++ p::post ∧ run rm s index pre = some mid ∧
      (rm mid p index).2 = false ∧
      trace rm s index ps = ⟨(rm mid p index).1,List.replicate pre.length true ++ [false]⟩ := by
  induction ps generalizing s with
  | nil => contradiction
  | cons p ps ih =>
    cases h : (rm s p index).2 with
    | false => exact ⟨[],p,ps,s,rfl,rfl,h,trace_stop p h⟩
    | true =>
      have later : run rm (rm s p index).1 index ps = none := by simpa [run,h] using no
      obtain ⟨pre,b,post,mid,split,steps,fail,done⟩ := ih later
      exact ⟨p::pre,b,post,mid,by simp [split],run_cons.mpr ⟨h,steps⟩,fail,
        by simp [trace,h,done,List.replicate_succ]⟩

theorem result_iff : (result rm s r).code = 0 ↔
    run rm s r.index (refs r) = some (trial rm s r).staged := by
  rw [result,delete_some,run_iff,trial,and_iff_left rfl]

theorem result_success (pass : run rm s r.index (refs r) = some u) :
    result rm s r = ⟨0,none,refs r,-1⟩ ∧ (trial rm s r).staged = u :=
  ⟨removed (run_iff.mp pass).1,(run_iff.mp pass).2⟩

theorem result_stop (no : run rm s r.index (refs r) = none) :
    ∃ pre p post mid, refs r = pre ++ p::post ∧ run rm s r.index pre = some mid ∧
      (rm mid p r.index).2 = false ∧ (trial rm s r).staged = (rm mid p r.index).1 ∧
      result rm s r = ⟨-195,some r,pre ++ [p],0⟩ := by
  obtain ⟨pre,p,post,mid,h,ok,bad,steps⟩ := stopped no
  refine ⟨pre,p,post,mid,h,ok,bad,by rw [trial,steps],?_⟩
  have stop := failed_at (prior := pre) (p := p) (rest := post) (tail := [false]) (by decide)
  rw [result,trial,steps,offerDelete]
  simp only [h,stop,Bool.false_eq_true,if_false]

theorem no_keep (policy : clean rm s r keep) (err : (result rm s r).code ≠ 0) :
    commit keep s (trial rm s r) = s := if_neg (mt policy err)

theorem retained (policy : clean rm s r keep) (saved : keep = true) :
    run rm s r.index (refs r) = some (commit keep s (trial rm s r)) ∧
    result rm s r = ⟨0,none,refs r,-1⟩ := by
  have ok := result_iff.mp (policy saved)
  exact ⟨by simpa [commit,saved] using ok,(result_success ok).1⟩

theorem changed (policy : clean rm s r keep) (change : commit keep s (trial rm s r) ≠ s) :
    run rm s r.index (refs r) = some (commit keep s (trial rm s r)) := by
  cases h : keep with
  | false => exact (change (by simp [commit,h])).elim
  | true => simpa [h] using (retained policy h).1

end XRPL.OfferDetach
