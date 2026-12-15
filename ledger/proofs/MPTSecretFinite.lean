import MPTSecretArithmetic

/-! Exact visitor and finalizer range conditions in UInt192 map order.
    "none" marks an out-of-range signed operation. -/
namespace XRPL.MPTSecretFinite
open MPTFacts
open MPTIndex (Issue)
open Activation (Rules)
open MPTSecretScan (scan items Metric Flag Item Cursor Change)
open MPTSecretScan.Metric
open MPTSecretPolicy (group prefixOK valuesOK finish)
open MPTSecretArithmetic (Bounded Defined)
open Arithmetic (fits hi lo checkedAdd)

def dedup : List Issue → List Issue
  | [] => []
  | k :: ks => if k ∈ ks then dedup ks else k :: dedup ks

def le (i j : Issue) := decide (i.toNat ≤ j.toNat)
def order (ks : List Issue) := (dedup ks).mergeSort le

theorem distinct (ks : List Issue) :
    (dedup ks).Nodup ∧ ∀ k, k ∈ dedup ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [dedup]
  | cons j ks ih =>
    rw [dedup]
    split
    · next yes =>
      refine ⟨ih.1,fun k => ?_⟩
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ yes) id⟩
    · next no =>
      simp [List.nodup_cons,ih.1,ih.2,no]

theorem ordered (ks : List Issue) :
    (order ks).Pairwise (fun i j => i.toNat < j.toNat) := by
  have w : (order ks).Pairwise (fun a b => le a b = true) := by
    apply List.sorted_mergeSort
    · simp [le]; intros; omega
    · simp [le]; intros; omega
  have d : (order ks).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (distinct ks).1
  apply (w.and d).imp
  intro a b h
  have g : a.toNat ≤ b.toNat := by simpa [le] using h.1
  exact Nat.lt_of_le_of_ne g (fun eq => h.2 (BitVec.eq_of_toNat_eq eq))

theorem support (ks : List Issue) (k : Issue) : k ∈ order ks ↔ k ∈ ks := by
  rw [order,List.mem_mergeSort,(distinct ks).2]

def Allowed (r : Rules) (env : Env) (k : Issue) (c : Change) : Prop :=
  ∀ a, c.issuance.or (env.lookup k) = some a → prefixOK r a c = true →
    c.amount confidentialValue ≠ 0 → fits (c.amount publicValue + c.amount confidentialValue)

def checkedGroup (r : Rules) (tx : Nat) (env : Env) (k : Issue) (c : Change) : Option Bool :=
  match c.issuance.or (env.lookup k) with
  | none => some true
  | some a =>
    if !prefixOK r a c then some false
    else if c.amount confidentialValue != 0 then do
      let n ← checkedAdd (c.amount publicValue) (c.amount confidentialValue)
      return n == c.amount outstanding && !c.flags .badVersion
    else some (valuesOK tx c && !c.flags .badVersion)

variable {r : Rules} {tx : Nat} {rc : Int} {env : Env} {s : Cursor} {k : Issue}
  {ks : List Issue} {c : Change} {rs : List Row}

theorem one (start : fits (c.amount publicValue)) :
    (checkedGroup r tx env k c).isSome = true ↔ Allowed r env k c := by
  unfold checkedGroup Allowed
  cases e : c.issuance.or (env.lookup k) with
  | none => simp
  | some a =>
    cases b : prefixOK r a c
    · simp [b]
    · by_cases h : c.amount confidentialValue = 0
      · simp [h,b]
      · have eq := Arithmetic.checkedAdd_exact start (c.amount confidentialValue)
        by_cases room : fits (c.amount publicValue + c.amount confidentialValue)
        · rw [eq,Arithmetic.expected,if_pos room]; simp [h,b,room]
          exact room
        · rw [eq,Arithmetic.expected,if_neg room]; simp [h,b,room]

theorem one_eq (start : fits (c.amount publicValue)) (room : Allowed r env k c) :
    checkedGroup r tx env k c = some (group r tx env k c) := by
  unfold checkedGroup group
  cases hit : c.issuance.or (env.lookup k) with
  | none => rfl
  | some a =>
    cases b : prefixOK r a c
    · simp [b]
    · by_cases h : c.amount confidentialValue = 0
      · cases v : valuesOK tx c <;> simp [b,h,v]
      · have space := room a hit b h
        rw [Arithmetic.checkedAdd_exact start,Arithmetic.expected,if_pos space]
        simp [b,valuesOK,h]
        apply Bool.eq_iff_iff.mpr; simp

def loop (r : Rules) (tx : Nat) (env : Env) (s : Cursor) : List Issue → Option Bool
  | [] => some true
  | k :: rest => do
    let good ← checkedGroup r tx env k (s.entry k)
    if good then loop r tx env s rest else some false

def Reached (r : Rules) (tx : Nat) (env : Env) (s : Cursor) (ks : List Issue) : Prop :=
  ∀ k ∈ ks, (∀ j ∈ ks, j.toNat < k.toNat → group r tx env j (s.entry j) = true) →
    Allowed r env k (s.entry k)

theorem reach_cons (less : ∀ j ∈ ks, k.toNat < j.toNat) :
    Reached r tx env s (k::ks) ↔
    Allowed r env k (s.entry k) ∧ (group r tx env k (s.entry k) = true → Reached r tx env s ks) := by
  constructor
  · intro ok
    constructor
    · apply ok k List.mem_cons_self
      intro j mem lo
      rcases List.mem_cons.mp mem with eq|tail
      · subst j; omega
      · have := less j tail; omega
    · intro first j mem earlier
      apply ok j (List.mem_cons_of_mem _ mem)
      intro i hit lo
      rcases List.mem_cons.mp hit with eq|tail
      · exact eq.symm ▸ first
      · exact earlier i tail lo
  · rintro ⟨first,thenAll⟩ j mem earlier
    rcases List.mem_cons.mp mem with eq|tail
    · exact eq.symm ▸ first
    · exact thenAll (earlier _ List.mem_cons_self (less j tail)) j tail
        (fun i m => earlier i (List.mem_cons_of_mem _ m))

def all (r : Rules) (tx : Nat) (env : Env) (s : Cursor) (ks : List Issue) :=
  ks.all (fun j => group r tx env j (s.entry j))

theorem loop_exact (valid : Bounded s) (sorted : ks.Pairwise (fun i j => i.toNat < j.toNat)) :
    ((loop r tx env s ks).isSome = true ↔ Reached r tx env s ks) ∧
    (Reached r tx env s ks → loop r tx env s ks = some (all r tx env s ks)) := by
  induction ks with
  | nil => simp [loop,Reached,all]
  | cons i ks ih =>
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp sorted
    specialize ih sorted
    rw [reach_cons less,loop]
    by_cases room : Allowed r env i (s.entry i)
    · rw [one_eq (valid i _) room]
      cases h : group r tx env i (s.entry i) with
      | false => simp [room,all,h]
      | true =>
        simp only [Option.bind,if_true,room,true_and,forall_const]
        exact ⟨ih.1,fun p => by rw [ih.2 p]; simp [all,h]⟩
    · have bad : checkedGroup r tx env i (s.entry i) = none := by
        cases val : checkedGroup r tx env i (s.entry i)
        · rfl
        · exact (room ((one (valid i _)).mp (by rw [val]; rfl))).elim
      rw [bad]; simp [room]

def finite (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Option Bool := do
  let s ← MPTSecretArithmetic.checked r {} (items rs)
  if rc != 0 then some true else loop r tx env s (order s.touched)

def Safe (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop :=
  let s := scan r (items rs)
  Defined (items rs) ∧ (rc = 0 → Reached r tx env s (order s.touched))

theorem finite_iff :
    (finite r tx rc env rs).isSome = true ↔ Safe r tx rc env rs := by
  unfold finite Safe
  dsimp only
  by_cases start : Defined (items rs)
  · rw [MPTSecretArithmetic.successful start]
    by_cases status : rc = 0
    · simp only [status,Option.bind,bne_self_eq_false,Bool.false_eq_true,if_false,start,
        true_and,forall_const]
      exact (loop_exact (MPTSecretArithmetic.final_fits start) (ordered _)).1
    · simp [status,start]
  · have no : MPTSecretArithmetic.checked r {} (items rs) = none := by
      cases eq : MPTSecretArithmetic.checked r {} (items rs)
      · rfl
      · exact (start ((MPTSecretArithmetic.checked_iff (r := r) MPTSecretArithmetic.empty).mp
          (by rw [eq]; rfl))).elim
    simp [no,start]

theorem all_order (r : Rules) (tx : Nat) (env : Env) (s : Cursor) :
    all r tx env s (order s.touched) = all r tx env s s.touched := by
  apply Bool.eq_iff_iff.mpr
  simp only [all,List.all_eq_true,support]

theorem equivalent (safe : Safe r tx rc env rs) :
    finite r tx rc env rs = some (JointMPT.confidential r tx rc env rs) := by
  unfold finite JointMPT.confidential MPTSecretPolicy.check finish
  rw [MPTSecretArithmetic.successful safe.1]
  by_cases status : rc = 0
  · rw [status]
    have run := (loop_exact (r := r) (env := env) (tx := tx)
      (MPTSecretArithmetic.final_fits (r := r) safe.1) (ordered _)).2 (safe.2 status)
    rw [all_order] at run
    exact run
  · simp [status]

theorem accepted (room : Defined (items rs))
    (pass : JointMPT.confidential r tx rc env rs = true) :
    finite r tx rc env rs = some true := by
  have safe : Safe r tx rc env rs := by
    refine ⟨room,?_⟩
    intro hit j _ _ a resolved _ changed
    have ok := JointMPT.confidential_iff.mp pass
    rw [MPTSecretScan.scanned_zero] at resolved changed ⊢
    have p := ok hit j a resolved
    have eq := p.conservation changed
    have final := MPTSecretArithmetic.final_fits (r := r) room j outstanding
    rw [MPTSecretScan.scanned_zero] at final
    exact eq.symm ▸ (show fits (MPTSecretScan.net j outstanding (items rs)) from final)
  rw [equivalent safe,pass]

theorem accepted_iff :
    finite r tx rc env rs = some true ↔
    Defined (items rs) ∧ JointMPT.ConfidentialOK r tx rc env rs := by
  constructor
  · intro h
    have safe := (finite_iff (r := r) (tx := tx) (rc := rc) (env := env) (rs := rs)).mp
      (by rw [h]; rfl)
    rw [equivalent safe] at h
    exact ⟨safe.1,JointMPT.confidential_iff.mp (Option.some.inj h)⟩
  · rintro ⟨room,pass⟩
    exact accepted room (JointMPT.confidential_iff.mpr pass)

theorem sufficient
    (room : ∀ j m sub, MPTSecretArithmetic.sum j m sub (items rs) ≤ (InvariantMPTBalance.cap : Int))
    (pass : JointMPT.confidential r tx rc env rs = true) :
    finite r tx rc env rs = some true := accepted (MPTSecretArithmetic.sufficient room) pass

theorem failed (status : rc ≠ 0) :
    finite r tx rc env rs = some true ↔ Defined (items rs) := by
  rw [accepted_iff]
  exact and_iff_left (fun eq => (status eq).elim)

end XRPL.MPTSecretFinite
