import MPTSecretScan

/-! Resolution and final checks for each group in ValidConfidentialMPToken. -/
namespace XRPL.MPTSecretPolicy
open Activation (Rules)
open MPTIndex (Issue)
open InvariantMPTBalance (confidential)
open MPTFacts
open MPTSecretScan
open MPTSecretScan.Flag
open MPTSecretScan.Metric

def eraseGate (r : Rules) (c : Change) :=
  if modern r then c.flags deletedCipher else c.flags deletedCipher || c.flags deletedFunded

def prefixOK (r : Rules) (a : Issuance) (c : Change) :=
  if eraseGate r c && held a != 0 then false
  else if c.flags malformed then false
  else if c.flags inflated then false
  else !(c.flags altered && !privacy a)

def valuesOK (tx : Nat) (c : Change) :=
  if c.amount confidentialValue != 0 then
    c.amount publicValue + c.amount confidentialValue == c.amount outstanding
  else if confidential.contains tx then
    c.amount publicValue == 0 && c.amount outstanding == 0
  else true

def group (r : Rules) (tx : Nat) (env : Env) (k : Issue) (c : Change) : Bool :=
  match c.issuance.or (env.lookup k) with
  | none => true
  | some a =>
    if !prefixOK r a c then false
    else if !valuesOK tx c then false
    else !c.flags badVersion

def finish (r : Rules) (tx : Nat) (rc : Int) (env : Env) (s : Cursor) :=
  if rc != 0 then true else s.touched.all (fun k => group r tx env k (s.entry k))

def check (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) :=
  finish r tx rc env (scan r (items rs))

def resolve (env : Env) (k : Issue) (xs : List Item) := (latest k xs).or (env.lookup k)
def Erasure (r : Rules) (k : Issue) (xs : List Item) :=
  Recorded r k xs deletedCipher ∨ modern r = false ∧ Recorded r k xs deletedFunded

structure Local (r : Rules) (tx : Nat) (k : Issue) (xs : List Item) (a : Issuance) : Prop where
  removed : Erasure r k xs → held a = 0
  consistent : ¬ Recorded r k xs malformed
  bound : ¬ Recorded r k xs inflated
  permission : Recorded r k xs altered → privacy a = true
  conservation : net k confidentialValue xs ≠ 0 →
    net k publicValue xs + net k confidentialValue xs = net k outstanding xs
  stationary : net k confidentialValue xs = 0 → tx ∈ confidential →
    net k publicValue xs = 0 ∧ net k outstanding xs = 0
  version : ¬ Recorded r k xs badVersion

def Good (r : Rules) (tx : Nat) (rc : Int) (env : Env) (rs : List Row) : Prop :=
  rc = 0 → ∀ k a, resolve env k (items rs) = some a → Local r tx k (items rs) a

variable {r : Rules} {tx : Nat} {rc : Int} {env : Env} {rs : List Row}
  {k : Issue} {xs : List Item} {a : Issuance} {c : Change}

theorem erasure_iff :
    eraseGate r ((scan r xs).entry k) = true ↔ Erasure r k xs := by
  cases b : modern r <;> simp [eraseGate,Erasure,b,marked]

theorem prefix_iff : prefixOK r a ((scan r xs).entry k) = true ↔
    (Erasure r k xs → held a = 0) ∧ ¬ Recorded r k xs malformed ∧
    ¬ Recorded r k xs inflated ∧ (Recorded r k xs altered → privacy a = true) := by
  rw [← erasure_iff,← marked,← marked,← marked]
  generalize (scan r xs).entry k = d
  unfold prefixOK
  generalize eraseGate r d = e
  cases e <;> cases d.flags altered <;> simp [and_assoc]

theorem values_iff :
    valuesOK tx c = true ↔
    (c.amount confidentialValue ≠ 0 →
      c.amount publicValue + c.amount confidentialValue = c.amount outstanding) ∧
    (c.amount confidentialValue = 0 → tx ∈ confidential →
      c.amount publicValue = 0 ∧ c.amount outstanding = 0) := by
  by_cases b : c.amount confidentialValue = 0
  · by_cases txMem : tx ∈ confidential <;> simp [valuesOK,b,txMem]
  · simp [valuesOK,b]

theorem group_iff : group r tx env k ((scan r xs).entry k) = true ↔
    ∀ a, resolve env k xs = some a → Local r tx k xs a := by
  have his : ((scan r xs).entry k).issuance = latest k xs := by rw [scanned_zero]
  have amt (m : Metric) : ((scan r xs).entry k).amount m = net k m xs := by rw [scanned_zero]
  rw [group,his]
  change (match resolve env k xs with
    | none => true
    | some v =>
      if !prefixOK r v ((scan r xs).entry k) then false
      else if !valuesOK tx ((scan r xs).entry k) then false
      else !((scan r xs).entry k).flags badVersion) = true ↔ _
  cases a' : resolve env k xs with
  | none => simp
  | some v =>
    have structured : Local r tx k xs v ↔
        prefixOK r v ((scan r xs).entry k) = true ∧
        valuesOK tx ((scan r xs).entry k) = true ∧
        ¬ ((scan r xs).entry k).flags badVersion = true := by
      rw [prefix_iff,values_iff,marked]
      simp only [amt]
      constructor
      · intro h
        exact ⟨⟨h.removed,h.consistent,h.bound,h.permission⟩,⟨h.conservation,h.stationary⟩,h.version⟩
      · rintro ⟨⟨d,i,b,p⟩,⟨w,s⟩,n⟩; exact ⟨d,i,b,p,w,s,n⟩
    simp [structured]

theorem empty (r : Rules) (tx : Nat) (env : Env) (k : Issue) : group r tx env k {} = true := by
  cases h : env.lookup k <;> simp [group,h,prefixOK,eraseGate,valuesOK]

theorem all_groups :
    (scan r xs).touched.all (fun j => group r tx env j ((scan r xs).entry j)) = true ↔
      ∀ j, group r tx env j ((scan r xs).entry j) = true := by
  rw [List.all_eq_true]
  refine ⟨fun good j => ?_,fun h j _ => h j⟩
  by_cases yes : j ∈ (scan r xs).touched
  · exact good j yes
  · rw [(unchanged _ yes).1]; exact empty ..

theorem check_iff : check r tx rc env rs = true ↔ Good r tx rc env rs := by
  rw [check,finish,Good]
  by_cases h : rc = 0
  · rw [if_neg (by simp [h]),all_groups,imp_iff_right h]
    exact forall_congr' (fun _ => group_iff)
  · simp [h]

theorem failed (h : rc ≠ 0) : check r tx rc env rs = true :=
  check_iff.mpr (fun ok => (h ok).elim)

theorem lookup (missing : ∀ i ∈ xs, write k i = none) :
    resolve env k xs = env.lookup k := by rw [resolve,latest_none.mpr missing]; rfl

theorem retained (localValue : latest k xs = some a) : resolve env k xs = some a := by
  rw [resolve,localValue]; rfl

theorem missing (absent : resolve env k xs = none) :
    group r tx env k ((scan r xs).entry k) = true := by
  rw [group_iff]; simp [absent]

theorem confidential_balance (p : Local r tx k xs a) (special : tx ∈ confidential) :
    net k publicValue xs + net k confidentialValue xs = net k outstanding xs := by
  by_cases h : net k confidentialValue xs = 0
  · obtain ⟨u,v⟩ := p.stationary h special
    rw [h,u,v]; rfl
  · exact p.conservation h

theorem opposite (p : Local r tx k xs a) (special : tx ∈ confidential)
    (constant : net k outstanding xs = 0) :
    net k publicValue xs = -net k confidentialValue xs := by
  have := confidential_balance p special
  omega

theorem mirrored (p : Local r tx k xs a) (special : tx ∈ confidential)
    (constant : net k publicValue xs = 0) :
    net k confidentialValue xs = net k outstanding xs := by
  have := confidential_balance p special
  omega

end XRPL.MPTSecretPolicy
