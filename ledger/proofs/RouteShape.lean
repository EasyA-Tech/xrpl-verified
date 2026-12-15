import RouteBuild

/-! Source, destination, implied elements and length of the normalized path. -/
namespace XRPL.RouteShape
open RouteBuild FlowInterface
open OfferCreate (Asset)
variable {q : Query} {a : Asset} {p xs : List Element} {i : Nat} {e : Element}

theorem allowed : permitted a = true ↔
    (a.native = true ↔ a.issuer = 0) ∧ a.issuer ≠ 1 := by
  cases a <;> simp [permitted,Asset.native,Asset.issuer]
  next c i =>
    by_cases h : c = 0 <;> by_cases k : i = 0 <;> simp [h,k]
    intro _; exact (beq_eq_false_iff_ne.mpr h).trans (beq_eq_false_iff_ne.mpr k).symm

theorem endpoints_iff : endpoints q = true ↔ q.source ≠ 0 ∧ q.destination ≠ 0 ∧
    q.source ≠ 1 ∧ q.destination ≠ 1 ∧ permitted q.deliver = true ∧
    ∀ z, q.sendMax = some z → permitted z = true := by
  cases eq : q.sendMax <;> simp [endpoints,eq,and_assoc]

theorem token {n : Nat} (h : i < 2^160) :
    assign (pathAsset (.mpt n i)) 0 = .mpt n i := by
  simp only [pathAsset,assign]
  congr 1 <;> omega

theorem roundTrip (bounded : a.issuer < 2^160) (ok : permitted a = true) :
    assign (pathAsset a) a.issuer = a := by
  cases a with
  | issue c r =>
    cases c with
    | zero =>
      have e := (allowed.mp ok).1.mp rfl
      simp [Asset.issuer] at e
      rw [e];rfl
    | succ => rfl
  | mpt n i => exact token bounded

theorem lead_iff : lead q p = [account i] ↔
    ∃ z, q.sendMax = some z ∧ z.issuer = i ∧ i ≠ q.source ∧
      p.head?.bind Element.account ≠ some i := by
  cases eq : q.sendMax with
  | none => simp [lead,eq]
  | some a =>
    simp only [lead,eq]
    by_cases h : a.issuer ≠ q.source ∧ p.head?.bind Element.account ≠ some a.issuer
    · rw [if_pos h]; simp [account];rintro rfl;exact h
    rw [if_neg h]; simp; intro e; subst i;simpa using h

theorem front (q : Query) (p : List Element) :
    (norm q p).head? = some (start q) := by
  have h (a : List Element) (n : Nat) (yes : a.head? = some (start q)) :
      (ensure a n).head? = some (start q) := by
    unfold ensure
    split
    · exact yes
    cases a <;> simp_all
  apply h
  split
  · rfl
  apply h
  rfl

theorem back (q : Query) (p : List Element) :
    (norm q p).getLast?.bind Element.account = some q.destination := by
  have aux (xs : List Element) (n : Nat) :
      (ensure xs n).getLast?.bind Element.account = some n := by
    rw [ensure]
    split
    · assumption
    simp [account]
  exact aux _ _

theorem extend (xs : List Element) (i : Nat) :
    xs.Sublist (ensure xs i) ∧ (ensure xs i).length ≤ xs.length + 1 := by
  rw [ensure]
  split
  · simp
  exact ⟨List.sublist_append_left ..,by simp⟩

theorem preserves (q : Query) (p : List Element) :
    p.Sublist (norm q p) ∧ (norm q p).length ≤ p.length + 5 := by
  have le : (lead q p).length ≤ 1 := by unfold lead;split <;> (repeat' split) <;> simp
  have a : p.Sublist (body q p) ∧ (body q p).length ≤ p.length + 2 := by
    simp only [body]
    split
    · exact ⟨(List.sublist_append_right ..).trans (List.sublist_append_left ..),by simp;omega⟩
    exact ⟨List.sublist_append_right ..,by simp;omega⟩
  let xs := start q :: body q p
  have inc : p.Sublist xs := List.Sublist.cons _ a.1
  have size : xs.length ≤ p.length + 3 := Nat.succ_le_succ a.2
  simp only [norm]
  split
  · obtain ⟨s,n⟩ := extend xs q.destination
    exact ⟨inc.trans s,Nat.le_trans n (by omega)⟩
  obtain ⟨s,n⟩ := extend xs q.deliver.issuer
  obtain ⟨t,m⟩ := extend (ensure xs q.deliver.issuer) q.destination
  exact ⟨(inc.trans s).trans t,Nat.le_trans m (by omega)⟩

end XRPL.RouteShape
