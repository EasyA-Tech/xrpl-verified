import Stream

/-! Ordered rejection reasons. Later observations cannot override an
    earlier rejection, even a later domain mismatch or arithmetic exception. -/
namespace XRPL.StreamFilter
open Stream
open OfferCreate (Amount)
open Activation (Rules enabled)
open AmendmentTable (featureMPTokensV2 fixCleanup3_5_0)
variable {r : Rules} {b : Book} {q : Nat} {e : Entry} {t : Tip} {a : Amount}
  {p : Bool} {c : Int}

def Live (b : Book) (e : Entry) := ∀ n, e.expiration = some n → b.expire < n
def Positive (e : Entry) := e.pays.positive = true ∧ e.gets.positive = true
def Basic (r : Rules) (b : Book) (e : Entry) :=
  Live b e ∧ Positive e ∧ e.deep = false ∧ pools r b e = true

def Access (r : Rules) (b : Book) (e : Entry) :=
  mismatch r b e = false ∧ (requireMember r b e = true → e.member = true)

def Funded (r : Rules) (b : Book) (e : Entry) :=
  Basic r b e ∧ Access r b e ∧ (funds e false).positive = true

def Eligible (r : Rules) (b : Book) (q : Nat) (e : Entry) :=
  Funded r b e ∧ dust q e = some false

theorem live : e.expiration.any (· ≤ b.expire) = false ↔ Live b e := by
  cases g : e.expiration <;> simp [Live,g]

theorem positive : (!e.pays.positive || !e.gets.positive) = false ↔ Positive e := by
  simp [Positive]

theorem access : (requireMember r b e && !e.member) = false ↔
    (requireMember r b e = true → e.member = true) := by
  simp

theorem none_iff : judge r b t = .skip .missing p ↔ t.entry = none ∧ p = false := by
  cases h : t.entry with
  | none => simp [judge,h,eq_comm]
  | some e =>
    rw [judge,h]
    simp only [classify]
    (repeat' split) <;> simp

theorem expired_iff : classify r b q e = .skip .expired p ↔ ¬ Live b e ∧ p = true := by
  rw [← live]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true]

theorem empty_iff : classify r b q e = .skip .empty p ↔
    Live b e ∧ ¬ Positive e ∧ p = true := by
  rw [← live,← positive]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true]

theorem frozen_iff : classify r b q e = .skip .frozen p ↔
    Live b e ∧ Positive e ∧ e.deep = true ∧ p = true := by
  rw [← live,← positive]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true]

theorem pool_iff : classify r b q e = .skip .pool p ↔
    Live b e ∧ Positive e ∧ e.deep = false ∧ pools r b e = false ∧ p = true := by
  rw [← live,← positive]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true]

theorem domain_iff : classify r b q e = .skip .domain p ↔
    Basic r b e ∧ mismatch r b e = false ∧
    requireMember r b e = true ∧ e.member = false ∧ p = true := by
  unfold Basic
  rw [← live,← positive]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true]

theorem unfunded_iff : classify r b q e = .skip .unfunded p ↔
    Basic r b e ∧ Access r b e ∧ (funds e false).positive = false ∧ p = unchanged e := by
  unfold Basic Access
  rw [← live,← positive,← access]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true, eq_comm (a := p) (b := unchanged e)]

theorem overflow_iff : classify r b q e = .skip .overflow p ↔
    Funded r b e ∧ dust q e = none ∧ enabled r featureMPTokensV2.id = true ∧ p = true := by
  unfold Funded Basic Access
  rw [← live,← positive,← access]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true]

theorem tiny_iff : classify r b q e = .skip .tiny p ↔
    Funded r b e ∧ dust q e = some true ∧ p = unchanged e := by
  unfold Funded Basic Access
  rw [← live,← positive,← access]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true, eq_comm (a := p) (b := unchanged e)]

theorem fail_iff : classify r b q e = .fail c ↔
    (Basic r b e ∧ mismatch r b e = true ∧ c = 144) ∨
    (Funded r b e ∧ dust q e = none ∧ enabled r featureMPTokensV2.id = false ∧ c = -1) := by
  unfold Funded Basic Access
  rw [← live,← positive,← access]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true, eq_comm (a := c)]

theorem accept_iff : classify r b q e = .accept a ↔
    Eligible r b q e ∧ a = funds e false := by
  unfold Eligible Funded Basic Access
  rw [← live,← positive,← access]
  unfold classify
  (repeat' split) <;> simp_all [-Bool.or_eq_true, eq_comm (a := a)]

theorem judged : judge r b t = .accept a ↔
    ∃ e, t.entry = some e ∧ Eligible r b t.quality e ∧ a = funds e false := by
  cases h : t.entry <;> simp [judge,h,accept_iff]

theorem failed (h : judge r b t = .fail c) : c = 144 ∨ c = -1 := by
  cases e : t.entry with
  | none => simp [judge,e] at h
  | some data =>
    simp only [judge,e,fail_iff] at h
    exact h.elim (fun g => .inl g.2.2) (fun g => .inr g.2.2.2)

theorem ordinary (h : judge r b t = .skip .missing p) : t.entry = none ∧ p = false :=
  none_iff.mp h

theorem temporary (h : judge r b t = .skip .tiny false ∨
    judge r b t = .skip .unfunded false) :
    ∃ e, t.entry = some e ∧ units (funds e false) ≠ units (funds e true) := by
  cases eq : t.entry with
  | none => simp [judge,eq] at h
  | some data =>
    simp only [judge,eq,tiny_iff,unfunded_iff] at h
    refine ⟨data,rfl,?_⟩
    have changed : false = unchanged data := h.elim (·.2.2) (·.2.2.2)
    simpa [unchanged] using changed.symm

end XRPL.StreamFilter
