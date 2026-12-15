import PaymentFlow
import ResetSafety

/-! Disposition following invocation of Payment::doApply after successful
    preclaim, sequence and fee stages. Use the same original payer and
    ticket observations at each reset site. -/
namespace XRPL.PaymentDisposition
open InvariantDispatch InvariantFallback
open ResetSafety (Input observed attach)

structure Context where
  fee : Int
  changes : Nat
  failHard : Bool
  retry : Bool
  payer : Input
  config : Config

def entry (c : Context) (k : Int) :=
  enter k c.fee c.changes c.failHard c.retry (observed c.payer c.fee c.config.tests)

def plan (c : Context) (k : Int) :=
  attach (entry c k) c.config c.payer c.payer

def resolve (c : Context) (z : PaymentApply.Result) : Outcome :=
  if z.threw then .exclude (CommonStages.code .exception)
  else ResetSafety.route z.code c.fee c.changes c.failHard c.retry
    c.payer c.payer c.payer c.config

def Paid (c : Context) (z : PaymentApply.Result) :=
  ∃ b, resolve c z = .applied b ∧ b.code = 0

def CanKeep (c : Context) := c.changes ≤ 5200 ∧ 0 ≤ c.fee ∧ c.config.dry = false ∧
  c.config.firstLarge = false ∧ Correct .full c.config.tests

variable {c : Context} {z : PaymentApply.Result} {b : Candidate} {k : Int}

theorem normal (h : z.threw = false) :
    resolve c z = run (entry c z.code) (plan c z.code) := by
  rw [resolve,if_neg (by simp [h])]
  rfl

theorem not_thrown (h : resolve c z = .applied b) : z.threw = false := by
  cases e : z.threw
  · rfl
  simp [resolve,e] at h

theorem certified (h : resolve c z = .applied b) : Certified b := by
  rw [normal (not_thrown h)] at h
  exact ResetSafety.route_certified z.code c.fee c.changes c.failHard c.retry c.payer c.payer c.payer
    c.config b h

theorem entry_zero :
    ((entry c k).canApply = true ∧ (entry c k).code = 0) ↔ k = 0 ∧ c.changes ≤ 5200 := by
  by_cases n : c.changes > 5200
  · unfold entry enter
    rw [if_pos n]
    dsimp only
    split
    · simp [show ¬c.changes ≤ 5200 from by omega]
    simp [special,persist,show ¬c.changes ≤ 5200 from by omega]
    split <;> omega
  have le : c.changes ≤ 5200 := by omega
  by_cases e : k = 0
  · simp [entry,enter,n,e,special,le]
  unfold entry enter
  rw [if_neg n]
  dsimp only
  split
  · simp [e]
  split
  · simp [persist,e];split <;> omega
  simp [e]

theorem zero_at (h : (checked (entry c k) (plan c k)).code = 0) :
    (entry c k).code = 0 ∧ Correct .full c.config.tests := by
  have test : check .full (entry c k).code c.config.tests = 0 := by
    simp only [checked,firstPass] at h
    split at h
    · unfold resetToFeeClaim at h
      split at h
      · rename_i e
        exact (e h).elim
      dsimp only at h
      split at h <;> contradiction
    exact h
  unfold check at test
  split at test
  · exact ⟨test,(correct_iff _ _).mp (by assumption)⟩
  unfold failCode at test
  split at test <;> contradiction

theorem kept (ok : k = 0) (bound : c.changes ≤ 5200)
    (checks : Correct .full c.config.tests) :
    (entry c k).canApply = true ∧
    checked (entry c k) (plan c k) = ⟨0,c.fee,some .full,c.config.tests⟩ := by
  have hit := (entry_zero (c:=c) (k:=k)).mpr ⟨ok,bound⟩
  have test := (legal_iff (scope:=.full) (result:=(entry c k).code)
    (p:=c.config.tests) (.inl hit.2)).mpr checks
  refine ⟨hit.1,?_⟩
  have h : check .full (entry c k).code (plan c k).tests = 0 := test.trans hit.2
  rw [checked,firstPass,h,if_neg (by decide)]
  have e : (entry c k).fee = c.fee := by
    simp [entry,enter,ok,special,show ¬c.changes > 5200 from by omega]
  rw [e]
  rfl

theorem payment (posted : resolve c z = .applied b) (yes : b.code = 0) :
    PaymentApply.Accepted z ∧ CanKeep c ∧ b = ⟨0,c.fee,some .full,c.config.tests⟩ := by
  have no := not_thrown posted
  rw [normal no] at posted
  obtain ⟨allow,_,fee,dry,h|h⟩ := applied_iff.mp posted
  · obtain ⟨small,eq⟩ := h
    have aux := zero_at (eq ▸ yes : (checked (entry c z.code) (plan c z.code)).code = 0)
    obtain ⟨ok,bound⟩ := entry_zero.mp ⟨allow,aux.1⟩
    have stamp := (kept ok bound aux.2).2
    rw [stamp] at fee eq
    exact ⟨⟨no,ok⟩,⟨bound,fee,dry,small,aux.2⟩,eq⟩
  rw [h.2.2.2,h.2.1] at yes
  contradiction

theorem iff_paid : Paid c z ↔ PaymentApply.Accepted z ∧ CanKeep c := by
  constructor
  · rintro ⟨b,h,k'⟩
    have g := payment h k'
    exact ⟨g.1,g.2.1⟩
  rintro ⟨⟨no,zero⟩,bound,fee,dry,small,tests⟩
  obtain ⟨ok,eq⟩ := kept zero bound tests
  refine ⟨⟨0,c.fee,some .full,c.config.tests⟩,?_,rfl⟩
  rw [normal no,applied_iff,eq]
  exact ⟨ok,.inl rfl,fee,dry,.inl ⟨small,rfl⟩⟩

end XRPL.PaymentDisposition
