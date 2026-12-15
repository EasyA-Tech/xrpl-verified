import MptEndpoint

/-! Ordered payment checks and the two direct-asset set insertions. -/
namespace XRPL.MptEndpointCheck
open MptEndpoint
open StepPolicyCheck (Seen add_iff)

def Can (c : Context) (f : MptEndpoint.Facts) :=
  (direct c = true → holders c = true → f.frozen = false ∧ f.transfer = 0) ∧
  (direct c = false → f.trade = 0)

def Pay (c : Context) (f : MptEndpoint.Facts) :=
  (c.src ≠ c.issuer → f.authSrc = 0) ∧ (c.dst ≠ c.issuer → f.authDst = 0) ∧
    Can c f ∧ (c.previous = false → 0 < f.funds)

def Early (c : Context) (f : MptEndpoint.Facts) (s : Seen) :=
  c.src ≠ 0 ∧ c.dst ≠ 0 ∧ c.src ≠ c.dst ∧ f.existsSrc = true ∧
  ((c.last = false ∨ c.first = false) →
    (c.first = true → f.globalLock = false) ∧ f.individual = false ∧ f.vault = false) ∧
  (asset c ∈ s.books → c.previous = true ∧ ∀ b, c.prevBook = some b → b = asset c)

def Ready (c : Context) (f : MptEndpoint.Facts) (s : Seen) :=
  Early c f s ∧ (c.first = true → asset c ∉ s.direct0) ∧
    (c.last = true → asset c ∉ s.direct1) ∧ (c.first = true ∨ c.last = true) ∧
    (c.src = c.issuer ∨ c.dst = c.issuer) ∧ (c.crossing = false → Pay c f)

variable {c : Context} {f : MptEndpoint.Facts} {s : Seen} {k : OfferCreate.Asset}

theorem holders_iff : holders c = true ↔
    c.deliver = asset c ∧ (c.first = true ∨ (c.previous = true ∧ c.prevBook = none)) ∧
      c.strandSrc ≠ c.issuer ∧ c.strandDst ≠ c.issuer := by
  simp [holders,direct,and_assoc,eq_comm (a:=c.deliver)]

theorem allowed_iff : allowed c f = 0 ↔ Can c f := by
  cases h : direct c <;> cases k : holders c <;> cases v : f.frozen <;> simp [Can,allowed,h,k,v]

theorem pay_iff : payment c f = 0 ↔ Pay c f := by
  rw [Pay,← allowed_iff]
  simp only [payment]
  (repeat' split) <;> simp_all

theorem pass (p : Prop) [Decidable p] (x y : Int) (nz : x ≠ 0) :
    (if p then x else y) = 0 ↔ ¬p ∧ y = 0 := by split <;> simp_all

theorem early_iff : early c f s = 0 ↔ Early c f s := by
  unfold early
  rw [pass _ _ _ (by decide),pass _ _ _ (by decide),pass _ _ _ (by decide),pass _ _ _ (by decide)]
  simp [Early,and_assoc]

theorem late_iff (ne : c.src ≠ c.dst) : late c f = 0 ↔
    (c.first = true ∨ c.last = true) ∧
    (c.src = c.issuer ∨ c.dst = c.issuer) ∧ (c.crossing = false → Pay c f) := by
  have diff : ¬(c.src = c.issuer ∧ c.dst = c.issuer) := fun h => ne (h.1.trans h.2.symm)
  by_cases a : c.src = c.issuer <;> by_cases b : c.dst = c.issuer <;>
    cases q : c.crossing <;> simp_all [late,pay_iff]
  all_goals cases i : c.first <;> cases j : c.last <;> simp [i,j,pay_iff]

theorem ok : (MptEndpoint.check c f s).1 = 0 ↔ Ready c f s := by
  by_cases e : early c f s = 0
  · have good := early_iff.mp e
    simp only [MptEndpoint.check,e,Ne,not_true_eq_false,if_false,Ready,good,true_and]
    split
    · next h => simp [h.1,h.2]
    next h =>
      split
      · next h => simp [h.1,h.2]
      next h' =>
        simp only [late_iff good.2.2.1]
        exact ⟨fun p => ⟨fun a b => h ⟨a,b⟩,fun a b => h' ⟨a,b⟩,p⟩, fun p => p.2.2⟩
  · simp [MptEndpoint.check,e,Ready,← early_iff]

theorem marked (accepted : (MptEndpoint.check c f s).1 = 0) :
    (MptEndpoint.check c f s).2 = MptEndpoint.mark c s := by
  obtain ⟨e,i,j,_⟩ := ok.mp accepted
  rw [MptEndpoint.check,if_neg (not_not_intro (early_iff.mpr e)),if_neg (fun h => i h.1 h.2),
    if_neg (fun h => j h.1 h.2)]

theorem seen (accepted : (MptEndpoint.check c f s).1 = 0) :
    let z := (MptEndpoint.check c f s).2
    z.books = s.books ∧
    (k ∈ z.direct0 ↔ (c.first = true ∧ k = asset c) ∨ k ∈ s.direct0) ∧
    (k ∈ z.direct1 ↔ (c.last = true ∧ k = asset c) ∨ k ∈ s.direct1) := by
  rw [marked accepted]
  cases i : c.first <;> cases j : c.last <;>
    simp [MptEndpoint.mark,MptEndpoint.first,i,j,add_iff]

theorem first_collision (e : Early c f s) (i : c.first = true) (present : asset c ∈ s.direct0) :
    MptEndpoint.check c f s = (-290,s) := by
  simp [MptEndpoint.check,early_iff.mpr e,i,present]

theorem last_collision (e : Early c f s) (i : c.first = true → asset c ∉ s.direct0)
    (j : c.last = true) (present : asset c ∈ s.direct1) :
    MptEndpoint.check c f s = (-290,MptEndpoint.first c s) := by
  simp only [MptEndpoint.check,early_iff.mpr e,Ne,not_true_eq_false,if_false,
    if_neg (show ¬(c.first = true ∧ asset c ∈ s.direct0) from fun h => i h.1 h.2),
    if_pos (And.intro j present)]

theorem failure (no : early c f s ≠ 0) :
    MptEndpoint.check c f s = (early c f s,s) := by rw [MptEndpoint.check,if_pos no]

end XRPL.MptEndpointCheck
