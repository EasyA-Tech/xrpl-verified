import BookStep

/-! Exact limit requests and the source identity of a prepared callback. -/
namespace XRPL.BookStepLimits
open BookStep
open StepPolicy (one)
open Activation (Rules)
open AmendmentTable (featureMPTokensV2)
variable {r : Rules} {c : Context} {m : Math} {o : Offer} {a z : Call}
  {token : Bool} {limit n : Nat}

def Same (a z : Call) :=
  z.key = a.key ∧ z.inRate = a.inRate ∧ z.outRate = a.outRate

def Source (o : Offer) (i g : Nat) (z : Call) :=
  z.key = o.key ∧ z.inRate = i ∧ z.outRate = g

theorem cap_iff : cap c o n < n ↔
    c.book.previous = true ∧ o.owner ≠ c.book.input.issuer ∧ ∃ x, c.maxIn = some x ∧ x < n := by
  cases h : c.maxIn <;> by_cases prev : c.book.previous = true <;>
    by_cases own : o.owner = c.book.input.issuer <;> simp [cap,h,prev,own]
  omega

theorem cap_le (c : Context) (o : Offer) (n : Nat) : cap c o n ≤ n := by
  unfold cap
  split <;> omega

theorem offer_iff : limitOfferIn m token a limit = some z ↔
    ∃ b g, m.limitIn a.offer limit false = some b ∧
      m.ratio b.get a.outRate one token = some g ∧
      z = {a with offer := b,step := {a.step with get := b.get},gives := g,limited := true} := by
  simp only [limitOfferIn,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨b,x,g,y,h⟩
    exact ⟨b,g,x,y,h.symm⟩
  · rintro ⟨b,g,x,y,h⟩
    exact ⟨b,x,g,y,h.symm⟩

theorem in_iff (hit : limit < a.step.pay) :
    limitStepIn m token a limit = some z ↔ ∃ x,
      m.ratio limit one a.inRate false = some x ∧
      limitOfferIn m token {a with step := {a.step with pay := limit}} x = some z := by
  simp only [limitStepIn,hit,if_true,Option.bind_eq_bind,Option.bind_eq_some]

theorem out_iff (hit : limit < a.step.get) :
    limitStepOut m token a limit = some z ↔
      ∃ g net cost, m.ratio limit a.outRate one token = some g ∧
        m.limitOut a.offer limit true = some net ∧ m.ratio net.pay a.inRate one true = some cost ∧
        z = {a with offer := net,step := ⟨cost,limit⟩,gives := g} := by
  simp only [limitStepOut,hit,if_true,Option.bind_eq_bind,
    Option.bind_eq_some,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨g,x,net,y,cost,t,h⟩
    exact ⟨g,net,cost,x,y,t,h.symm⟩
  · rintro ⟨g,net,cost,x,y,t,h⟩
    exact ⟨g,x,net,y,cost,t,h.symm⟩

theorem offer (hit : limitOfferIn m token a limit = some z) :
    Same a z ∧ z.limited = true ∧ z.step.get = z.offer.get ∧ z.step.pay = a.step.pay := by
  obtain ⟨_,_,_,_,rfl⟩ := offer_iff.mp hit
  exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem input (hit : limitStepIn m token a limit = some z) :
    Same a z ∧ z.step.pay = min limit a.step.pay ∧
    (limit < a.step.pay → z.limited = true ∧ z.step.get = z.offer.get) := by
  by_cases small : limit < a.step.pay
  · obtain ⟨_,_,more⟩ := (in_iff small).mp hit
    obtain ⟨same,lim,output,eq⟩ := offer more
    exact ⟨same,eq.trans (Nat.min_eq_left (Nat.le_of_lt small)).symm,fun _ => ⟨lim,output⟩⟩
  · simp [limitStepIn,small] at hit
    subst z
    exact ⟨⟨rfl,rfl,rfl⟩,(Nat.min_eq_right (Nat.le_of_not_lt small)).symm,
      fun h => (small h).elim⟩

theorem output (hit : limitStepOut m token a limit = some z) :
    Same a z ∧ z.step.get = min limit a.step.get ∧ z.limited = a.limited := by
  by_cases small : limit < a.step.get
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := (out_iff small).mp hit
    exact ⟨⟨rfl,rfl,rfl⟩,(Nat.min_eq_left (Nat.le_of_lt small)).symm,rfl⟩
  · simp [limitStepOut,small] at hit
    subst z
    exact ⟨⟨rfl,rfl,rfl⟩,(Nat.min_eq_right (Nat.le_of_not_lt small)).symm,rfl⟩

theorem no_supply (token : c.book.input.token = true) (other : o.owner ≠ c.book.input.issuer)
    (first : c.book.previous = false) (empty : o.available = 0) :
    limitInput c m o a = some .stop := by simp [limitInput,token,other,first,empty]

theorem issuer (owner : o.owner = c.book.input.issuer) :
    limitInput c m o a = some (.offer a) := by simp [limitInput,owner]

theorem limited (ok : limitInput c m o a = some (.offer z)) :
    Same a z ∧ (c.book.input.token = true → o.owner ≠ c.book.input.issuer →
      c.book.previous = false → 0 < o.available ∧ z.step.pay ≤ o.available) := by
  have defaultCase (eq : a = z) : Same a z := by subst z;exact ⟨rfl,rfl,rfl⟩
  unfold limitInput at ok
  split at ok
  · next cond =>
    split at ok
    · split at ok
      · simp at ok
      next space =>
        cases h : limitStepIn m c.book.output.token a o.available with
        | none => simp [h] at ok
        | some out =>
          simp [h] at ok
          subst z
          obtain ⟨same,low,_⟩ := input h
          exact ⟨same,fun _ _ _ => ⟨by omega,by omega⟩⟩
    next prior =>
      have seen : c.book.previous = true := by simpa using prior
      refine ⟨?_,by simp [seen]⟩
      split at ok
      · next max =>
        split at ok
        · simp at ok
          exact (offer ok).1
        · exact defaultCase (Action.offer.inj (Option.some.inj ok))
      · exact defaultCase (Action.offer.inj (Option.some.inj ok))
  next no =>
    exact ⟨defaultCase (Action.offer.inj (Option.some.inj ok)),
      fun yes other => (no (by simp [yes,other])).elim⟩

theorem clip_source {i g funds : Nat} (h : clipped r c m o i g funds = some (.offer z)) :
    Source o i g z := by
  simp only [clipped,Option.bind_eq_bind,Option.bind_eq_some] at h
  obtain ⟨out,_,net,_,cost,_,h⟩ := h
  split at h
  · simp at h
  · cases tok : c.book.output.token <;>
      simp only [tok,if_true,if_false,Bool.false_eq_true,Option.bind_eq_some] at h
    all_goals
      obtain ⟨_,_,_,_,pass⟩ := h
      exact (limited pass).1

theorem prepared (h : prepare r c m o = some (.offer z)) :
    Source o (charges c o).1 (charges c o).2 z := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some] at h
  obtain ⟨cost,_,h⟩ := h
  split at h
  · split at h
    · contradiction
    · exact clip_source h
  · split at h
    · exact clip_source h
    · exact (limited h).1

end XRPL.BookStepLimits
