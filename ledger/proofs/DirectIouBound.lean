import DirectIouErrors

/-! Normalized cache values and source-to-destination liquidity bounds.
    Units are integer multiples of 10^(-96). -/
namespace XRPL.DirectIouBound
open DirectIou DirectIouRun DirectIouQuote
open IouAmount (Config Amount signum lt Normal zero)
open IouAmountOrder (units lt_iff)

def Legal (f : Facts) := Normal f.owed ∧ Normal f.limit

def Bound (k : Amount) (c : Context) (d : Bool) (z : Result) :=
  Good z.cache ∧ z.cache.redeems = d ∧
    z.issuer = (if d then c.dst else c.src) ∧
    units z.cache.moved ≤ max 0 (units k) ∧
    (z.sent = none ↔ signum k ≤ 0) ∧
    (0 < signum k → z.sent = some z.cache.moved)

variable {cfg : Config} {c : Context} {f : Facts} {old a z : Cache}
  {k n x y : Amount} {d : Bool} {v : Result}

theorem positive : 0 < signum x ↔ 0 < units x := by
  rw [(IouAmountOrder.sign x).2.1]
  unfold signum
  (repeat' split) <;> omega

theorem whole (h : Normal x) (p : 0 < signum x) : Whole x :=
  ⟨h,Int.le_of_lt ((IouAmountOrder.sign x).2.1.mp (positive.mp p))⟩

theorem max_normal (h : Legal f) (request : Normal n)
    (ok : maxFlow cfg c f n = .ok (k,d)) : Normal k := by
  by_cases both : c.crossing = true ∧ c.last = true
  · rw [DirectIouQuality.cap both.1 both.2] at ok
    cases ok;exact request
  have no : c.crossing = false ∨ c.last = false := by
    cases a : c.crossing <;> simp_all
  rcases (DirectIouQuality.ordinary no).mp ok with ⟨_,rfl,_⟩|⟨_,sum,_⟩
  · exact h.1
  exact IouAmountLaw.add_normal h.2 h.1 sum

theorem choose (hx : Normal x) (hy : Normal y) :
    units (if lt x y then x else y) = min (units x) (units y) := minimum hx hy

theorem cache_law (prev : Good old) (next : Good a) (ok : adjust cfg old a = .ok z) :
    Good z ∧ z.redeems = a.redeems ∧ z.pay = a.pay ∧
    units z.moved ≤ units a.moved ∧ units z.get ≤ units a.get ∧
    (units a.pay ≤ units old.pay → units z.moved ≤ units old.moved ∧
        units z.get ≤ units old.get) := by
  obtain ⟨pay,dir,moved,get⟩ := DirectIouCache.written ok
  have good : Good z := by
    refine ⟨pay ▸ next.1,?_,?_⟩
    · rcases moved with h|h
      · exact h ▸ next.2.1
      exact h ▸ prev.2.1
    rcases get with h|h
    · exact h ▸ next.2.2
    exact h ▸ prev.2.2
  refine ⟨good,dir,pay,?_⟩
  rcases DirectIouCache.update.mp ok with ⟨up,rfl⟩|⟨_,rfl⟩
  · have lt := (lt_iff prev.1.1 good.1.1).mp up.1
    omega
  simp only [clamp,choose next.2.1.1 prev.2.1.1,choose next.2.2.1 prev.2.2.1]
  omega

theorem dry_bound (absent : signum k ≤ 0) (c : Context) (d : Bool) : Bound k c d (dry c d) := by
  have h : Whole zero := ⟨.inl rfl,by decide⟩
  refine ⟨⟨h,h,h⟩,rfl,rfl,?_,iff_of_true rfl absent,fun p => (Int.not_lt.mpr absent p).elim⟩
  change units zero ≤ _
  rw [IouAmountOrder.zero_units (show zero.mantissa = 0 from rfl)]
  omega

theorem live_bound (h : 0 < signum k) (good : Good a) (dir : a.redeems = d)
    (cap : units a.moved ≤ units k) (c : Context) : Bound k c d (send c a) := by
  subst d
  exact ⟨good,rfl,rfl,Int.le_trans cap (Int.le_max_right _ _),
    iff_of_false (by simp [send]) (Int.not_le.mpr h),fun _ => rfl⟩

theorem reverse_bound (h : Legal f) (request : Whole n)
    (capacity : maxFlow cfg c f n = .ok (k,d)) (ok : reverse cfg c f n = .ok v) :
    Bound k c d v := by
  rcases (start capacity).mp ok with ⟨empty,rfl⟩|⟨p,u,quote,rfl⟩
  · exact dry_bound empty c d
  obtain ⟨good,bound⟩ := reverse_good (whole (max_normal h request.1 capacity) p) request quote
  exact live_bound p good quote.1 bound c

theorem forward_bound (h : Legal f) (prev : Good old) (budget : Whole n)
    (capacity : maxFlow cfg c f old.moved = .ok (k,d)) (ok : forward cfg c f old n = .ok v) :
    Bound k c d v ∧ (units v.cache.pay ≤ units old.pay →
      units v.cache.moved ≤ units old.moved ∧ units v.cache.get ≤ units old.get) := by
  rw [proceed capacity,visit] at ok
  rcases ok with ⟨empty,rfl⟩|⟨p,u,val,offer,eq,rfl⟩
  · exact ⟨dry_bound empty c d,fun _ => ⟨nonneg prev.2.1,nonneg prev.2.2⟩⟩
  obtain ⟨good,bound⟩ := forward_good (whole (max_normal h prev.2.1.1 capacity) p) budget offer
  obtain ⟨next,dir,pay,le,_,lower⟩ := cache_law prev good eq
  exact ⟨live_bound p next (dir.trans offer.1) (Int.le_trans le bound) c,fun h => lower (pay ▸ h)⟩

theorem diagnostic (h : Legal f) (prev : Good old) (budget : Whole n)
    (capacity : maxFlow cfg c f old.moved = .ok (k,d)) (ok : forward cfg c f old n = .ok v) :
    validate cfg c f (some old) n = .ok (true,some v) ↔
    0 ≤ units k ∧ StepNear.eval StepNear.binary old.pay v.cache.pay = true ∧
      StepNear.eval StepNear.binary old.get v.cache.get = true := by
  obtain ⟨bound,_⟩ := forward_bound h prev budget capacity ok
  obtain ⟨good,_,_,le,_⟩ := bound
  have pos := nonneg good.2.1
  rw [DirectIouRun.diagnostic capacity,and_iff_right ok,eq_comm,agreement,
    StepNear.normalized prev.1.1 good.1.1,StepNear.normalized prev.2.2.1 good.2.2.1]
  apply and_congr_left
  intro _
  rw [← Bool.not_eq_true,lt_iff (max_normal h prev.2.1.1 capacity) good.2.1.1]
  omega

end XRPL.DirectIouBound
