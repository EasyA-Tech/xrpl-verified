import DirectIouBound

/-! At unit quality, the direct step transfers exactly the lesser of
    available funds and the request. This includes the crossing override. -/
namespace XRPL.DirectIouParity
open DirectIou DirectIouRun DirectIouQuote
open IouAmount (Config Amount signum lt Normal zero)
open IouAmountOrder (units lt_iff)

def Parity (c : Context) (f : Facts) := ∀ d dir, qualities c f d dir = (one,one)
def plain (m : Amount) (d : Bool) : Cache := ⟨m,m,m,d⟩

variable {cfg : Config} {c : Context} {f : Facts} {d : Bool} {k n : Amount} {old : Cache}

theorem ordinary (p : f.prevQuality ≤ one) (i : quality c f true = one) (o : quality c f false = one)
    (fee : f.rate = one ∨ f.prevRev = false ∧ f.prevFwd = false) : Parity c f := by
  intro debt dir
  rcases fee with r|⟨r,s⟩ <;> cases debt <;> cases dir <;>
    simp_all [qualities,pair,Nat.max_eq_right p]

theorem crossing (h : c.crossing = true) (p : f.prevQuality ≤ one)
    (fee : f.prevRev = false ∧ f.prevFwd = false) : Parity c f :=
  ordinary p (DirectIouQuality.for_crossing h) (DirectIouQuality.for_crossing h) (.inr fee)

theorem reverse_exact (cost : qualities c f d false = (one,one))
    (cap : maxFlow cfg c f n = .ok (k,d)) (hk : Normal k) (hn : Normal n)
    (p : 0 < signum k) :
    reverse cfg c f n = .ok (send c (plain (lower k n) d)) :=
  (start cap).mpr (.inr ⟨p,_,reverse_iff.mp (by rw [cost];exact (at_parity hk hn cfg d).1),rfl⟩)

theorem forward_exact (cost : qualities c f d true = (one,one))
    (cap : maxFlow cfg c f old.moved = .ok (k,d)) (hk : Normal k) (hn : Normal n)
    (p : 0 < signum k) (h : lt old.pay (lower k n) = false) :
    forward cfg c f old n = .ok (send c (clamp old (plain (lower k n) d))) := by
  rw [proceed cap,visit]
  exact .inr ⟨p,plain (lower k n) d,_,forward_iff.mp (by rw [cost];exact (at_parity hk hn cfg d).2),
    DirectIouCache.retained h,rfl⟩

theorem replay (cost : qualities c f d true = (one,one))
    (cap : maxFlow cfg c f n = .ok (k,d)) (hk : Normal k) (hn : Normal n)
    (p : 0 < signum k) (le : lt k n = false) :
    forward cfg c f (plain n d) n = .ok (send c (plain n d)) ∧
    validate cfg c f (some (plain n d)) n = .ok (true,some (send c (plain n d))) := by
  have m : lower k n = n := by simp [lower,le]
  have quoted : offered cfg (qualities c f d true) d k n = .ok (plain n d) := by
    rw [cost]
    have z := (at_parity hk hn cfg d).2
    rw [m] at z
    exact z
  have cap' : maxFlow cfg c f (plain n d).moved = .ok (k,d) := cap
  have fw : forward cfg c f (plain n d) n = .ok (send c (plain n d)) :=
    (proceed cap').trans (visit.mpr (.inr ⟨p,_,_,forward_iff.mp quoted,
      DirectIouCache.steady cfg _,rfl⟩))
  refine ⟨fw,(diagnostic cap').mpr ⟨fw,?_⟩⟩
  simp [valid,le,plain,send,StepNear.same]

theorem stable (parity : Parity c f) (cap : maxFlow cfg c f n = .ok (k,d))
    (hk : Normal k) (hn : Normal n) (p : 0 < signum k)
    (ordinary : c.crossing = false ∨ c.last = false) :
    let a := plain (lower k n) d
    reverse cfg c f n = .ok (send c a) ∧
    forward cfg c f a a.pay = .ok (send c a) ∧
    validate cfg c f (some a) a.pay = .ok (true,some (send c a)) := by
  have cap' : maxFlow cfg c f (lower k n) = .ok (k,d) :=
    (DirectIouQuality.ordinary ordinary).mpr ((DirectIouQuality.ordinary ordinary).mp cap)
  obtain ⟨legal,le⟩ := inside hk hn
  exact ⟨reverse_exact (parity d false) cap hk hn p,replay (parity d true) cap' hk legal p le⟩

theorem final_cross (cross : c.crossing = true) (last : c.last = true)
    (noFee : f.prevRev = false ∧ f.prevFwd = false)
    (hn : Normal n) (p : 0 < signum n) :
    let a := plain n false
    reverse cfg c f n = .ok (send c a) ∧
    forward cfg c f a n = .ok (send c a) ∧
    validate cfg c f (some a) n = .ok (true,some (send c a)) := by
  have no (dir : Bool) : qualities c f false dir = (one,one) := by
    cases dir <;> simp [qualities,pair,noFee,cross,last,quality]
  have cap := DirectIouQuality.cap (cfg:=cfg) (x:=n) (f:=f) cross last
  have le : lt n n = false := by rw [← Bool.not_eq_true,lt_iff hn hn];exact Int.lt_irrefl _
  have rev := reverse_exact (no false) cap hn hn p
  rw [show lower n n = n by simp [lower,le]] at rev
  exact ⟨rev,replay (no true) cap hn hn p le⟩

end XRPL.DirectIouParity
