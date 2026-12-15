import MptEndpointCache

/-! Reverse selection, forward use of liquidity and exact replay at one rate. -/
namespace XRPL.MptEndpointRun
open MptEndpoint MptEndpointCache MptEndpointAmount

def proposed (c : Context) (f : Facts) (n : Nat) : Cache :=
  let x := limit c f n
  ⟨ceil x (rate c f false),x,x,(maxFlow c f).2⟩

variable {c : Context} {f : Facts} {old : Cache} {n : Nat}

theorem empty (h : (maxFlow c f).1 ≤ 0) (old : Cache) (n : Nat) :
    reverse c f n = dry (maxFlow c f).2 ∧ forward c f old n = dry (maxFlow c f).2 := by
  simp [reverse,forward,h]

theorem funded (h : 0 < (maxFlow c f).1) (n : Nat) :
    reverse c f n = sendWithCreate c f (proposed c f n) := by
  simp [reverse,proposed,Int.not_le.mpr h]

theorem paid (h : 0 < (maxFlow c f).1) (yes : Open c f) (n : Nat) :
    (reverse c f n).cache = proposed c f n ∧ (reverse c f n).sent = some (limit c f n) := by
  rw [funded h,accepted yes];exact ⟨rfl,rfl⟩

theorem reverse_bound (rateOk : one ≤ f.rate) (c : Context) (n : Nat) :
    let z := (reverse c f n).cache
    z.pay ≤ ceiling ∧ Linked z ∧ z.get ≤ n ∧ z.get ≤ (maxFlow c f).1.toNat ∧
      z.redeems = (maxFlow c f).2 ∧ (z.get ≠ 0 → Open c f) := by
  by_cases h : 0 < (maxFlow c f).1
  · rw [funded h]
    obtain ⟨pay,_,out,d,link,live⟩ := outcome c f (proposed c f n)
    obtain ⟨request,supply,safe⟩ := fits (rate_bound rateOk c false) n
    exact ⟨Nat.le_trans pay safe,link rfl,Nat.le_trans out request,Nat.le_trans out supply,d,live⟩
  · rw [(empty (Int.not_lt.mp h) (clear false) n).1]
    simp [dry,clear,Linked]

theorem used {a : Cache} (h : 0 < (maxFlow c f).1)
    (eq : quote (maxFlow c f).1.toNat n (rate c f true) (maxFlow c f).2 = some a) :
    forward c f old n = sendWithCreate c f (adjust old a f.wide) := by
  rw [forward]
  dsimp only
  rw [if_neg (Int.not_le.mpr h),eq]
  rfl

theorem forward_bound (rateOk : one ≤ f.rate) (fit : n ≤ ceiling) (c : Context) (old : Cache) :
    let z := (forward c f old n).cache
    z.pay ≤ n ∧ z.get ≤ floor n (rate c f true) ∧ z.get ≤ (maxFlow c f).1.toNat ∧
      z.redeems = (maxFlow c f).2 ∧ (Linked old → Linked z) ∧
      (n ≤ old.pay → z.get ≤ old.get) ∧ (z.get ≠ 0 → Open c f) := by
  by_cases h : 0 < (maxFlow c f).1
  · obtain ⟨q,eq,pay,link,get,d,_⟩ := safe (rate_bound rateOk c true) fit
      (maxFlow c f).1.toNat (maxFlow c f).2
    rw [used h eq]
    obtain ⟨a,b,_,g,co⟩ := cache old q f.wide
    obtain ⟨p,_,out,dir,saved,live⟩ := outcome c f (adjust old q f.wide)
    have le := Nat.le_trans out g
    rw [get] at le
    refine ⟨Nat.le_trans p (Nat.le_trans (Nat.le_of_eq a) pay),Nat.le_trans le (Nat.min_le_right _ _),
      Nat.le_trans le (Nat.min_le_left _ _),dir.trans (b.trans d),fun h => saved (co h link.symm),?_,live⟩
    exact fun within => Nat.le_trans out (monotone (Nat.le_trans pay within)).2
  · rw [(empty (Int.not_lt.mp h) old n).2]
    simp [dry,clear,Linked]

theorem exact_quote (ok : one ≤ f.rate) (c : Context) (n : Nat)
    (same : rate c f true = rate c f false) :
    let a := proposed c f n
    quote (maxFlow c f).1.toNat a.pay (rate c f true) (maxFlow c f).2 = some a := by
  have r := rate_bound ok c false
  obtain ⟨_,funds,fit⟩ := fits r n
  rw [same]
  have room := replay r (limit c f n)
  dsimp only [proposed]
  rw [no_limit r fit (Nat.le_trans (Nat.le_of_eq room) funds),room]

theorem replayed (h : 0 < (maxFlow c f).1) (yes : Open c f) (ok : one ≤ f.rate)
    (same : rate c f true = rate c f false) (n : Nat) :
    let old := (reverse c f n).cache
    forward c f old old.pay = reverse c f n := by
  rw [(paid h yes n).1,funded h]
  dsimp only
  rw [used h (exact_quote ok c n same),unchanged]

theorem valid_iff :
    (validate c f (some old) n).1 = true ↔
    let z := (forward c f old n).cache
    (z.moved : Int) ≤ (maxFlow c f).1 ∧ old.pay = z.pay ∧ old.get = z.get := by
  simp [validate,and_assoc]

theorem validated (h : 0 < (maxFlow c f).1) (yes : Open c f) (ok : one ≤ f.rate)
    (same : rate c f true = rate c f false) (n : Nat) :
    let old := (reverse c f n).cache
    (validate c f (some old) old.pay).1 = true := by
  apply valid_iff.mpr
  rw [replayed h yes ok same]
  have room := (reverse_bound ok c n).2.2.2.1
  have eq := (reverse_bound ok c n).2.1
  unfold Linked at eq
  exact ⟨by omega,rfl,rfl⟩

end XRPL.MptEndpointRun
