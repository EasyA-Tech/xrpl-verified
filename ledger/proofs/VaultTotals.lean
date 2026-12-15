import VaultBalance

/-! Movement, matching scale, and reconciliation for a vault transfer. -/
namespace XRPL.VaultTotals
open VaultData VaultMath VaultDelta VaultJournal
open FreezeLines (ID)

def coarsest (m : Math) (a : Asset) (x y : Int) := max (scale m a y) (scale m a x)

def selected (c : Context) (a b : Vault) (d : Delta) :=
  let m := c.env.math
  if fix32 c then scale m b.asset b.total .nearest
  else
    let t := coarsest m b.asset a.total b.total
    let l := coarsest m b.asset a.available b.available
    let g := max t l
    max (d.scale.getD g) g

def localScale (n : Int) (d : Delta) := max n (d.scale.getD 80)

structure Movement where
  exact : Int
  rounded : Int
  scale : Int

def movement (c : Context) (a b : Vault) (d : Delta) :=
  let n := selected c a b d
  Movement.mk d.value (round c.env.math b.asset d.value n) n

def used (b : Vault) (p : Movement) := if b.fixed then p.exact else p.rounded

def altered (m : Math) (a : Asset) (s old newValue : Int) :=
  round m a (m.sub newValue old) s

def totals (c : Context) (a b : Vault) (p : Movement) :=
  let m := c.env.math
  let add (x y : Int) :=
    close m b.asset (fix34 c) p.scale (altered m b.asset p.scale x y) p.rounded
  (b.fixed || add a.total b.total) &&
  (if b.fixed then m.sub b.available a.available == p.exact else add a.available b.available)

def matchShares (c : Context) (s : Scan) (v : Vault) (id : ID) (mint : Bool) :=
  (deltaShares c s v id).any fun x =>
    (if mint then decide (0 < x.value) else decide (x.value < 0)) &&
    (deltaShares c s v v.pseudo).any fun y => y.value != 0 && -y.value == x.value

def Paired (c : Context) (s : Scan) (v : Vault) (id : ID) (mint : Bool) :=
  ∃ x y, deltaShares c s v id = some x ∧ deltaShares c s v v.pseudo = some y ∧
    (if mint then 0 < x.value else x.value < 0) ∧ x.value + y.value = 0

variable {c : Context} {s : Scan} {a b : Vault} {d : Delta} {id : ID}
  {p : Movement} {mint : Bool}

theorem posterior (now : fix32 c = true) :
    selected c a b d = scale c.env.math b.asset b.total .nearest := by simp [selected,now]

theorem previous (thenRule : fix32 c = false) :
    scale c.env.math b.asset b.total ≤ selected c a b d ∧
    scale c.env.math b.asset a.total ≤ selected c a b d ∧
    scale c.env.math b.asset b.available ≤ selected c a b d ∧
    scale c.env.math b.asset a.available ≤ selected c a b d ∧
    ∀ n ∈ d.scale, n ≤ selected c a b d := by
  cases h : d.scale <;> simp [selected,thenRule,h,coarsest] <;> omega

theorem modern (f : b.fixed = true) :
    totals c a b p = true ↔ c.env.math.sub b.available a.available = p.exact := by
  simp [totals,f]

theorem traditional (f : b.fixed = false) :
    totals c a b p = true ↔
    close c.env.math b.asset (fix34 c) p.scale
      (altered c.env.math b.asset p.scale a.total b.total) p.rounded = true ∧
    close c.env.math b.asset (fix34 c) p.scale
      (altered c.env.math b.asset p.scale a.available b.available) p.rounded = true := by
  simp [totals,f]

theorem paired : matchShares c s b id mint = true ↔ Paired c s b id mint := by
  cases u : deltaShares c s b id <;> cases v : deltaShares c s b b.pseudo <;>
    cases mint <;> simp [matchShares,Paired,u,v] <;> omega

theorem different (ok : matchShares c s b id mint = true) : id ≠ b.pseudo := by
  obtain ⟨x,y,eq,eq',sign,pair⟩ := paired.mp ok
  rintro rfl
  have hx := Option.some.inj (eq.symm.trans eq')
  subst y
  split at sign <;> omega

theorem liability (ok : matchShares c s b id mint = true) :
    ∃ q, s.changes (c.hash (MPTIndex.issueInput b.share)) = some q ∧
      (if mint then q.value < 0 else 0 < q.value) := by
  obtain ⟨x,y,_,eq,sign,pair⟩ := paired.mp ok
  rw [deltaShares,self] at eq
  refine ⟨y,eq,?_⟩
  cases mint <;> simp at sign ⊢ <;> omega

structure Exact (m : Math) (asset : Asset) : Prop where
  integral : VaultMath.integral asset = true
  cast : ∀ n, m.cast .ambient asset n = n
  sub : ∀ x y, m.sub x y = x - y
  add : ∀ x y, m.add .ambient x y = x + y

theorem simple (h : Exact c.env.math b.asset) (n scale : Int) :
    round c.env.math b.asset n scale = n :=
  (quantized (m := c.env.math) (x := n) (s := scale) h.integral .ambient).1.trans (h.cast n)

theorem signed (h : Exact c.env.math b.asset) (a : Vault) (d : Delta) :
    (movement c a b d).rounded = d.value ∧ used b (movement c a b d) = d.value := by
  simp [movement,used,simple h]

theorem reconciled (h : Exact c.env.math b.asset) :
    totals c a b (movement c a b d) = true ↔
      b.available = a.available + d.value ∧ (b.fixed = false → b.total = a.total + d.value) := by
  cases f : b.fixed
  · rw [traditional f,(VaultMath.exact (.inr h.integral)).1,(VaultMath.exact (.inr h.integral)).1]
    simp [altered,h.sub,simple h,(signed h a d).1]
    omega
  rw [modern f,h.sub,movement]
  simp
  omega

end XRPL.VaultTotals
