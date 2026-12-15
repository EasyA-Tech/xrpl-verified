import FreezePolicy

/-! Acceptance for TransfersNotFrozen after all ordered callbacks. -/
namespace XRPL.FreezeTransfers
open FreezeLines FreezeGroups FreezePolicy
open InvariantCleanup (target)
open Activation (Rules)

abbrev Env := FreezePolicy.Context

def matchRoot (i : ID) (x : Row) := target x.1 == 97 && x.2.account.id == i

def issuer (e : Env) (xs : List Row) (i : ID) : Option Account :=
  match xs.find? (matchRoot i) with
  | some x => some x.2.account
  | none => e.lookup i

def validate (r : Rules) (tx : Nat) (e : Env) (a : Account) (g : Changes) : Bool :=
  if groupingFix r && !g.hasIssuer then true
  else if g.receivers.isEmpty || g.senders.isEmpty then true
  else (g.senders ++ g.receivers).all (allow r tx e a)

def group (r : Rules) (tx : Nat) (e : Env) (xs : List Row) (ls : List Leg) (b : Leg) : Bool :=
  match issuer e xs b.endpoint with
  | none => !enforce r
  | some a => validate r tx e a (collect ls (key b))

def check (r : Rules) (tx : Nat) (e : Env) (xs : List Row) : Bool :=
  let ls := legs xs
  (heads ls).all (group r tx e xs ls)

def Required (r : Rules) (ls : List Leg) (k : Issue) : Prop :=
  (groupingFix r = true → ∃ z ∈ ls, key z = k ∧ z.owes = true) ∧
  (∃ z ∈ ls, key z = k ∧ z.sender = false) ∧
  (∃ z ∈ ls, key z = k ∧ z.sender = true)

def Safe (r : Rules) (tx : Nat) (e : Env) (a : Account) (ls : List Leg) (k : Issue) : Prop :=
  Required r ls k → ∀ z ∈ ls, key z = k → frozen a z = true →
    privilege r tx a z.line = true ∨ exempt r tx e z.line = true

variable {r : Rules} {tx : Nat} {e : Env} {xs : List Row} {ls : List Leg}
  {a : Account} {b z : Leg} {k : Issue} {i : ID}

theorem issuer_cache (us vs : List Row) (x : Row) (acct : target x.1 = 97)
    (fresh : ∀ y ∈ us, target y.1 = 97 → y.2.account.id ≠ x.2.account.id) :
    issuer e (us ++ x :: vs) x.2.account.id = some x.2.account := by
  have h : (us ++ x :: vs).find? (matchRoot x.2.account.id) = some x := by
    apply List.find?_eq_some_iff_append.mpr
    exact ⟨by simp [matchRoot,acct],us,vs,rfl,by
      intro y hy
      by_cases tag : target y.1 = 97
      · simp [matchRoot,tag,fresh y hy tag]
      · simp [matchRoot,tag]⟩
  simp [issuer,h]

theorem issuer_fallback (miss : ∀ y ∈ xs, target y.1 = 97 → y.2.account.id ≠ i) :
    issuer e xs i = e.lookup i := by
  have empty : xs.find? (matchRoot i) = none := List.find?_eq_none.mpr
    (by simpa [matchRoot] using miss)
  simp [issuer,empty]

theorem issuer_missing :
    issuer e xs i = none ↔ e.lookup i = none ∧
      ∀ y ∈ xs, target y.1 = 97 → y.2.account.id ≠ i := by
  have miss : xs.find? (matchRoot i) = none ↔
      ∀ y ∈ xs, target y.1 = 97 → y.2.account.id ≠ i := by
    simp [List.find?_eq_none,matchRoot]
  rw [← miss,issuer]
  cases xs.find? (matchRoot i) <;> simp

theorem required_iff :
    Required r ls k ↔
      (groupingFix r = true → (collect ls k).hasIssuer = true) ∧
      (collect ls k).receivers.isEmpty = false ∧ (collect ls k).senders.isEmpty = false := by
  simp only [Required,has_issuer,List.isEmpty_eq_false_iff_exists_mem,mem_receivers,mem_senders]

theorem validate_controls (g : Changes) :
    validate r tx e a g = true ↔
      ((groupingFix r = true → g.hasIssuer = true) ∧
        g.receivers.isEmpty = false ∧ g.senders.isEmpty = false) →
      (g.senders ++ g.receivers).all (allow r tx e a) = true := by
  unfold validate
  cases groupingFix r <;> cases g.hasIssuer <;> cases g.receivers.isEmpty <;>
    cases g.senders.isEmpty <;> simp

theorem validate_iff :
    validate r tx e a (collect ls k) = true ↔ enforce r = true → Safe r tx e a ls k := by
  rw [validate_controls,← required_iff,List.all_eq_true]
  constructor
  · intro h en need y mem eq
    exact allow_iff.mp (h need y (mem_vectors.mpr ⟨mem,eq⟩)) en
  · intro h need y hm
    obtain ⟨mem,eq⟩ := mem_vectors.mp hm
    exact allow_iff.mpr fun en => h en need y mem eq

theorem group_iff :
    group r tx e xs ls b = true ↔ enforce r = true → ∃ a,
      issuer e xs b.endpoint = some a ∧ Safe r tx e a ls (key b) := by
  unfold group
  cases issuer e xs b.endpoint <;> simp [validate_iff]

theorem group_acceptance {order : List Leg} (traversal : order.Perm (heads ls)) :
    order.all (group r tx e xs ls) = true ↔ enforce r = true →
      ∀ h, First ls h → ∃ a, issuer e xs h.endpoint = some a ∧ Safe r tx e a ls (key h) := by
  simp only [List.all_eq_true,traversal.mem_iff]
  constructor
  · intro h en b hb
    exact group_iff.mp (h b (head_iff.mpr hb)) en
  · intro h b hb
    exact group_iff.mpr fun en => h en b (head_iff.mp hb)

theorem check_iff :
    check r tx e xs = true ↔ enforce r = true →
      ∀ h, First (legs xs) h → ∃ a, issuer e xs h.endpoint = some a ∧
        Safe r tx e a (legs xs) (key h) :=
  group_acceptance (List.Perm.refl _)

def observed (r : Rules) (tx : Nat) (e : Env) (log : List (Row × Signs)) : Bool :=
  let ls := signLegs log
  (heads ls).all (group r tx e (log.map Prod.fst) ls)

theorem observed_iff {log : List (Row × Signs)} :
    observed r tx e log = true ↔ enforce r = true →
      ∀ h, First (signLegs log) h → ∃ a, issuer e (log.map Prod.fst) h.endpoint = some a ∧
        Safe r tx e a (signLegs log) (key h) :=
  group_acceptance (List.Perm.refl _)

theorem observed_check {log : List (Row × Signs)} (align : ∀ p ∈ log, Aligned p.1 p.2) :
    observed r tx e log = check r tx e (log.map Prod.fst) := by
  unfold observed check
  rw [observed_projection align]

theorem disabled (off : enforce r = false) : check r tx e xs = true := by
  simp [check_iff,off]

theorem no_changes (no : ∀ x ∈ xs, ¬Changed x) : check r tx e xs = true := by
  have nil : legs xs = [] := by
    by_cases h : legs xs = []
    · exact h
    obtain ⟨y,mem⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨x,m,c,_⟩ := mem_legs.mp mem
    exact False.elim (no x m c)
  simp [check,nil,heads]

theorem no_lines (no : lines xs = []) : check r tx e xs = true := by
  apply no_changes
  intro x hx chg
  have m : x.2.line ∈ lines xs := line_iff.mpr ⟨x,hx,chg.1,rfl⟩
  simp [no] at m

theorem issuer_guarantee (h : check r tx e xs = true) (onRule : enforce r = true)
    (mem : z ∈ legs xs) (issued : z.line.currency ≠ 0) :
    ∃ a, issuer e xs z.endpoint = some a ∧ Safe r tx e a (legs xs) (key z) := by
  obtain ⟨b,hb,hk⟩ := head_exists mem
  have endpoint : b.endpoint = z.endpoint :=
    (same_key.mp hk).2.resolve_left (fun eq => issued ((same_key.mp hk).1.symm.trans eq))
  rw [← endpoint,← hk]
  exact check_iff.mp h onRule b (head_iff.mp hb)

theorem both_accounts (h : check r tx e xs = true) (onRule : enforce r = true)
    (x : Row) (mem : x ∈ xs) (chg : Changed x) (issued : x.2.line.currency ≠ 0) :
    (∃ a, issuer e xs x.2.line.high = some a) ∧ (∃ a, issuer e xs x.2.line.low = some a) := by
  have high : highLeg x ∈ legs xs := mem_legs.mpr ⟨x,mem,chg,Or.inl rfl⟩
  have low : lowLeg x ∈ legs xs := mem_legs.mpr ⟨x,mem,chg,Or.inr rfl⟩
  obtain ⟨a,ha,_⟩ := issuer_guarantee h onRule high issued
  obtain ⟨b,hb,_⟩ := issuer_guarantee h onRule low issued
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

theorem movement (h : check r tx e xs = true) (onRule : enforce r = true)
    (mem : z ∈ legs xs) (issued : z.line.currency ≠ 0)
    (need : Required r (legs xs) (key z)) (found : issuer e xs z.endpoint = some a) :
    allow r tx e a z = true := by
  obtain ⟨j,hj,safe⟩ := issuer_guarantee h onRule mem issued
  cases Option.some.inj (hj.symm.trans found)
  exact allow_iff.mpr fun _ => safe need z mem rfl

theorem ordinary_movement (h : check r tx e xs = true) (onRule : enforce r = true)
    (claw : tx ≠ 31) (loan : tx ≠ 82) (mem : z ∈ legs xs) (issued : z.line.currency ≠ 0)
    (need : Required r (legs xs) (key z)) (found : issuer e xs z.endpoint = some a) :
    global a = false ∧ deep a z.line = false ∧ (z.sender = true → ordinary a z.line = false) :=
  (ordinary_tx onRule claw loan).mp (movement h onRule mem issued need found)

/-- Under the correspondence between the limit and balance currencies, the
    all-lines NoXRPTrustLines result supplies the key non-degeneracy condition. -/
theorem issued_of_limits (hx : noXRP true xs = true) (mem : z ∈ legs xs)
    (coherent : z.line.lowAsset = some z.line.currency ∨
                z.line.highAsset = some z.line.currency) : z.line.currency ≠ 0 := by
  have hm : z.line ∈ lines xs := by
    obtain ⟨x,memx,hc,hz⟩ := mem_legs.mp mem
    exact line_iff.mpr ⟨x,memx,hc.1,by rcases hz with rfl | rfl <;> rfl⟩
  obtain ⟨lo,hi⟩ := noXRP_iff.mp hx z.line hm
  intro h
  rw [h] at coherent
  exact coherent.elim lo hi

theorem per_leg_iff (issued : ∀ z ∈ legs xs, z.line.currency ≠ 0) :
    check r tx e xs = true ↔ enforce r = true →
      ∀ z ∈ legs xs, ∃ a, issuer e xs z.endpoint = some a ∧
        Safe r tx e a (legs xs) (key z) := by
  constructor
  · exact fun h en y mem => issuer_guarantee h en mem (issued y mem)
  · intro h
    refine check_iff.mpr fun en b hb => h en b ?_
    obtain ⟨us,vs,eq,_⟩ := hb
    simp [eq]

theorem ordinary_iff (onRule : enforce r = true) (claw : tx ≠ 31) (loan : tx ≠ 82)
    (issued : ∀ z ∈ legs xs, z.line.currency ≠ 0) :
    check r tx e xs = true ↔ ∀ z ∈ legs xs, ∃ a, issuer e xs z.endpoint = some a ∧
      (Required r (legs xs) (key z) → global a = false ∧ deep a z.line = false ∧
        (z.sender = true → ordinary a z.line = false)) := by
  constructor
  · intro h y hy
    obtain ⟨j,hj,_⟩ := issuer_guarantee h onRule hy (issued y hy)
    exact ⟨j,hj,fun need => ordinary_movement h onRule claw loan hy (issued y hy) need hj⟩
  · intro h
    refine (per_leg_iff issued).mpr fun _ y hy => ?_
    obtain ⟨j,hj,_⟩ := h y hy
    refine ⟨j,hj,?_⟩
    intro req w hw eq f
    have endp := (same_key.mp eq).2.resolve_left (issued w hw)
    obtain ⟨i,hi,safe⟩ := h w hw
    rw [endp,hj] at hi
    cases Option.some.inj hi
    rw [eq] at safe
    have off := unfrozen_iff.mpr (safe req)
    exact False.elim (by rw [off] at f; contradiction)

theorem changed_rules {r' : Rules} (h : check r tx e xs = true)
    (deepRule : enforce r' = true → enforce r = true)
    (over : overrideFix r = true → overrideFix r' = true)
    (grouping : groupingFix r = true → groupingFix r' = true) :
    check r' tx e xs = true := by
  refine check_iff.mpr ?_
  intro en b hb
  obtain ⟨j,hj,safe⟩ := check_iff.mp h (deepRule en) b hb
  refine ⟨j,hj,?_⟩
  intro need y hy eq fr
  have req : Required r (legs xs) (key b) := ⟨fun hg => need.1 (grouping hg),need.2⟩
  rcases safe req y hy eq fr with priv | exc
  · obtain ⟨t,p⟩ := privilege_iff.mp priv
    exact Or.inl (privilege_iff.mpr ⟨t,p.imp_left over⟩)
  · obtain ⟨t,fl,o,w⟩ := exempt_iff.mp exc
    exact Or.inr (exempt_iff.mpr ⟨t,fl,over o,w⟩)

theorem post_fix_clawback (onRule : enforce r = true) (fix : overrideFix r = true) :
    check r 31 e xs = true ↔ ∀ b, First (legs xs) b → ∃ a, issuer e xs b.endpoint = some a := by
  rw [check_iff]
  constructor
  · intro h b hb
    obtain ⟨j,hj,_⟩ := h onRule b hb
    exact ⟨j,hj⟩
  · intro h en b hb
    obtain ⟨j,hj⟩ := h b hb
    exact ⟨j,hj,fun _ _ _ _ fr => allow_iff.mp (clawback_fixed fix) en fr⟩

end XRPL.FreezeTransfers
