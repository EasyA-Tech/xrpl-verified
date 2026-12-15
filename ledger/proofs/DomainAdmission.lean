import CredentialPolicy

/-! Matching reads use the declared (account, issuer, type) keys. -/
namespace XRPL.DomainAdmission
open CredentialPolicy

abbrev Requirement := Nat × List Nat

structure Domain where
  owner : Nat
  required : List Requirement

structure View where
  now : Time
  domain : Option Domain
  read : Nat → Requirement → Option Row

def rows (v : View) (a : Nat) (d : Domain) := d.required.filterMap (v.read a)
def live (t : Time) (c : Row) := !expired t c && c.accepted

def scanDomain (t : Time) (stale : Bool) : List Row → Int
  | [] => if stale then 148 else 134
  | c :: cs =>
    if expired t c then scanDomain t true cs
    else if c.accepted then 0 else scanDomain t stale cs

def domainCode (v : View) (a : Nat) : Int :=
  match v.domain with
  | none => 160
  | some d => scanDomain v.now false (rows v a d)

def legacy (v : View) (a : Nat) (fix32 zeroID : Bool) : Bool :=
  if fix32 && zeroID then false else
    v.domain.any fun d => d.owner == a || (rows v a d).any (live v.now)

def current (v : View) (a : Nat) : Bool :=
  v.domain.any fun d => d.owner == a || domainCode v a == 0 || domainCode v a == 148

def remains (t : Time) (cs : List Row) := cs.filter fun c => !expired t c

/-- Normal cleanup with no directory or count errors. -/
def verify (t : Time) (cs : List Row) : Int :=
  if (remains t cs).any Row.accepted then 0
  else if cs.any (expired t) then 148 else 139

def applyCode (v : View) (a : Nat) : Int :=
  match v.domain with
  | none => 144
  | some d => if d.owner = a then 0 else verify v.now (rows v a d)

def applyPair (v : View) (a b : Nat) : Int :=
  let src := applyCode v a
  let dst := if a = b then src else applyCode v b
  if src ≠ 0 then src else dst

variable {t : Time} {cs : List Row} {a b : Nat} {d : Domain} {v : View}

theorem scan_formula (t : Time) (cs : List Row) (stale : Bool) :
    scanDomain t stale cs =
      if cs.any (live t) then 0 else if stale || cs.any (expired t) then 148 else 134 := by
  induction cs generalizing stale with
  | nil => simp [scanDomain]
  | cons x xs ih =>
    cases e : expired t x <;> cases f : x.accepted <;>
      simp [scanDomain,ih,live,e,f]

theorem removed (t : Time) (cs : List Row) (c : Row) :
    c ∈ remains t cs ↔ c ∈ cs ∧ (∀ e, c.expiry = some e → t.val ≤ e.val) := by
  simp [remains,Bool.eq_false_iff,expiry_iff]

theorem preserved (t : Time) (cs : List Row) :
    (remains t cs).any Row.accepted = cs.any (live t) := by
  apply Bool.eq_iff_iff.mpr
  simp [remains,List.any_eq_true,live,and_assoc]

theorem no_live_lost (t : Time) (cs : List Row) :
    verify t cs = 0 ↔ scanDomain t false cs = 0 := by
  rw [verify,preserved,scan_formula]
  cases cs.any (live t) <;> cases cs.any (expired t) <;> decide

theorem expired_only (t : Time) (cs : List Row) :
    verify t cs = 148 ↔ scanDomain t false cs = 148 := by
  rw [verify,preserved,scan_formula]
  cases cs.any (live t) <;> cases cs.any (expired t) <;> decide

def Member (v : View) (a : Nat) : Prop :=
  ∃ d, v.domain = some d ∧ (d.owner = a ∨
    ∃ k ∈ d.required, ∃ c, v.read a k = some c ∧ live v.now c = true)

theorem old_member (fix32 zeroID : Bool) :
    legacy v a fix32 zeroID = true ↔
    (fix32 = true → zeroID = false) ∧ Member v a := by
  have guard : (fix32 = false ∨ zeroID = false) ↔ (fix32 = true → zeroID = false) := by
    cases fix32 <;> cases zeroID <;> decide
  cases dom : v.domain with
  | none => simp [legacy,Member,dom]
  | some d =>
    simp [legacy,Member,dom,guard,List.any_eq_true,rows,List.mem_filterMap,-List.any_filterMap]
    intro _
    apply or_congr_right
    constructor
    · rintro ⟨c,⟨k,l,mem,r⟩,ok⟩
      exact ⟨k,l,mem,c,r,ok⟩
    rintro ⟨k,l,mem,c,r,ok⟩
    exact ⟨c,⟨k,l,mem,r⟩,ok⟩

theorem exact_member : applyCode v a = 0 ↔ Member v a := by
  rw [← show legacy v a false false = true ↔ Member v a by simp [old_member]]
  cases h : v.domain with
  | none => simp [applyCode,h,legacy]
  | some dom =>
    by_cases owner : dom.owner = a
    · simp [applyCode,h,legacy,owner]
    simp [applyCode,legacy,h,owner,no_live_lost,scan_formula,CommonStages.ite_eq_iff]

theorem suppressed : current v a = true ↔ applyCode v a = 0 ∨ applyCode v a = 148 := by
  cases h : v.domain with
  | none => simp [applyCode,current,h]
  | some dom =>
    by_cases owner : dom.owner = a
    · simp [current,applyCode,h,owner]
    simp [current,applyCode,h,owner,no_live_lost,expired_only,domainCode]

theorem apply_pair : applyPair v a b = 0 ↔ Member v a ∧ Member v b := by
  rw [← exact_member,← exact_member]
  by_cases h : a = b <;> simp [applyPair,h,CommonStages.ite_eq_iff]

theorem reachable (ok : applyPair v a b = 0) :
    current v a = true ∧ current v b = true := by
  obtain ⟨left,right⟩ := apply_pair.mp ok
  exact ⟨suppressed.mpr (Or.inl (exact_member.mpr left)),
    suppressed.mpr (Or.inl (exact_member.mpr right))⟩

theorem deferred (left : current v a = true) (right : current v b = true) :
    applyPair v a b = 0 ∨ applyPair v a b = 148 := by
  rw [suppressed] at left right
  unfold applyPair
  dsimp only
  split
  · exact left
  split <;> omega

end XRPL.DomainAdmission
