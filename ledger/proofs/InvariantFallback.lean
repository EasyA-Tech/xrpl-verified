import InvariantDispatch

/-! Outer invariant routing in Transactor.cpp. Reset codes, fees, journal
    observations, metadata sizes and view flags are inputs at their call sites. -/
namespace XRPL.InvariantFallback
open InvariantDispatch

/-- Observations of the actual reset on the original view. -/
structure Reset where
  result : Int
  fee : Int
  tests : Pass

/-- Only setup and decision data. The input fee is already selected for the
    tentative result, including any processPersistentChanges adjustment. -/
structure Entry where
  code : Int
  fee : Int
  canApply : Bool

def special (r : Int) : Bool := r == 145 || r == 150 || r == 169 || r == 148

def persist (code : Int) (reset : Reset) : Entry :=
  let k := if reset.result = 0 then code else reset.result
  ⟨k,reset.fee,decide (100 ≤ k)⟩

def enter (result fee : Int) (changes : Nat) (failHard retry : Bool) (reset : Reset) : Entry :=
  let code := if changes > 5200 then 145 else result
  if 100 ≤ code ∧ failHard then ⟨code,fee,false⟩
  else if special code || (decide (100 ≤ code) && !retry) then persist code reset
  else ⟨code,fee,result == 0⟩

theorem entry_legal (result fee : Int) (changes : Nat) (failHard retry : Bool) (reset : Reset) :
    let x := enter result fee changes failHard retry reset
    x.canApply = true → Allowed x.code := by
  simp only [enter,Allowed]
  split
  · cases failHard <;> simp [special,persist] <;> omega
  split
  · simp
  split
  · simp [persist] <;> omega
  simp
  omega

theorem no_claim_hard {result fee : Int} {n : Nat} (retry : Bool) (reset : Reset)
    (tec : 100 ≤ result ∨ n > 5200) : (enter result fee n true retry reset).canApply = false := by
  simp only [enter]
  split <;> simp_all <;> split <;> simp_all <;> omega

theorem persist_even_retry (fee : Int) (reset : Reset) (n : Nat) (k : Int)
    (sz : n ≤ 5200) (sp : special k = true) :
    enter k fee n false true reset = persist k reset := by
  simp [enter,sp,Nat.not_lt.mpr sz]

structure Candidate where
  code : Int
  fee : Int
  scope : Option Scope
  tests : Pass

def Certified (a : Candidate) : Prop :=
  ∃ scope, a.scope = some scope ∧ Allowed a.code ∧ Correct scope a.tests

def Unchecked (a : Candidate) : Prop := a.scope = none ∧ 100 ≤ a.code

/-- The release returns a failed reset immediately, before a second pass. -/
def resetToFeeClaim (code : Int) (z : Reset) : Candidate :=
  if z.result ≠ 0 then ⟨z.result,z.fee,none,z.tests⟩
  else
    let checked := check .protocolOnly code z.tests
    ⟨if checked ≠ code then -182 else code,z.fee,some .protocolOnly,z.tests⟩

def firstPass (e : Entry) (p : Pass) (soft : Reset) : Candidate :=
  let code := check .full e.code p
  if code = 147 then resetToFeeClaim 147 soft
  else ⟨code,e.fee,some .full,p⟩

variable {e : Entry} {p : Pass} {soft size : Reset} {code : Int}

theorem failed_reset (code : Int) (z : Reset) (bad : z.result ≠ 0) :
    resetToFeeClaim code z = ⟨z.result,z.fee,none,z.tests⟩ := by
  simp [resetToFeeClaim,bad]

theorem reset_success (input : Allowed code) (z : Reset) (ok : z.result = 0) :
    (resetToFeeClaim code z).code = code ↔ Correct .protocolOnly z.tests := by
  have ne := Ne.symm (allowed_ne input)
  by_cases yes : Correct .protocolOnly z.tests
  · simp [resetToFeeClaim,ok,yes,(legal_iff input).mpr yes]
  have bad : check .protocolOnly code z.tests ≠ code := mt (legal_iff input).mp yes
  simp [resetToFeeClaim,ok,bad,ne,yes]

theorem reset_failure (input : Allowed code) (z : Reset) (ok : z.result = 0)
    (no : ¬ Correct .protocolOnly z.tests) :
    resetToFeeClaim code z = ⟨-182,z.fee,some .protocolOnly,z.tests⟩ := by
  have bad : check .protocolOnly code z.tests ≠ code := mt (legal_iff input).mp no
  simp [resetToFeeClaim,ok,bad]

theorem reset_certified (input : Allowed code) (z : Reset)
    (eligible : Allowed (resetToFeeClaim code z).code) :
    Certified (resetToFeeClaim code z) ∨ (Unchecked (resetToFeeClaim code z) ∧ 100 ≤ z.result) := by
  by_cases ok : z.result = 0
  · left
    by_cases pass : Correct .protocolOnly z.tests
    · exact ⟨.protocolOnly,by simp [resetToFeeClaim,ok],eligible,
        by simpa [resetToFeeClaim,ok] using pass⟩
    rw [reset_failure input z ok pass] at eligible
    simp [Allowed] at eligible
  · right
    rw [failed_reset _ _ ok] at eligible ⊢
    simp [Allowed,ok,Unchecked] at eligible ⊢
    exact eligible

theorem reset_used (input : Allowed e.code) :
    check .full e.code p = 147 ↔
      (Correct .full p ∧ e.code = 147) ∨ (¬ Correct .full p ∧ e.code ≠ 147) :=
  soft_iff input

theorem normal_failure (input : Allowed e.code) (distinct : e.code ≠ 147)
    (bad : ¬ Correct .full p) (soft : Reset) :
    firstPass e p soft = resetToFeeClaim 147 soft := by
  have yes := (soft_iff (scope := .full) (p := p) input).mpr (.inr ⟨bad,distinct⟩)
  simp [firstPass,yes]

theorem repeated_failure (same : e.code = 147) (bad : ¬ Correct .full p) (soft : Reset) :
    firstPass e p soft = ⟨-182,e.fee,some .full,p⟩ := by
  simp [firstPass,failure_code bad,same,failCode]

theorem already_soft (same : e.code = 147) (good : Correct .full p) (soft : Reset) :
    firstPass e p soft = resetToFeeClaim 147 soft := by
  have pass := (unchanged .full e.code p).mpr (.inl good)
  simp [firstPass,pass.trans same]

theorem first_certified (input : Allowed e.code)
    (eligible : Allowed (firstPass e p soft).code) :
    Certified (firstPass e p soft) ∨ (Unchecked (firstPass e p soft) ∧ 100 ≤ soft.result) := by
  by_cases rerun : check .full e.code p = 147
  · have eq : firstPass e p soft = resetToFeeClaim 147 soft := by simp [firstPass,rerun]
    rw [eq] at eligible ⊢
    exact reset_certified (Or.inr (by decide)) _ eligible
  left
  have eq : firstPass e p soft = ⟨check .full e.code p,e.fee,some .full,p⟩ := by
    simp [firstPass,rerun]
  rw [eq] at eligible ⊢
  refine ⟨.full,rfl,eligible,?_⟩
  by_cases pass : Correct .full p
  · exact pass
  by_cases same : e.code = 147
  · have no := (hard_iff (scope := .full) (p := p) input).mpr ⟨pass,same⟩
    simp [no,Allowed] at eligible
  exact False.elim (rerun ((soft_iff input).mpr (.inr ⟨pass,same⟩)))

structure Config where
  tests : Pass
  invariantReset : Reset
  metadataReset : Reset
  firstLarge : Bool
  secondLarge : Bool
  openView : Bool
  dry : Bool

inductive Outcome where
  | exclude (code : Int)
  | negative
  | dryRun (a : Candidate)
  | applied (a : Candidate)

def Outcome.burn (openView : Bool) : Outcome → Int
  | .applied a => if openView then 0 else a.fee
  | _ => 0

def finish (dry : Bool) (a : Candidate) :=
  if dry then Outcome.dryRun a else Outcome.applied a

def afterApply (f : Config) (a : Candidate) : Outcome :=
  if f.firstLarge then
    let b := resetToFeeClaim 145 f.metadataReset
    if b.code ≠ 145 then .exclude b.code
    else if f.secondLarge then .exclude (-181)
    else finish f.dry b
  else finish f.dry a

def checked (e : Entry) (f : Config) := firstPass e f.tests f.invariantReset

def run (e : Entry) (f : Config) : Outcome :=
  if !e.canApply then .exclude e.code
  else
    let a := checked e f
    if a.code ≠ 0 ∧ a.code < 100 then .exclude a.code
    else if a.fee < 0 then .negative
    else afterApply f a

variable {f : Config} {a b : Candidate}

theorem finish_iff (dry : Bool) (a b : Candidate) :
    finish dry a = .applied b ↔ dry = false ∧ b = a := by
  cases dry <;> simp [finish,eq_comm]

theorem after_iff :
    afterApply f a = .applied b ↔ f.dry = false ∧
      ((f.firstLarge = false ∧ b = a) ∨
       (f.firstLarge = true ∧ (resetToFeeClaim 145 f.metadataReset).code = 145 ∧
        f.secondLarge = false ∧ b = resetToFeeClaim 145 f.metadataReset)) := by
  cases l : f.firstLarge
  · simp [afterApply,l,finish_iff]
  cases ll : f.secondLarge <;>
    by_cases eq : (resetToFeeClaim 145 f.metadataReset).code = 145 <;>
    simp [afterApply,l,ll,eq,finish_iff]

theorem applied_iff :
    run e f = .applied b ↔ e.canApply = true ∧ Allowed (checked e f).code ∧
      0 ≤ (checked e f).fee ∧ f.dry = false ∧
      ((f.firstLarge = false ∧ b = checked e f) ∨
       (f.firstLarge = true ∧ (resetToFeeClaim 145 f.metadataReset).code = 145 ∧
        f.secondLarge = false ∧ b = resetToFeeClaim 145 f.metadataReset)) := by
  rw [← after_iff]
  cases eligible : e.canApply
  · simp [run,eligible]
  by_cases bad : (checked e f).code ≠ 0 ∧ (checked e f).code < 100
  · have no : ¬ Allowed (checked e f).code := by unfold Allowed; omega
    simp [run,eligible,bad,no]
  have ok : Allowed (checked e f).code := by unfold Allowed; omega
  by_cases neg : (checked e f).fee < 0 <;> simp [run,eligible,bad,ok,neg] <;> omega

theorem dry_excludes (dry : f.dry = true) : run e f ≠ .applied b := by
  intro h
  simp [applied_iff,dry] at h

theorem two_large (one : f.firstLarge = true) (two : f.secondLarge = true)
    (meta : (resetToFeeClaim 145 f.metadataReset).code = 145) :
    afterApply f a = .exclude (-181) := by
  simp [afterApply,one,two,meta]

theorem second_failure (one : f.firstLarge = true) (success : f.metadataReset.result = 0)
    (bad : ¬ Correct .protocolOnly f.metadataReset.tests) :
    afterApply f a = .exclude (-182) := by
  have err := reset_failure (code := 145) (Or.inr (by decide)) f.metadataReset success bad
  simp [afterApply,one,err]

theorem first_failure (applyOK : e.canApply = true) (soft : check .full e.code f.tests = 147)
    (success : f.invariantReset.result = 0)
    (bad : ¬ Correct .protocolOnly f.invariantReset.tests) :
    run e f = .exclude (-182) := by
  have err := reset_failure (code := 147) (Or.inr (by decide)) f.invariantReset success bad
  simp [run,applyOK,checked,firstPass,soft,err]

theorem commit_alternatives (valid : Allowed e.code) (posted : run e f = .applied b) :
    Certified b ∨ (Unchecked b ∧
      (100 ≤ f.invariantReset.result ∨ f.metadataReset.result = 145)) := by
  obtain ⟨_,ok,_,_,kept|retry⟩ := applied_iff.mp posted
  · rw [kept.2]
    rcases first_certified (soft := f.invariantReset) (p := f.tests) valid ok with yes|⟨u,h⟩
    · exact .inl yes
    · exact .inr ⟨u,.inl h⟩
  · obtain ⟨_,code,_,eq⟩ := retry
    rw [eq]
    have eligible : Allowed (resetToFeeClaim 145 f.metadataReset).code := by
      rw [code]
      exact .inr (by decide)
    rcases reset_certified (Or.inr (by decide)) _ eligible with yes|⟨u,h⟩
    · exact .inl yes
    · have ne : f.metadataReset.result ≠ 0 := by omega
      rw [failed_reset _ _ ne] at code
      exact .inr ⟨u,.inr code⟩

/-- A failed reset is assumed to provide a nonclaimable error. -/
def ResetSafe (f : Config) : Prop :=
  f.invariantReset.result < 100 ∧ f.metadataReset.result < 100

theorem certified (valid : Allowed e.code) (safe : ResetSafe f)
    (posted : run e f = .applied b) : Certified b := by
  rcases commit_alternatives valid posted with yes|⟨_,bad⟩
  · exact yes
  unfold ResetSafe at safe
  omega

theorem accounting (valid : Allowed e.code) (safe : ResetSafe f)
    (posted : run e f = .applied b) :
    b.tests.finalize .TransactionFeeCheck = some true ∧
    b.tests.finalize .XRPBalanceChecks = some true ∧
    b.tests.finalize .XRPNotCreated = some true ∧
    b.tests.finalize .AccountRootsDeletedClean = some true := by
  obtain ⟨scope,_,legal,ok⟩ := certified valid safe posted
  have h := (legal_iff legal).mpr ok
  obtain ⟨x,y,z⟩ := mandatory (allowed_ne legal) h
  exact ⟨x,y,z,mandatory_clean (allowed_ne legal) h⟩

theorem fee_once (posted : run e f = .applied b) :
    (run e f).burn f.openView = if f.openView then 0 else b.fee := by
  rw [posted]
  rfl

theorem applied_checks (result fee : Int) (changes : Nat) (failHard retry : Bool)
    (reset : Reset) (f : Config) (b : Candidate) (safe : ResetSafe f)
    (posted : run (enter result fee changes failHard retry reset) f = .applied b) :
    Certified b := by
  have ok := (applied_iff.mp posted).1
  exact certified (entry_legal result fee changes failHard retry reset ok) safe posted

/-- Invocation sequence including failed invariant checks, excluding failed
    resets which return before dispatching the reduced journal. -/
def protocolRecheck (attempt : Bool) (z : Reset) :=
  if attempt && z.result == 0 then [Scope.protocolOnly] else []

def metadataReached (e : Entry) (f : Config) : Bool :=
  let a := checked e f
  e.canApply && (a.code == 0 || decide (100 ≤ a.code)) && decide (0 ≤ a.fee) && f.firstLarge

def scopes (e : Entry) (f : Config) : List Scope :=
  if e.canApply then
    .full :: (protocolRecheck (check .full e.code f.tests == 147) f.invariantReset ++
      protocolRecheck (metadataReached e f) f.metadataReset)
  else []

theorem scope_paths (e : Entry) (f : Config) :
    scopes e f ∈ [[],[.full],[.full,.protocolOnly],[.full,.protocolOnly,.protocolOnly]] := by
  unfold scopes protocolRecheck
  split
  · split <;> split <;> simp
  · simp

theorem initial (e : Entry) (f : Config) :
    (scopes e f).head? = some .full ↔ e.canApply = true := by
  cases h : e.canApply <;> simp [scopes,h]

theorem triple (e : Entry) (f : Config) :
    (scopes e f).length = 3 ↔ e.canApply = true ∧
      check .full e.code f.tests = 147 ∧ f.invariantReset.result = 0 ∧
      metadataReached e f = true ∧ f.metadataReset.result = 0 := by
  cases h : e.canApply
  · simp [scopes,h]
  simp only [scopes,h,if_true,protocolRecheck,true_and]
  split <;> split <;> simp_all [and_assoc] <;> simp_all

theorem outcome_soft (input : Allowed e.code) (eligible : e.canApply = true)
    (not147 : e.code ≠ 147) (failed : ¬ Correct .full f.tests)
    (restored : f.invariantReset.result = 0) (feeOK : 0 ≤ f.invariantReset.fee)
    (fits : f.firstLarge = false) (live : f.dry = false) :
    run e f = .applied ⟨147,f.invariantReset.fee,some .protocolOnly,f.invariantReset.tests⟩ ↔
      Correct .protocolOnly f.invariantReset.tests := by
  have soft := (soft_iff (scope := .full) (p := f.tests) input).mpr (.inr ⟨failed,not147⟩)
  by_cases good : Correct .protocolOnly f.invariantReset.tests
  · have law := (legal_iff (result := 147) (Or.inr (by decide))).mpr good
    simp [good,run,eligible,checked,firstPass,soft,resetToFeeClaim,restored,law,
      Int.not_lt.mpr feeOK,afterApply,fits,finish,live]
  simp [good,first_failure eligible soft restored good]

theorem outcome_size (eligible : e.canApply = true)
    (ready : Allowed (checked e f).code) (feeOK : 0 ≤ (checked e f).fee)
    (large : f.firstLarge = true) (fits : f.secondLarge = false)
    (restored : f.metadataReset.result = 0) (live : f.dry = false) :
    run e f = .applied ⟨145,f.metadataReset.fee,some .protocolOnly,f.metadataReset.tests⟩ ↔
      Correct .protocolOnly f.metadataReset.tests := by
  have retry := reset_success (code := 145) (Or.inr (by decide)) f.metadataReset restored
  rw [applied_iff,retry]
  by_cases good : Correct .protocolOnly f.metadataReset.tests
  · have law := (legal_iff (result := 145) (Or.inr (by decide))).mpr good
    simp [good,eligible,ready,feeOK,large,fits,live,resetToFeeClaim,restored,law]
  simp [good,large]

theorem keep_original (eligible : e.canApply = true)
    (input : Allowed e.code) (distinct : e.code ≠ 147) (feeOK : 0 ≤ e.fee)
    (fits : f.firstLarge = false) (live : f.dry = false)
    (good : Correct .full f.tests) :
    run e f = .applied ⟨e.code,e.fee,some .full,f.tests⟩ := by
  rw [applied_iff]
  simp [eligible,checked,firstPass,(legal_iff input).mpr good,distinct,feeOK,input,fits,live]

theorem certified_scope (valid : Allowed e.code) (safe : ResetSafe f)
    (posted : run e f = .applied b) :
    (b.scope = some .full ∧ b.code = e.code ∧ b.fee = e.fee ∧
      b.tests = f.tests ∧ Correct .full f.tests) ∨
    (b.scope = some .protocolOnly ∧ (b.code = 147 ∨ b.code = 145) ∧
      Correct .protocolOnly b.tests) := by
  have cert := certified valid safe posted
  obtain ⟨_,_,_,_,kept|retry⟩ := applied_iff.mp posted
  · rw [kept.2] at cert ⊢
    unfold checked firstPass at cert ⊢
    simp only at cert ⊢
    split
    · right
      rename_i invoked
      rw [if_pos invoked] at cert
      unfold resetToFeeClaim at cert ⊢
      by_cases ok : f.invariantReset.result = 0
      · have good : Correct .protocolOnly f.invariantReset.tests := by
          obtain ⟨sc,hsc,_,pass⟩ := cert
          simp [ok] at hsc pass
          subst sc
          exact pass
        simp [ok,(legal_iff (result := 147) (Or.inr (by decide))).mpr good,good]
      simp [ok,Certified] at cert
    · left
      rename_i skip
      rw [if_neg skip] at cert
      obtain ⟨sc,hsc,_,pass⟩ := cert
      simp at hsc
      subst sc
      exact ⟨rfl,(legal_iff valid).mpr pass,rfl,rfl,pass⟩
  · right
    rw [retry.2.2.2] at cert ⊢
    have legal := retry.2.1
    obtain ⟨sc,hsc,_,pass⟩ := cert
    unfold resetToFeeClaim at hsc
    by_cases ok : f.metadataReset.result = 0
    · simp [ok] at hsc
      subst sc
      exact ⟨by simp [resetToFeeClaim,ok],.inr legal,pass⟩
    simp [ok] at hsc

theorem hard_impossible (input : Allowed code) (n : code ≠ 147) (scope : Scope) (p : Pass) :
    check scope code p ≠ -182 := by
  intro h
  exact n (((hard_iff input).mp h).2)

theorem full_or_soft (input : Allowed code) (n : code ≠ 147) (p : Pass) :
    check .full code p = if verdict .full p = some true then code else 147 := by
  simp [check,failCode,n,allowed_ne input]

theorem successful_reset_checked (input : Allowed code) (z : Reset) (safe : z.result < 100)
    (claim : 100 ≤ code) :
    (resetToFeeClaim code z).code = code ↔ z.result = 0 ∧ Correct .protocolOnly z.tests := by
  by_cases ok : z.result = 0
  · simp [ok,reset_success input z ok]
  rw [failed_reset _ _ ok]
  simp [ok]
  omega

def passing : Pass := standard 0
def throwing : Pass := {entries := 0, beginOK := false}

def specimen : Config :=
  {tests := throwing, invariantReset := ⟨0,8,passing⟩, metadataReset := ⟨0,8,passing⟩,
   firstLarge := true, secondLarge := false, openView := false, dry := false}

def demo : Entry := ⟨0,10,true⟩

theorem three_pass_sample :
    scopes demo specimen = [.full,.protocolOnly,.protocolOnly] ∧
    (run demo specimen).burn false = 8 ∧
    (run demo {specimen with secondLarge := true}).burn false = 0 := by
  decide

theorem indistinguishable_code :
    let original := {demo with code := 145}
    let f := {specimen with tests := passing,firstLarge := false}
    let g := {f with firstLarge := true}
    run original f = .applied ⟨145,10,some .full,passing⟩ ∧
    run original g = .applied ⟨145,8,some .protocolOnly,passing⟩ := by
  exact ⟨rfl,rfl⟩

end XRPL.InvariantFallback
