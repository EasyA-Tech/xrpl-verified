import CheckLedger

/-! Per-key conservation across arbitrary check-specific operations. -/
namespace XRPL.CheckTrace
open SHAMap CheckRules CheckLedger
open RootCodec (Row)

inductive Action where
  | issue (ctx : Context) (d : Draft) (beforeFee : Int) (pseudo : Bool) (dp op : Option Nat)
  | collect (ctx : Context) (q : Request)
  | revoke (ctx : Context) (actor : Nat) (k : Key)

def id (h : Hash) : Action → Key
  | .issue _ d _ _ _ _ => key h d
  | .collect _ q => q.id
  | .revoke _ _ k => k

def attempt (h : Hash) (s : Ledger) : Action → Attempt
  | .issue ctx d pre pseudo dp op => create h ctx s d pre pseudo dp op
  | .collect ctx q => cash ctx s q
  | .revoke ctx actor k => cancel ctx s actor k

def run (h : Hash) (s : Ledger) (a : Action) := commit s (attempt h s a)

def tag : Action → Nat
  | .issue .. => 16
  | .collect .. => 17
  | .revoke .. => 18

def units (s : Ledger) (k : Key) : Nat := if (s.checks k).isSome then 1 else 0

def hit (h : Hash) (s : Ledger) (a : Action) (k : Key) (t : Nat) : Nat :=
  if TreeUpdate.sameKey k (id h a) && tag a == t && (attempt h s a).code == 0 then 1 else 0

def final (h : Hash) (s : Ledger) : List Action → Ledger
  | [] => s
  | a :: as => final h (run h s a).state as

def count (h : Hash) (s : Ledger) (k : Key) (t : Nat) : List Action → Nat
  | [] => 0
  | a :: as => hit h s a k t + count h (run h s a).state k t as

/-- All attempted issue keys. A failed create occupies no slot in the check table. -/
def issues (h : Hash) : List Action → List Key
  | [] => []
  | a :: as => if tag a = 16 then id h a :: issues h as else issues h as

def Fresh (h : Hash) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => (tag a = 16 → (attempt h s a).code = 0 → s.checks (id h a) = none) ∧
      Fresh h (run h s a).state as

theorem at_most_one (s : Ledger) (k : Key) : units s k ≤ 1 := by
  unfold units
  split <;> decide

theorem zero (s : Ledger) (k : Key) : units s k = 0 ↔ s.checks k = none := by
  cases eq : s.checks k <;> simp [units,eq]

theorem failed {h : Hash} {s : Ledger} {a : Action} (bad : (attempt h s a).code ≠ 0) :
    run h s a = ⟨(attempt h s a).code,s,0,none⟩ := atomic _ _ bad

theorem other (h : Hash) (s : Ledger) (a : Action) {k : Key} (ne : k ≠ id h a) :
    (run h s a).state.checks k = s.checks k ∧
      ∀ addr, (run h s a).state.dirs addr k = s.dirs addr k := by
  by_cases ok : (attempt h s a).code = 0
  · cases a with
    | issue ctx d pre pseudo dp op =>
      exact (create_effect (h := h) (ctx := ctx) (s := s) (d := d) (beforeFee := pre)
        (pseudo := pseudo) (dp := dp) (op := op) ok).2.1.2 k ne
    | collect ctx q =>
      simp only [attempt] at ok
      obtain ⟨c,x,_,found,src,_⟩ := (cash_ok ..).mp ok
      simp only [run,attempt,cash_effect found src ok]
      exact (remove_frame ..).2 k ne
    | revoke ctx actor j =>
      simp only [attempt] at ok
      obtain ⟨c,found,_⟩ := (cancel_ok ..).mp ok
      simp only [run,attempt,cancel_effect found ok]
      exact (remove_frame ..).2 k ne
  · rw [failed ok]
    exact ⟨rfl,fun _ => rfl⟩

theorem closes {h : Hash} {s : Ledger} {a : Action} (terminal : tag a ≠ 16)
    (ok : (attempt h s a).code = 0) :
    ∃ c, s.checks (id h a) = some c ∧ absent (run h s a).state (id h a) c := by
  cases a with
  | issue => exact False.elim (terminal rfl)
  | collect ctx q =>
    simp only [attempt] at ok
    obtain ⟨c,x,_,found,src,_⟩ := (cash_ok ..).mp ok
    simp only [run,attempt,cash_effect found src ok,id]
    exact ⟨c,found,remove_absent ..⟩
  | revoke ctx actor j =>
    simp only [attempt] at ok
    obtain ⟨c,found,_⟩ := (cancel_ok ..).mp ok
    simp only [run,attempt,cancel_effect found ok,id]
    exact ⟨c,found,remove_absent ..⟩

theorem opens {h : Hash} {s : Ledger} {a : Action} (creation : tag a = 16)
    (ok : (attempt h s a).code = 0) :
    ∃ c, linked (run h s a).state (id h a) c := by
  cases a with
  | issue ctx d pre pseudo dp op =>
    simp only [attempt] at ok
    exact ⟨_,(create_effect ok).1⟩
  | collect | revoke => simp [tag] at creation

theorem one_step (h : Hash) (s : Ledger) (a : Action) (k : Key)
    (fresh : tag a = 16 → (attempt h s a).code = 0 → s.checks (id h a) = none) :
    units s k + hit h s a k 16 =
      units (run h s a).state k + hit h s a k 17 + hit h s a k 18 := by
  by_cases eq : k = id h a
  · subst k
    by_cases ok : (attempt h s a).code = 0
    · by_cases cr : tag a = 16
      · obtain ⟨c,hc,_,_⟩ := opens cr ok
        simp [units,hc,fresh cr ok,hit,TreeUpdate.sameKey_iff,cr,ok]
      · obtain ⟨c,hc,erased,_,_⟩ := closes cr ok
        have tags : tag a = 17 ∨ tag a = 18 := by cases a <;> simp_all [tag]
        cases tags with
        | inl t | inr t => simp [units,hc,erased,hit,TreeUpdate.sameKey_iff,t,ok]
    · simp [hit,ok,failed ok]
  · simp [hit,TreeUpdate.sameKey_iff,eq,units,(other h s a eq).1]

theorem conservation (h : Hash) (s : Ledger) (k : Key) (as : List Action) (valid : Fresh h s as) :
    units s k + count h s k 16 as =
      units (final h s as) k + count h s k 17 as + count h s k 18 as := by
  induction as generalizing s with
  | nil => simp [count,final]
  | cons a tail ih =>
    rw [Fresh] at valid
    have one := one_step h s a k valid.1
    have rest := ih _ valid.2
    simp only [count,final]
    omega

theorem still_absent {h : Hash} {s : Ledger} {a : Action} {k : Key}
    (start : s.checks k = none) (skip : tag a = 16 → k ≠ id h a) :
    (run h s a).state.checks k = none := by
  by_cases eq : k = id h a
  · have term : tag a ≠ 16 := fun cr => skip cr eq
    by_cases ok : (attempt h s a).code = 0
    · obtain ⟨_,_,after,_,_⟩ := closes term ok
      exact eq.symm ▸ after
    · rw [failed ok]
      exact start
  · exact (other h s a eq).1.trans start

def Unique (h : Hash) (s : Ledger) (as : List Action) : Prop :=
  (issues h as).Nodup ∧ ∀ k, k ∈ issues h as → s.checks k = none

theorem tail_unique {h : Hash} {s : Ledger} {a : Action} {as : List Action}
    (good : Unique h s (a :: as)) : Unique h (run h s a).state as := by
  unfold Unique at *
  rw [issues] at good
  split at good
  · have nd := List.nodup_cons.mp good.1
    exact ⟨nd.2,fun k hk => still_absent (good.2 k (by simp [hk]))
      (fun _ eq => nd.1 (eq ▸ hk))⟩
  · rename_i no
    exact ⟨good.1,fun k hk => still_absent (good.2 k hk) (fun h => (no h).elim)⟩

theorem fresh_of_unique {h : Hash} {s : Ledger} {as : List Action}
    (good : Unique h s as) : Fresh h s as := by
  induction as generalizing s with
  | nil => exact True.intro
  | cons a tail ih =>
    rw [Fresh]
    exact ⟨fun cr _ => good.2 _ (by simp [issues,cr]),ih (tail_unique good)⟩

theorem not_issued {h : Hash} {k : Key} {as : List Action} (s : Ledger)
    (no : k ∉ issues h as) : count h s k 16 as = 0 := by
  induction as generalizing s with
  | nil => rfl
  | cons a tail ih =>
    rw [issues] at no
    split at no
    · have hd : k ≠ id h a ∧ k ∉ issues h tail := by simpa using no
      simp [count,ih _ hd.2,hit,TreeUpdate.sameKey_iff,hd.1]
    · rename_i rev
      simp [count,ih _ no,hit,rev]

theorem issue_bound {h : Hash} {as : List Action} (s : Ledger) (k : Key)
    (nd : (issues h as).Nodup) : count h s k 16 as ≤ 1 := by
  induction as generalizing s with
  | nil => exact Nat.zero_le _
  | cons a tail ih =>
    rw [issues] at nd
    split at nd
    · obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
      by_cases eq : k = id h a
      · subst k
        simp only [count,not_issued _ absent,Nat.add_zero,hit]
        split <;> decide
      · simpa [count,hit,TreeUpdate.sameKey_iff,eq] using ih (run h s a).state rest
    · rename_i rev
      simpa [count,hit,rev] using ih (run h s a).state nd

theorem single_use {h : Hash} {s : Ledger} {as : List Action} (k : Key)
    (good : Unique h s as) :
    units (final h s as) k + count h s k 17 as + count h s k 18 as ≤ 1 := by
  rw [← conservation _ _ _ _ (fresh_of_unique good)]
  by_cases mem : k ∈ issues h as
  · rw [(zero ..).mpr (good.2 k mem),Nat.zero_add]
    exact issue_bound s k good.1
  · rw [not_issued _ mem,Nat.add_zero]
    exact at_most_one .. 

theorem exclusive {h : Hash} {s : Ledger} {as : List Action} (k : Key)
    (good : Unique h s as) :
    (0 < count h s k 17 as → count h s k 18 as = 0) ∧
    (0 < count h s k 18 as → count h s k 17 as = 0) ∧
    (0 < count h s k 17 as + count h s k 18 as → (final h s as).checks k = none) := by
  have bound := single_use k good
  rw [← zero]
  omega

theorem no_new_checks {h : Hash} {as : List Action} (s : Ledger) (k : Key)
    (no : issues h as = []) :
    units (final h s as) k + count h s k 17 as + count h s k 18 as = units s k := by
  have good : Unique h s as := by simp [Unique,no]
  rw [← conservation _ _ _ _ (fresh_of_unique good),not_issued _ (by simp [no]),Nat.add_zero]

theorem missing_after {h : Hash} {s : Ledger} {a : Action} (terminal : tag a ≠ 16)
    (ok : (attempt h s a).code = 0) (ctx : Context) (actor : Nat) (q : Request)
    (k : q.id = id h a) (valid : cashFlight ctx.cleanup q = 0) :
    (cash ctx (run h s a).state q).code = 140 ∧
    (cancel ctx (run h s a).state actor q.id).code = 140 := by
  obtain ⟨c,_,abs,_,_⟩ := closes terminal ok
  rw [← k] at abs
  have keyOk := (key_flight ..).mpr ((cash_flight ..).mp valid).1
  simp [cash,cancel,abs,keyOk,valid,first]

theorem ext {s t : Ledger} (ac : s.accounts = t.accounts) (ch : s.checks = t.checks)
    (dr : s.dirs = t.dirs) : s = t := by
  cases s; cases t; simp_all

theorem undo (s : Ledger) (k : Key) (c : Check) (vacant : absent s k c) :
    remove (install s k c) k c 0 = s := by
  obtain ⟨check,owner,dest⟩ := vacant
  have ac : (remove (install s k c) k c 0).accounts = s.accounts := by
    funext a
    rw [cancel_accounts]
    by_cases hs : a = c.src
    · cases eq : s.accounts a <;> simp [install,hs] at eq ⊢ <;> simp [eq,opening]
    · simp [install,hs]
  have ch : (remove (install s k c) k c 0).checks = s.checks := by
    funext j
    by_cases eq : j = k
    · simp [remove,eq,put_same,check]
    · simp [remove,install,put_other _ eq]
  have dr : (remove (install s k c) k c 0).dirs = s.dirs := by
    funext a j
    by_cases eq : j = k
    · by_cases hs : a = c.src
      · simp [remove,eq,hs,put_same,owner]
      · by_cases hd : a = c.dst
        · simp [remove,eq,hd,put_same,dest]
        · simp [remove,install,hs,hd]
    · exact ((remove_frame (install s k c) k c 0).2 j eq).2 a |>.trans
        (((install_frame s k c).2 j eq).2 a)
  exact ext ac ch dr

theorem cancel_after_create {h : Hash} {ctx : Context} {s : Ledger} {d : Draft} {beforeFee : Int}
    {pseudo : Bool} {dp op : Option Nat} (ok : (create h ctx s d beforeFee pseudo dp op).code = 0)
    (vacant : absent s (key h d) (record d dp op)) (later : Context)
    (allowed : later.cleanup = true → key h d ≠ zeroDigest) :
    let v := (commit s (create h ctx s d beforeFee pseudo dp op)).state
    commit v (cancel later v d.src (key h d)) = ⟨0,s,0,none⟩ := by
  let v := (commit s (create h ctx s d beforeFee pseudo dp op)).state
  obtain ⟨found,owner,dest⟩ := (create_effect ok).1
  have wins : (cancel later v d.src (key h d)).code = 0 :=
    (cancel_ok ..).mpr ⟨_,found,allowed,Or.inr (Or.inl rfl),Or.inr dest,owner⟩
  dsimp only
  rw [cancel_effect found wins,applied _ _ ok]
  exact congrArg (fun t => Outcome.mk 0 t 0 none) (undo s _ _ vacant)

/-- Concrete branch witnesses with a fixed nonzero key and illustrative drops. -/
def fixtureHash : Hash := fun _ _ => 1
def clock (t : Nat) : Context := ⟨⟨100,50⟩,t,true⟩
def draft : Draft := { src := 1, dst := 2, seq := 1, sendMax := 80, expiration := some 100 }
def ticket : Key := key fixtureHash draft

def base : Ledger :=
  { accounts := fun a =>
      if a = 1 then some ⟨1,0,2,0,149,0,zeroDigest⟩
      else if a = 2 then some ⟨2,0,1,0,100,0,zeroDigest⟩ else none
    checks := fun _ => none
    dirs := fun _ _ => none }

def issue : Action := .issue (clock 90) draft 151 false (some 3) (some 5)
def issued : Ledger := (run fixtureHash base issue).state

def redeem (n : Int) (t := 99) : Action :=
  .collect (clock t) { actor := 2, id := ticket, amount := some n }

def minimum : Action :=
  .collect (clock 99) { actor := 2, id := ticket, deliverMin := some 30 }

def outsider (t : Nat) : Action := .revoke (clock t) 3 ticket

def balance (s : Ledger) (a : Nat) : Option Int := (s.accounts a).map (·.balance)
def owners (s : Ledger) (a : Nat) : Option Nat := (s.accounts a).map (·.owners)

theorem issue_witness :
    (run fixtureHash base issue).code = 0 ∧ issued.dirs 1 ticket = some 5 ∧
    issued.dirs 2 ticket = some 3 ∧ owners issued 1 = some 1 ∧ balance issued 1 = some 149 ∧
    (create fixtureHash (clock 90) base draft 149 false (some 3) (some 5)).code = 141 ∧
    (create fixtureHash (clock 90) base draft 151 false (some 3) none).code = 121 := by decide

theorem liquidity_witness :
    (run fixtureHash issued (redeem 51)).code = 101 ∧
    (run fixtureHash issued (redeem 50)).code = 104 ∧
    (run fixtureHash issued (redeem 49)).code = 0 ∧
    (run fixtureHash issued (redeem 49)).metadata = none := by decide

theorem minimum_witness :
    let out := run fixtureHash issued minimum
    out.code = 0 ∧ out.amount = 49 ∧ out.metadata = some 49 ∧
    balance out.state 1 = some 100 ∧ balance out.state 2 = some 149 ∧
    owners out.state 1 = some 0 ∧ units out.state ticket = 0 := by decide

theorem expiration_witness :
    (run fixtureHash issued (outsider 99)).code = 139 ∧
    (run fixtureHash issued (redeem 49 100)).code = 148 ∧
    (run fixtureHash issued (outsider 100)).code = 0 := by decide

theorem race_witness :
    let as := [issue,outsider 99,redeem 50,minimum,outsider 100]
    count fixtureHash base ticket 16 as = 1 ∧ count fixtureHash base ticket 17 as = 1 ∧
    count fixtureHash base ticket 18 as = 0 ∧ units (final fixtureHash base as) ticket = 0 := by decide

def drops (s : Ledger) (a : Nat) : Int := (balance s a).getD 0
def total (s : Ledger) (roster : List Nat) : Int := (roster.map (drops s)).sum

def contains (roster : List Nat) (s : Ledger) (a : Action) : Prop :=
  match a with
  | .collect ctx q => (cash ctx s q).code = 0 → ∀ c, s.checks q.id = some c →
      c.src ∈ roster ∧ c.dst ∈ roster
  | _ => True

def covers (h : Hash) (roster : List Nat) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => contains roster s a ∧ covers h roster (run h s a).state as

theorem same_total {s t : Ledger} (same : ∀ a, drops t a = drops s a) (roster : List Nat) :
    total t roster = total s roster := by
  rw [total,total,funext same]

theorem opened (s : Ledger) (k : Key) (c : Check) (a : Nat) :
    drops (install s k c) a = drops s a := by
  cases src : s.accounts a <;> simp [drops,balance,install,src,opening] <;>
    split <;> rfl

theorem cancelled (s : Ledger) (k : Key) (c : Check) (a : Nat) :
    drops (remove s k c 0) a = drops s a := by
  cases src : s.accounts a <;> simp [drops,balance,cancel_accounts,src] <;>
    split <;> rfl

theorem roster_change {s : Ledger} {k : Key} {c : Check} {x y : Row} (n : Int)
    (diff : c.src ≠ c.dst) (src : s.accounts c.src = some x) (dst : s.accounts c.dst = some y)
    (roster : List Nat) (nd : roster.Nodup) :
    total (remove s k c n) roster = total s roster +
      (if c.dst ∈ roster then n else 0) - (if c.src ∈ roster then n else 0) := by
  induction roster with
  | nil => simp [total]
  | cons a tail ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    specialize ih rest
    simp only [total,List.map_cons,List.sum_cons,List.mem_cons] at ih ⊢
    by_cases hs : c.src = a
    · subst a
      have loss : drops (remove s k c n) c.src = drops s c.src - n := by
        simp [drops,balance,(cash_accounts k n diff src dst).1,src,debit]
      simp only [loss,diff.symm,false_or,no,ite_true,ite_false,or_true,true_or]
      simp only [no,ite_false] at ih
      omega
    · by_cases hd : c.dst = a
      · subst a
        have gain : drops (remove s k c n) c.dst = drops s c.dst + n := by
          simp [drops,balance,(cash_accounts k n diff src dst).2,dst,credit]
        simp only [gain,diff,false_or,no,ite_true,ite_false,or_true,true_or]
        simp only [no,ite_false] at ih
        omega
      · have same : drops (remove s k c n) a = drops s a := by
          simp [drops,balance,remove,Ne.symm hs,Ne.symm hd]
        simp only [same,hs,hd,false_or]
        omega

theorem step_total (h : Hash) (s : Ledger) (a : Action) (roster : List Nat) (nd : roster.Nodup)
    (within : contains roster s a) : total (run h s a).state roster = total s roster := by
  by_cases ok : (attempt h s a).code = 0
  · cases a with
    | issue ctx d pre pseudo dp op =>
      rw [run,applied _ _ ok]
      exact same_total (opened s (key h d) (record d dp op)) _
    | revoke ctx actor j =>
      simp only [attempt] at ok
      obtain ⟨c,found,_⟩ := (cancel_ok ..).mp ok
      simp only [run,attempt,cancel_effect found ok]
      exact same_total (cancelled s j c) _
    | collect ctx q =>
      simp only [attempt] at ok
      obtain ⟨c,x,y,found,src,dst,_,claim,_⟩ := (cash_ok ..).mp ok
      have diff := ((cash_claim ..).mp claim).2.1
      obtain ⟨inside,also⟩ := within ok c found
      simp only [run,attempt,cash_effect found src ok]
      rw [roster_change _ diff src dst _ nd,if_pos inside,if_pos also]
      omega
  · rw [failed ok]

theorem trace_total (h : Hash) (s : Ledger) (as : List Action) (roster : List Nat)
    (nd : roster.Nodup) (within : covers h roster s as) :
    total (final h s as) roster = total s roster := by
  induction as generalizing s with
  | nil => rfl
  | cons a tail ih =>
    rw [covers] at within
    exact (ih _ within.2).trans (step_total h s a roster nd within.1)

#print axioms conservation
#print axioms single_use
#print axioms exclusive
#print axioms cancel_after_create
#print axioms race_witness
#print axioms trace_total

end XRPL.CheckTrace
