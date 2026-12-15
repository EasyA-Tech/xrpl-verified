import EscrowTrace

/-! Owner counts as the sum of watched escrow units and a stable
    nonnegative allowance for all other owner obligations. -/
namespace XRPL.EscrowCount
open SHAMap EscrowRules EscrowLedger EscrowTrace
open CheckLedger (put_same put_other)
open RootCodec (Row)

def units (s : Ledger) (a : Nat) (k : Key) : Int :=
  match s.escrows k with
  | none => 0
  | some e => if e.src = a then 1 else 0

def tracked (r : Roster) (s : Ledger) (a : Nat) : Int := (r.keys.map (units s a)).sum

def owners (s : Ledger) (a : Nat) : Int := ↑(((s.accounts a).map (·.owners)).getD 0)

def other (r : Roster) (s : Ledger) (a : Nat) : Int := owners s a - tracked r s a

def counted (r : Roster) (s : Ledger) : Prop := ∀ a, 0 ≤ other r s a

def room (r : Roster) (s : Ledger) : Prop :=
  ∀ a, other r s a + r.keys.length < (2^32 : Int)

theorem unit_bounds (s : Ledger) (a : Nat) (k : Key) :
    0 ≤ units s a k ∧ units s a k ≤ 1 := by
  unfold units
  split
  · decide
  · split <;> decide

theorem sum_bounds (s : Ledger) (a : Nat) (xs : List Key) :
    0 ≤ (xs.map (units s a)).sum ∧ (xs.map (units s a)).sum ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons k tail ih =>
    have step := unit_bounds s a k
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem contributes (s : Ledger) (a : Nat) (k : Key) (xs : List Key) (mem : k ∈ xs) :
    units s a k ≤ (xs.map (units s a)).sum := by
  induction xs with
  | nil => contradiction
  | cons j tail ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · have lo := (sum_bounds s a tail).1
      omega
    · specialize ih later
      have lo := (unit_bounds s a j).1
      omega

theorem underflow_free {r : Roster} {s : Ledger} {e : Entry} {k : Key}
    (cover : counted r s) (mem : k ∈ r.keys) (hit : s.escrows k = some e) :
    ∃ x, s.accounts e.src = some x ∧ 0 < x.owners := by
  have one := contributes s e.src k _ mem
  have positive : units s e.src k = 1 := by simp [units,hit]
  have c := cover e.src
  unfold other tracked at c
  have active : 0 < owners s e.src := by omega
  cases src : s.accounts e.src with
  | none => simp [owners,src] at active
  | some x => exact ⟨x,rfl,by simpa [owners,src] using active⟩

theorem bounded_count {r : Roster} {s : Ledger} (fits : room r s) (a : Nat) :
    owners s a < (2^32 : Int) := by
  have hi := (sum_bounds s a r.keys).2
  have f := fits a
  unfold other tracked at f
  omega

theorem lock_units {s : Ledger} {k : Key} {e : Entry} (r : Roster)
    (fresh : s.escrows k = none) (mem : k ∈ r.keys) (a : Nat) :
    tracked r (openAt s k e) a = tracked r s a + (if e.src = a then 1 else 0) := by
  apply sum_edit _ _ k _ _ _ _ r.unique mem
  · simp [units,openAt,put_same,fresh]
  · intro j ne; simp [units,openAt,put_other _ ne]

theorem free_units {s : Ledger} {k : Key} {e : Entry} (r : Roster)
    (hit : s.escrows k = some e) (mem : k ∈ r.keys) (toAddr a : Nat) :
    tracked r (releaseAt s k e toAddr) a = tracked r s a + -(if e.src = a then 1 else 0) := by
  apply sum_edit _ _ k _ _ _ _ r.unique mem
  · simp [units,releaseAt,put_same,hit]; omega
  · intro j ne; simp [units,releaseAt,put_other _ ne]

theorem lock_other {s : Ledger} {k : Key} {e : Entry} {x : Row} (r : Roster)
    (fresh : s.escrows k = none) (mem : k ∈ r.keys) (hit : s.accounts e.src = some x) (a : Nat) :
    other r (openAt s k e) a = other r s a := by
  rw [other,lock_units _ fresh mem,other]
  by_cases eq : e.src = a
  · subst a
    simp [owners,charged _ _ _ hit,hit,EscrowLedger.locked]
    omega
  · simp [owners,openAt,eq,Ne.symm eq]

theorem free_other {s : Ledger} {k : Key} {e : Entry} {r : Roster}
    (cover : counted r s) (mem : k ∈ r.keys) (hit : s.escrows k = some e) (toAddr a : Nat) :
    other r (releaseAt s k e toAddr) a = other r s a := by
  rw [other,free_units _ hit mem,other]
  by_cases eq : e.src = a
  · subst a
    obtain ⟨x,src,pos⟩ := underflow_free cover mem hit
    simp [owners,discharged _ _ _ _ src,src,released]
    omega
  · cases got : s.accounts a <;> simp [owners,releaseAt,eq,Ne.symm eq,got,released]


theorem residual (p : Scheme) (r : Roster) (s : Ledger) (a : Action)
    (coveredStep : covers p r s a) (cover : counted r s) :
    other r (run p s a).state = other r s := by
  by_cases ok : (run p s a).code = 0
  · funext owner
    specialize coveredStep ok
    cases a with
    | issue ctx t n pseudo op dp =>
      obtain ⟨fresh,mem,_⟩ := coveredStep
      change createCode ctx s t pseudo op dp = 0 at ok
      obtain ⟨_,_,_,_,_,hit,_⟩ := (create_ok ..).mp ok
      simp only [run,create,commit,ok,if_true]
      exact lock_other (e := record ctx t n op dp) r fresh mem hit owner
    | close ctx op =>
      simp only [run] at ok ⊢
      obtain ⟨e,hit,_⟩ := (settle_ok ..).mp ok
      rw [settle_effect ok hit]
      exact free_other cover coveredStep.1 hit _ owner
  · rw [unchanged ok]

theorem counted_next {r : Roster} {s v : Ledger}
    (stable : other r v = other r s) (cover : counted r s) : counted r v := by
  unfold counted; rw [stable]; exact cover

theorem room_next {r : Roster} {s v : Ledger}
    (stable : other r v = other r s) (fits : room r s) : room r v := by
  unfold room; rw [stable]; exact fits

theorem reserve_invariant (p : Scheme) (r : Roster) (s : Ledger) (as : List Action)
    (scope : covered p r s as) (cover : counted r s) :
    other r (final p s as) = other r s ∧ counted r (final p s as) := by
  induction as generalizing s with
  | nil => exact ⟨rfl,cover⟩
  | cons a tail ih =>
    rw [covered] at scope
    have step := residual p r s a scope.2.1 cover
    obtain ⟨rest,kept⟩ := ih _ scope.2.2 (counted_next step cover)
    exact ⟨rest.trans step,kept⟩

theorem increment_fits {r : Roster} {s : Ledger} {k : Key} {e : Entry} {x : Row}
    (fits : room r s) (fresh : s.escrows k = none) (mem : k ∈ r.keys)
    (hit : s.accounts e.src = some x) : x.owners + 1 < 2^32 := by
  have stable : other r (openAt s k e) = other r s := funext (lock_other r fresh mem hit)
  have hi := bounded_count (room_next stable fits) e.src
  simp [owners,charged _ _ _ hit,EscrowLedger.locked] at hi
  omega

def safe (p : Scheme) (s : Ledger) (a : Action) : Prop :=
  (run p s a).code = 0 → match a with
  | .issue _ t _ _ _ _ => ∃ x, s.accounts t.src = some x ∧ x.owners+1 < 2^32
  | .close _ op => ∃ e x, s.escrows (key p.index (target op)) = some e ∧
      s.accounts e.src = some x ∧ 0 < x.owners ∧ x.owners < 2^32

def allSafe (p : Scheme) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => safe p s a ∧ allSafe p (run p s a).state as

theorem safe_step {p : Scheme} {r : Roster} {s : Ledger} {a : Action}
    (scope : covers p r s a) (cover : counted r s) (fits : room r s) : safe p s a := by
  intro ok
  specialize scope ok
  cases a with
  | issue ctx t n pseudo op dp =>
    change createCode ctx s t pseudo op dp = 0 at ok
    obtain ⟨_,_,_,x,_,hit,_⟩ := (create_ok ..).mp ok
    exact ⟨x,hit,increment_fits (e := record ctx t n op dp) fits scope.1 scope.2.1 hit⟩
  | close ctx op =>
    simp only [run] at ok
    obtain ⟨e,hit,_⟩ := (settle_ok ..).mp ok
    obtain ⟨x,src,pos⟩ := underflow_free cover scope.1 hit
    have hi := bounded_count fits e.src
    simp [owners,src] at hi
    exact ⟨e,x,hit,src,pos,by omega⟩

theorem all_safe (p : Scheme) (r : Roster) (s : Ledger) (as : List Action)
    (scope : covered p r s as) (cover : counted r s) (fits : room r s) : allSafe p s as := by
  induction as generalizing s with
  | nil => exact True.intro
  | cons a tail ih =>
    rw [covered] at scope
    have step := residual p r s a scope.2.1 cover
    exact ⟨safe_step scope.2.1 cover fits,
      ih _ scope.2.2 (counted_next step cover) (room_next step fits)⟩

theorem combined (p : Scheme) (r : Roster) (s : Ledger) (as : List Action)
    (well : consistent p.index s) (scope : covered p r s as) (cover : counted r s) (fits : room r s) :
    let v := final p s as
    consistent p.index v ∧ supply r v = supply r s ∧ other r v = other r s ∧
      allSafe p s as ∧ ∀ a, owners v a < (2^32 : Int) := by
  obtain ⟨valid,same⟩ := whole_trace p r s as well scope
  have stable := (reserve_invariant p r s as scope cover).1
  exact ⟨valid,same,stable,all_safe p r s as scope cover fits,bounded_count (room_next stable fits)⟩

def testRoster : Roster := ⟨[1,2],[testKey],by decide,by simp⟩

theorem start_other (a : Nat) : other testRoster start a = 0 := by
  simp [other,owners,start,tracked,testRoster,units]
  split <;> try split
  all_goals rfl

theorem witness_bounds : counted testRoster start ∧ room testRoster start := by
  constructor
  · intro a; rw [start_other]; decide
  · intro a; rw [start_other]; decide

theorem witness_issue : owners issued.state 1 = 1 ∧ tracked testRoster issued.state 1 = 1 ∧
    other testRoster issued.state 1 = 0 ∧
    other testRoster (run scheme issued.state (claim 20)).state 1 = 0 ∧
    other testRoster (run scheme issued.state (refund 21)).state 1 = 0 := by decide

#print axioms underflow_free
#print axioms reserve_invariant
#print axioms all_safe
#print axioms combined

end XRPL.EscrowCount
