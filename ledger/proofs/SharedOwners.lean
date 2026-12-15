import SharedLedger

/-! Shared owner-count accounting over arbitrary native Check and Escrow operations. -/
namespace XRPL.SharedOwners
open SHAMap SharedLedger
open EscrowTrace (Scheme Roster)
open RootCodec (Row)
open CheckLedger (put_same put_other)

def empty (s : Ledger) (k : Key) : Prop := s.checks k = none ∧ s.escrows k = none

def exclusive (s : Ledger) : Prop := ∀ k, s.checks k = none ∨ s.escrows k = none

def holder (s : Ledger) (k : Key) : Option Nat :=
  match s.checks k with
  | some c => some c.src
  | none => (s.escrows k).map (·.src)

def units (s : Ledger) (a : Nat) (k : Key) : Int := if holder s k = some a then 1 else 0

def tracked (r : Roster) (s : Ledger) (a : Nat) : Int := (r.keys.map (units s a)).sum

def owners (s : Ledger) (a : Nat) : Int := EscrowCount.owners (escrowView s) a

def other (r : Roster) (s : Ledger) (a : Nat) : Int := owners s a - tracked r s a

def counted (r : Roster) (s : Ledger) : Prop := ∀ a, 0 ≤ other r s a

def room (r : Roster) (s : Ledger) : Prop :=
  ∀ a, other r s a + r.keys.length < (2^32 : Int)

def scopedStep (p : Scheme) (r : Roster) (s : Ledger) (a : Action) : Prop :=
  code p s a = 0 → slot p a ∈ r.keys ∧ (creates a = true → empty s (slot p a))

def covered (p : Scheme) (r : Roster) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => scopedStep p r s a ∧ covered p r (run p s a) as

def update (s v : Ledger) (owner : Nat) (inc : Bool) : Prop :=
  (∀ a, a ≠ owner → owners v a = owners s a) ∧
  (if inc then owners v owner = owners s owner + 1
   else owners v owner = max 0 (owners s owner - 1))

def edit (s v : Ledger) (k : Key) (inc : Bool) : Prop :=
  (∀ j, j ≠ k → v.checks j = s.checks j ∧ v.escrows j = s.escrows j ∧ ∀ a, v.dirs a j = s.dirs a j) ∧
  (v.checks k = none ∨ v.escrows k = none) ∧
  ∃ a, update s v a inc ∧
    (if inc then holder s k = none ∧ holder v k = some a
     else holder s k = some a ∧ holder v k = none)

theorem empty_none {s : Ledger} {k : Key} (vacant : empty s k) : holder s k = none := by
  simp [holder,vacant.1,vacant.2]

theorem no_escrow {s : Ledger} {k : Key} {c : CheckRules.Check}
    (apart : exclusive s) (hit : s.checks k = some c) : s.escrows k = none :=
  (apart k).resolve_left (by simp [hit])

theorem no_check {s : Ledger} {k : Key} {e : EscrowRules.Entry}
    (apart : exclusive s) (hit : s.escrows k = some e) : s.checks k = none :=
  (apart k).resolve_right (by simp [hit])

theorem check_install (s : Ledger) (k : Key) (c : CheckRules.Check)
    (vacant : empty s k) (active : (s.accounts c.src).isSome = true) :
    edit s (setChecks s (CheckLedger.install (checksView s) k c)) k true := by
  refine ⟨?_,Or.inr vacant.2,c.src,⟨?_,?_⟩,empty_none vacant,?_⟩
  · intro j ne
    have h := (CheckLedger.install_frame (checksView s) k c).2 j ne
    exact ⟨h.1,rfl,h.2⟩
  · intro a ne
    simp [owners,EscrowCount.owners,escrowView,setChecks,CheckLedger.install,checksView,ne]
  · obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp active
    simp [owners,EscrowCount.owners,escrowView,setChecks,CheckLedger.install,checksView,hit,
      CheckLedger.opening]
  · simp [holder,setChecks,CheckLedger.install,put_same]

theorem check_release (s : Ledger) (k : Key) (c : CheckRules.Check) (n : Int)
    (apart : exclusive s) (hit : s.checks k = some c) :
    edit s (setChecks s (CheckLedger.remove (checksView s) k c n)) k false := by
  have miss := no_escrow apart hit
  refine ⟨?_,Or.inr miss,c.src,⟨?_,?_⟩,?_⟩
  · intro j ne
    have h := (CheckLedger.remove_frame (checksView s) k c n).2 j ne
    exact ⟨h.1,rfl,h.2⟩
  · intro a ne
    cases eq : s.accounts a <;>
      simp [owners,EscrowCount.owners,escrowView,setChecks,CheckLedger.remove,checksView,ne,
        eq,CheckLedger.credit] <;> split <;> rfl
  · cases eq : s.accounts c.src <;>
      simp [owners,EscrowCount.owners,escrowView,setChecks,CheckLedger.remove,checksView,
        eq,CheckLedger.debit] <;> omega
  · simp [holder,hit,setChecks,CheckLedger.remove,put_same,miss]

theorem escrow_install (s : Ledger) (k : Key) (e : EscrowRules.Entry)
    (vacant : empty s k) (active : (s.accounts e.src).isSome = true) :
    edit s (setEscrows s (EscrowLedger.openAt (escrowView s) k e)) k true := by
  refine ⟨?_,Or.inl vacant.1,e.src,⟨?_,?_⟩,empty_none vacant,?_⟩
  · intro j ne
    have h := (EscrowLedger.open_frame (escrowView s) k e).2.2 j ne
    exact ⟨rfl,h.1,h.2⟩
  · intro a ne
    simp [owners,EscrowCount.owners,escrowView,setEscrows,EscrowLedger.openAt,ne]
  · obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp active
    simp [owners,EscrowCount.owners,escrowView,setEscrows,EscrowLedger.openAt,hit,EscrowLedger.locked]
  · simp [holder,setEscrows,EscrowLedger.openAt,put_same,vacant.1]

theorem escrow_release (s : Ledger) (k : Key) (e : EscrowRules.Entry) (a : EscrowLedger.Close)
    (apart : exclusive s) (hit : s.escrows k = some e) :
    edit s (setEscrows s (EscrowLedger.releaseAt (escrowView s) k e (EscrowLedger.payee e a))) k false := by
  have miss := no_check apart hit
  refine ⟨?_,Or.inl miss,e.src,⟨?_,?_⟩,?_⟩
  · intro j ne
    have party : EscrowLedger.payee e a = e.src ∨ EscrowLedger.payee e a = e.dst := by
      cases a <;> simp [EscrowLedger.payee]
    have h := (EscrowLedger.release_frame (escrowView s) k e party).2.2 j ne
    exact ⟨rfl,h.1,h.2⟩
  · intro b ne
    cases eq : s.accounts b <;> simp [owners,EscrowCount.owners,escrowView,setEscrows,eq,
      EscrowLedger.releaseAt,EscrowLedger.released,ne]
  · cases eq : s.accounts e.src <;>
      simp [owners,EscrowCount.owners,escrowView,setEscrows,EscrowLedger.releaseAt,eq,
        EscrowLedger.released] <;> omega
  · simp [holder,hit,setEscrows,EscrowLedger.releaseAt,put_same,miss]


theorem success {p : Scheme} {s : Ledger} {a : Action} (apart : exclusive s)
    (ok : code p s a = 0) (fresh : creates a = true → empty s (slot p a)) :
    edit s (run p s a) (slot p a) (creates a) := by
  cases a with
  | check act =>
    simp only [code,CheckTrace.run,CheckLedger.commit_code] at ok
    rw [run,CheckTrace.run,CheckLedger.applied _ _ ok]
    cases act with
    | issue ctx d pre pseudo dp op =>
      simp only [CheckTrace.attempt] at ok
      obtain ⟨_,_,apply⟩ := (CheckLedger.create_ok ..).mp ok
      obtain ⟨x,src,_⟩ := (CheckRules.create_apply ..).mp apply
      exact check_install s _ (CheckLedger.record d dp op) (fresh rfl)
        (Option.isSome_iff_exists.mpr ⟨x,src⟩)
    | collect ctx q =>
      simp only [CheckTrace.attempt] at ok
      obtain ⟨c,x,_,found,src,_⟩ := (CheckLedger.cash_ok ..).mp ok
      simp only [CheckTrace.attempt,CheckLedger.cash,found,src,creates,slot,CheckTrace.id]
      exact check_release s _ _ _ apart found
    | revoke ctx actor k =>
      simp only [CheckTrace.attempt] at ok
      obtain ⟨c,found,_⟩ := (CheckLedger.cancel_ok ..).mp ok
      simp only [CheckTrace.attempt,CheckLedger.cancel,found,creates,slot,CheckTrace.id]
      exact check_release s _ _ 0 apart found
  | escrow act =>
    cases act with
    | issue ctx t n pseudo op dp =>
      change EscrowLedger.createCode ctx (escrowView s) t pseudo op dp = 0 at ok
      obtain ⟨_,_,_,x,_,src,_⟩ := (EscrowLedger.create_ok ..).mp ok
      simp only [run,EscrowTrace.run,EscrowLedger.create,EscrowLedger.commit,ok,if_true]
      exact escrow_install s _ (EscrowLedger.record ctx t n op dp) (fresh rfl)
        (Option.isSome_iff_exists.mpr ⟨x,src⟩)
    | close ctx op =>
      simp only [code,EscrowTrace.run] at ok
      obtain ⟨e,hit,_⟩ := (EscrowLedger.settle_ok ..).mp ok
      simp only [run,EscrowTrace.run,EscrowLedger.settle_effect ok hit,slot,creates]
      exact escrow_release s _ _ op apart hit

theorem held_one {s : Ledger} {k : Key} {a : Nat} (hit : holder s k = some a) :
    units s a k = 1 := by simp [units,hit]

theorem limits (s : Ledger) (a : Nat) (xs : List Key) :
    0 ≤ (xs.map (units s a)).sum ∧ (xs.map (units s a)).sum ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons k tail ih =>
    have fact : units s a k = 0 ∨ units s a k = 1 := by unfold units; split <;> simp
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem contributes {s : Ledger} {a : Nat} {k : Key} {xs : List Key}
    (holderAt : holder s k = some a) (mem : k ∈ xs) : 1 ≤ (xs.map (units s a)).sum := by
  induction xs with
  | nil => contradiction
  | cons j tail ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · rw [held_one holderAt]
      have lo := (limits s a tail).1
      omega
    · have lo : 0 ≤ units s a j := by unfold units; split <;> decide
      specialize ih later
      omega

theorem positive {r : Roster} {s : Ledger} {a : Nat} {k : Key}
    (cover : counted r s) (mem : k ∈ r.keys) (held : holder s k = some a) :
    0 < owners s a := by
  have one := contributes held mem
  have lo := cover a
  unfold other tracked at lo
  omega

theorem owner_present {s : Ledger} {a : Nat} (nonzero : 0 < owners s a) :
    ∃ x, s.accounts a = some x ∧ 0 < x.owners := by
  cases eq : s.accounts a with
  | none => simp [owners,EscrowCount.owners,escrowView,eq] at nonzero
  | some x => exact ⟨x,rfl,by simpa [owners,EscrowCount.owners,escrowView,eq] using nonzero⟩

theorem owner_bounds {r : Roster} {s : Ledger} (fits : room r s) (a : Nat) :
    owners s a < (2^32 : Int) := by
  have hi := (limits s a r.keys).2
  have margin := fits a
  unfold other tracked at margin
  omega

def delta (a who : Nat) (inc : Bool) : Int := if who = a then (if inc then 1 else -1) else 0

theorem owner_delta {r : Roster} {s v : Ledger} {k : Key} {a : Nat} {inc : Bool}
    (cover : counted r s) (mem : k ∈ r.keys) (changed : update s v a inc)
    (held : inc = false → holder s k = some a) (who : Nat) :
    owners v who = owners s who + delta a who inc := by
  by_cases eq : who = a
  · subst who
    cases inc
    · have pos := positive cover mem (held rfl)
      simp [delta,changed.2]
      have loss : owners v a = max 0 (owners s a - 1) := changed.2
      omega
    · simpa [delta] using changed.2
  · simp [delta,eq,changed.1 _ eq]

theorem tracked_delta {r : Roster} {s v : Ledger} {k : Key} {a : Nat} {inc : Bool}
    (mem : k ∈ r.keys)
    (rest : ∀ j, j ≠ k → v.checks j = s.checks j ∧ v.escrows j = s.escrows j ∧
      ∀ b, v.dirs b j = s.dirs b j)
    (change : if inc then holder s k = none ∧ holder v k = some a
              else holder s k = some a ∧ holder v k = none) (who : Nat) :
    tracked r v who = tracked r s who + delta a who inc := by
  apply EscrowTrace.sum_edit _ _ k _ _ _ _ r.unique mem
  · cases inc <;> simp only [Bool.false_eq_true,if_false,if_true] at change <;>
      by_cases eq : a = who <;> simp [units,delta,change.1,change.2,eq] <;>
      simp [Ne.symm eq] <;> omega
  · intro j ne
    obtain ⟨c,e,_⟩ := rest j ne
    simp [units,holder,c,e]

theorem invariant {p : Scheme} {r : Roster} {s : Ledger} {a : Action}
    (apart : exclusive s) (cover : counted r s) (scope : scopedStep p r s a) :
    exclusive (run p s a) ∧ other r (run p s a) = other r s := by
  by_cases ok : code p s a = 0
  · obtain ⟨mem,fresh⟩ := scope ok
    obtain ⟨rest,here,owner,changed,move⟩ := success apart ok fresh
    constructor
    · intro j
      by_cases eq : j = slot p a
      · exact eq.symm ▸ here
      · rw [(rest j eq).1,(rest j eq).2.1]
        exact apart j
    · funext who
      have got : creates a = false → holder s (slot p a) = some owner := by
        intro eq
        simp [eq] at move
        exact move.1
      rw [other,other,owner_delta cover mem changed got who,tracked_delta mem rest move who]
      omega
  · rw [unchanged ok]; exact ⟨apart,rfl⟩

theorem counted_next {r : Roster} {s v : Ledger} (residual : other r v = other r s)
    (cover : counted r s) : counted r v := by unfold counted; rw [residual]; exact cover

theorem room_next {r : Roster} {s v : Ledger} (residual : other r v = other r s)
    (fits : room r s) : room r v := by unfold room; rw [residual]; exact fits

theorem trace {p : Scheme} {r : Roster} {s : Ledger} {as : List Action}
    (apart : exclusive s) (cover : counted r s) (scope : covered p r s as) :
    let v := final p s as
    exclusive v ∧ counted r v ∧ other r v = other r s := by
  induction as generalizing s with
  | nil => exact ⟨apart,cover,rfl⟩
  | cons a tail ih =>
    rw [covered] at scope
    obtain ⟨separate,res⟩ := invariant apart cover scope.1
    obtain ⟨endSep,endCount,stable⟩ := ih separate (counted_next res cover) scope.2
    exact ⟨endSep,endCount,stable.trans res⟩

/-- The principal can be recovered from the original object on closure and
    from the submitted creator on issuance. -/
def issuer : Action → Option Nat
  | .check (.issue _ d _ _ _ _) => some d.src
  | .escrow (.issue _ t _ _ _ _) => some t.src
  | _ => none

def responsible (p : Scheme) (s : Ledger) (a : Action) : Option Nat :=
  if creates a then issuer a else holder s (slot p a)

theorem source_present {p : Scheme} {s : Ledger} {a : Action}
    (ok : code p s a = 0) (new : creates a = true) (vacant : empty s (slot p a)) :
    ∃ b x, issuer a = some b ∧ s.accounts b = some x ∧
      holder (run p s a) (slot p a) = some b := by
  cases a with
  | check act =>
    cases act with
    | issue ctx d pre pseudo dp op =>
      simp only [code,CheckTrace.run,CheckLedger.commit_code,CheckTrace.attempt] at ok
      obtain ⟨_,_,apply⟩ := (CheckLedger.create_ok ..).mp ok
      obtain ⟨x,hit,_⟩ := (CheckRules.create_apply ..).mp apply
      refine ⟨d.src,x,rfl,hit,?_⟩
      simp only [run,CheckTrace.run,CheckTrace.attempt,CheckLedger.applied _ _ ok]
      simp [holder,setChecks,CheckLedger.create,CheckLedger.install,put_same,slot,CheckTrace.id,
        CheckLedger.record]
    | collect | revoke => contradiction
  | escrow act =>
    cases act with
    | issue ctx t n pseudo op dp =>
      change EscrowLedger.createCode ctx (escrowView s) t pseudo op dp = 0 at ok
      obtain ⟨_,_,_,x,_,hit,_⟩ := (EscrowLedger.create_ok ..).mp ok
      refine ⟨t.src,x,rfl,hit,?_⟩
      simp only [run,EscrowTrace.run,EscrowLedger.create,EscrowLedger.commit,ok,if_true]
      simp only [holder,setEscrows,vacant.1]
      simp [slot,EscrowLedger.openAt,put_same,EscrowLedger.record]
    | close => contradiction

def safe (p : Scheme) (s : Ledger) (a : Action) : Prop :=
  code p s a = 0 → ∃ b x, responsible p s a = some b ∧ s.accounts b = some x ∧
    (∀ j, j ≠ b → owners (run p s a) j = owners s j) ∧
    (if creates a then owners (run p s a) b = owners s b + 1
     else 0 < x.owners ∧ owners (run p s a) b = owners s b - 1)

theorem safe_step {p : Scheme} {r : Roster} {s : Ledger} {a : Action}
    (apart : exclusive s) (cover : counted r s) (scope : scopedStep p r s a) : safe p s a := by
  intro ok
  obtain ⟨mem,fresh⟩ := scope ok
  obtain ⟨_,_,b,⟨unaffected,atOwner⟩,move⟩ := success apart ok fresh
  cases cr : creates a with
  | true =>
    obtain ⟨j,x,is,hit,new⟩ := source_present ok cr (fresh cr)
    simp only [cr,if_true] at move atOwner
    obtain rfl := Option.some.inj (move.2.symm.trans new)
    exact ⟨_,x,by simp [responsible,cr,is],hit,unaffected,atOwner⟩
  | false =>
    simp only [cr,Bool.false_eq_true,if_false] at move atOwner
    have nonzero := positive cover mem move.1
    obtain ⟨x,src,pos⟩ := owner_present nonzero
    refine ⟨b,x,by simp [responsible,cr,move.1],src,unaffected,pos,?_⟩
    omega

def allSafe (p : Scheme) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => safe p s a ∧ allSafe p (run p s a) as

theorem underflow_free {p : Scheme} {r : Roster} {s : Ledger} {as : List Action}
    (apart : exclusive s) (cover : counted r s) (scope : covered p r s as) :
    allSafe p s as := by
  induction as generalizing s with
  | nil => exact True.intro
  | cons a tail ih =>
    rw [covered] at scope
    obtain ⟨separate,res⟩ := invariant apart cover scope.1
    exact ⟨safe_step apart cover scope.1,ih separate (counted_next res cover) scope.2⟩

def fits32 (p : Scheme) (s : Ledger) : List Action → Prop
  | [] => ∀ a, owners s a < (2^32 : Int)
  | a :: as => (∀ b, owners s b < (2^32 : Int)) ∧ fits32 p (run p s a) as

theorem bounded {p : Scheme} {r : Roster} {s : Ledger} {as : List Action}
    (apart : exclusive s) (cover : counted r s) (scope : covered p r s as)
    (space : room r s) : fits32 p s as := by
  induction as generalizing s with
  | nil => exact owner_bounds space
  | cons a tail ih =>
    rw [covered] at scope
    obtain ⟨separate,res⟩ := invariant apart cover scope.1
    exact ⟨owner_bounds space,ih separate (counted_next res cover) scope.2 (room_next res space)⟩

theorem combined {p : Scheme} {r : Roster} {s : Ledger} {as : List Action}
    (apart : exclusive s) (cover : counted r s) (scope : covered p r s as)
    (space : room r s) :
    let v := final p s as
    exclusive v ∧ counted r v ∧ other r v = other r s ∧ allSafe p s as ∧ fits32 p s as := by
  obtain ⟨unique,valid,same⟩ := trace apart cover scope
  exact ⟨unique,valid,same,underflow_free apart cover scope,bounded apart cover scope space⟩

theorem directory_frame {p : Scheme} {r : Roster} {s : Ledger} {as : List Action}
    (apart : exclusive s) (cover : counted r s) (scope : covered p r s as)
    (j : Key) (unseen : j ∉ r.keys) :
    let v := final p s as
    v.checks j = s.checks j ∧ v.escrows j = s.escrows j ∧ ∀ addr, v.dirs addr j = s.dirs addr j := by
  induction as generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons a tail ih =>
    rw [covered] at scope
    obtain ⟨separate,res⟩ := invariant apart cover scope.1
    obtain ⟨checks,escrows,dirs⟩ := ih separate (counted_next res cover) scope.2
    have here : (run p s a).checks j = s.checks j ∧ (run p s a).escrows j = s.escrows j ∧
        ∀ addr, (run p s a).dirs addr j = s.dirs addr j := by
      by_cases ok : code p s a = 0
      · have ne : j ≠ slot p a := fun eq => unseen (eq.symm ▸ (scope.1 ok).1)
        exact (success apart ok (scope.1 ok).2).1 j ne
      · rw [unchanged ok]
        exact ⟨rfl,rfl,fun _ => rfl⟩
    exact ⟨checks.trans here.1,escrows.trans here.2.1,fun addr => (dirs addr).trans (here.2.2 addr)⟩


/-- A synthetic index function distinguishes the namespaces on this fixture.
    Both objects are owned by account 1 and name account 2 as recipient. -/
def demo : Scheme := { EscrowTrace.scheme with index := fun input _ => input[1]?.getD 0 }

def base : Ledger :=
  ⟨EscrowTrace.start.accounts,fun _ => none,fun _ => none,fun _ _ => none,fun _ _ => false⟩

def draft : CheckRules.Draft := { src := 1, dst := 2, seq := 2, sendMax := 80 }
def clock : CheckRules.Context := ⟨⟨100,20⟩,10,true⟩
def issue : Action := .check (.issue clock draft 200 false (some 3) (some 5))
def lock (n : Int) : Action :=
  .escrow (.issue (EscrowTrace.testCtx 10) {EscrowTrace.terms with amount := n} 1 false (some 4) (some 6))
def cash : Action := .check (.collect clock {actor := 2, id := slot demo issue, amount := some 20})
def finish : Action := .escrow (EscrowTrace.claim 20)

def roster : Roster :=
  ⟨[1,2],[slot demo issue,slot demo (lock 60)],by decide,by
    have diff : slot demo issue ≠ slot demo (lock 60) := by
      intro eq
      have contradiction := congrArg (fun k : Key => k 0) eq
      change (0x43 : Fin 256) = 0x75 at contradiction
      contradiction
    simp [diff]⟩

def afterIssue := run demo base issue
def afterLock := run demo afterIssue (lock 60)
def afterCash := run demo afterLock cash
def exampleTrace := [issue,lock 60,cash,finish]

theorem reserve_interaction :
    code demo base (lock 80) = 0 ∧ code demo base issue = 0 ∧
    code demo afterIssue (lock 80) = 129 ∧ code demo afterIssue (lock 60) = 0 ∧
    owners afterIssue 1 = 1 ∧ owners afterLock 1 = 2 := by decide

theorem both_closed :
    code demo afterLock cash = 0 ∧ owners afterCash 1 = 1 ∧
    code demo afterCash finish = 0 ∧ owners (final demo base exampleTrace) 1 = 0 ∧
    tracked roster afterLock 1 = 2 ∧ tracked roster afterCash 1 = 1 ∧
    tracked roster (final demo base exampleTrace) 1 = 0 := by decide

theorem demo_scope : covered demo roster base exampleTrace := by
  have c1 : slot demo issue ∈ roster.keys := List.mem_cons_self
  have c2 : slot demo (lock 60) ∈ roster.keys := List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨fun _ => ⟨c1,fun _ => ⟨rfl,rfl⟩⟩,
         fun _ => ⟨c2,fun _ => ⟨rfl,rfl⟩⟩,
         fun _ => ⟨c1,by simp [cash,creates]⟩,
         fun _ => ⟨c2,by simp [finish,EscrowTrace.claim,creates]⟩,True.intro⟩

theorem demo_other (a : Nat) : other roster base a = 0 := by
  simp [other,owners,EscrowCount.owners,escrowView,base,tracked,roster,units,holder,EscrowTrace.start]
  split <;> try split
  all_goals rfl

theorem demo_safe : allSafe demo base exampleTrace ∧ fits32 demo base exampleTrace := by
  have apart : exclusive base := fun _ => Or.inl rfl
  have cover : counted roster base := by intro a; rw [demo_other]; decide
  have space : room roster base := by intro a; rw [demo_other]; decide
  exact (combined apart cover demo_scope space).2.2.2

#print axioms invariant
#print axioms trace
#print axioms underflow_free
#print axioms combined
#print axioms directory_frame
#print axioms both_closed
#print axioms demo_safe

end XRPL.SharedOwners
