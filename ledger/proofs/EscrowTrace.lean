import EscrowLedger

/-! Joint account and escrow accounting over finite lists of native operations. -/
namespace XRPL.EscrowTrace
open SHAMap EscrowLedger EscrowRules
open RootCodec (Row)
open CheckLedger (put_same put_other)

structure Scheme where
  index : Hash
  sha256 : Hash

inductive Action where
  | issue (ctx : Context) (t : Terms) (seq : Nat) (pseudo : Bool) (op dp : Option Nat)
  | close (ctx : Context) (a : Close)

def run (p : Scheme) (s : Ledger) : Action → Outcome
  | .issue ctx t seq pseudo op dp => create p.index ctx s t seq pseudo op dp
  | .close ctx a => settle p.index p.sha256 ctx s a

def final (p : Scheme) (s : Ledger) : List Action → Ledger
  | [] => s
  | a :: as => final p (run p s a).state as

structure Roster where
  people : List Nat
  keys : List Key
  distinct : people.Nodup
  unique : keys.Nodup

def drops (s : Ledger) (a : Nat) : Int := ((s.accounts a).map (·.balance)).getD 0
def held (s : Ledger) (k : Key) : Int := ((s.escrows k).map (·.amount)).getD 0
def supply (r : Roster) (s : Ledger) : Int :=
  (r.people.map (drops s)).sum + (r.keys.map (held s)).sum

theorem sum_edit {α : Type} (old next : α → Int) (k : α) (n : Int)
    (change : next k = old k + n) (rest : ∀ j, j ≠ k → next j = old j)
    (xs : List α) (nd : xs.Nodup) (mem : k ∈ xs) :
    (xs.map next).sum = (xs.map old).sum + n := by
  induction xs with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | later
    · subst a
      have same : tail.map next = tail.map old := by
        apply List.map_congr_left
        intro j hj
        exact rest j (fun eq => no (eq ▸ hj))
      simp only [List.map_cons,List.sum_cons,change,same]
      omega
    · have ne : a ≠ k := fun h => no (h.symm ▸ later)
      simp only [List.map_cons,List.sum_cons,rest a ne,ih ok later]
      omega

theorem lock_drop {s : Ledger} (k : Key) {e : Entry} {x : Row}
    (hit : s.accounts e.src = some x) :
    drops (openAt s k e) e.src = drops s e.src + (-e.amount) := by
  simp [drops,charged _ _ _ hit,hit,EscrowLedger.locked,Int.sub_eq_add_neg]

theorem credit_drop {s : Ledger} (k : Key) (e : Entry) {a : Nat} {y : Row}
    (hit : s.accounts a = some y) :
    drops (releaseAt s k e a) a = drops s a + e.amount := by
  simp [drops,credited _ _ _ _ hit,hit,released]

theorem lock_sum (r : Roster) {s : Ledger} {k : Key} {e : Entry} {x : Row}
    (hit : s.accounts e.src = some x) (fresh : s.escrows k = none)
    (person : e.src ∈ r.people) (slot : k ∈ r.keys) : supply r (openAt s k e) = supply r s := by
  have bal := sum_edit _ _ _ _ (lock_drop k hit)
    (by intro j ne; simp [drops,openAt,ne]) r.people r.distinct person
  have obj := sum_edit (held s) (held (openAt s k e)) k e.amount
    (by simp [held,openAt,put_same,fresh]) (by intro j ne; simp [held,openAt,put_other _ ne])
    r.keys r.unique slot
  unfold supply
  omega

theorem credit_sum (r : Roster) {s : Ledger} {k : Key} {e : Entry} {a : Nat} {y : Row}
    (hit : s.accounts a = some y) (live : s.escrows k = some e)
    (person : a ∈ r.people) (slot : k ∈ r.keys) : supply r (releaseAt s k e a) = supply r s := by
  have bal := sum_edit _ _ _ _ (credit_drop k e hit) (by
    intro j ne
    cases eq : s.accounts j <;> simp [drops,releaseAt,eq,released,ne]) r.people r.distinct person
  have obj := sum_edit (held s) (held (releaseAt s k e a)) k (-e.amount)
    (by simp [held,releaseAt,put_same,live]; omega) (by intro j ne; simp [held,releaseAt,put_other _ ne])
    r.keys r.unique slot
  unfold supply
  omega

def visible (p : Scheme) (r : Roster) (s : Ledger) (a : Action) : Prop :=
  (run p s a).code = 0 → match a with
  | .issue _ t seq _ _ _ =>
    let k := key p.index ⟨t.src,seq⟩
    s.escrows k = none ∧ k ∈ r.keys ∧ t.src ∈ r.people
  | .close _ op =>
    let k := key p.index (target op)
    k ∈ r.keys ∧ ∀ e, s.escrows k = some e →
      payee e op ∈ r.people ∧ (s.accounts (payee e op)).isSome = true

def watched (p : Scheme) (r : Roster) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => visible p r s a ∧ watched p r (run p s a).state as

theorem unchanged {p : Scheme} {s : Ledger} {a : Action} (bad : (run p s a).code ≠ 0) :
    (run p s a).state = s := by
  cases a with
  | issue ctx t seq pseudo op dp =>
    change createCode ctx s t pseudo op dp ≠ 0 at bad
    simp [run,create,commit,bad]
  | close ctx op => exact settle_failure bad

theorem step (p : Scheme) (r : Roster) (s : Ledger) (a : Action) (view : visible p r s a) :
    supply r (run p s a).state = supply r s := by
  by_cases ok : (run p s a).code = 0
  · specialize view ok
    cases a with
    | issue ctx t seq pseudo op dp =>
      obtain ⟨fresh,keyMem,srcMem⟩ := view
      change createCode ctx s t pseudo op dp = 0 at ok
      obtain ⟨_,_,_,x,_,hit,_⟩ := (create_ok ..).mp ok
      simp only [run,create,commit,ok,if_true]
      exact lock_sum r (e := record ctx t seq op dp) hit fresh srcMem keyMem
    | close ctx op =>
      simp only [run] at ok ⊢
      obtain ⟨e,hit,_⟩ := (settle_ok ..).mp ok
      obtain ⟨keyMem,all⟩ := view
      obtain ⟨dstMem,account⟩ := all e hit
      obtain ⟨y,present⟩ := Option.isSome_iff_exists.mp account
      rw [settle_effect ok hit]
      exact credit_sum r present hit dstMem keyMem
  · rw [unchanged ok]

theorem conservation (p : Scheme) (r : Roster) (s : Ledger) (as : List Action)
    (valid : watched p r s as) : supply r (final p s as) = supply r s := by
  induction as generalizing s with
  | nil => rfl
  | cons a tail ih =>
    rw [watched] at valid
    exact (ih _ valid.2).trans (step p r s a valid.1)

def noIssue (p : Scheme) (k : Key) : List Action → Prop
  | [] => True
  | .issue _ t seq _ _ _ :: as => k ≠ key p.index ⟨t.src,seq⟩ ∧ noIssue p k as
  | .close .. :: as => noIssue p k as

theorem remains_absent (p : Scheme) (s : Ledger) (k : Key) (as : List Action)
    (abs : s.escrows k = none) (no : noIssue p k as) : (final p s as).escrows k = none := by
  induction as generalizing s with
  | nil => exact abs
  | cons a tail ih =>
    rw [final]
    have skip : noIssue p k tail := by
      cases a <;> rw [noIssue] at no
      · exact no.2
      · exact no
    apply ih _ _ skip
    by_cases ok : (run p s a).code = 0
    · cases a with
      | issue ctx t seq pseudo op dp =>
        rw [noIssue] at no
        change createCode ctx s t pseudo op dp = 0 at ok
        simp [run,create,commit,ok,openAt,put_other _ no.1,abs]
      | close ctx op =>
        simp only [run] at ok ⊢
        obtain ⟨e,found,_⟩ := (settle_ok ..).mp ok
        rw [settle_effect ok found]
        by_cases eq : k = key p.index (target op)
        · simp [releaseAt,eq,put_same]
        · simp [releaseAt,put_other _ eq,abs]
    · rw [unchanged ok,abs]

theorem single_use {p : Scheme} {s : Ledger} {c : Context} {a : Close}
    (ok : (settle p.index p.sha256 c s a).code = 0) (as : List Action)
    (no : noIssue p (key p.index (target a)) as) (next : Context) (b : Close)
    (same : key p.index (target b) = key p.index (target a)) :
    let v := final p (settle p.index p.sha256 c s a).state as
    (settle p.index p.sha256 next v b).code ≠ 0 := by
  obtain ⟨_,_,⟨abs,_,_⟩,_⟩ := clears ok
  have lost := remains_absent p _ _ _ abs no
  dsimp only
  intro wins
  rw [settle_ok,same,lost] at wins
  simp at wins

/-- Consistency binds an active escrow to its creator and sequence even
    when the Sequence field is omitted from the stored entry. -/
def consistent (h : Hash) (s : Ledger) : Prop :=
  ∀ k e, s.escrows k = some e → ∃ n, bounded ⟨e.src,n⟩ ∧ key h ⟨e.src,n⟩ = k ∧
    (e.storedSeq = none ∨ e.storedSeq = some n) ∧ 0 < e.amount ∧ (s.accounts e.src).isSome = true

theorem read_owner {h : Hash} {s : Ledger} {r : Ref} {e : Entry}
    (well : consistent h s) (size : bounded r)
    (unique : ∀ v, bounded v → key h v = key h r → input v = input r)
    (hit : s.escrows (key h r) = some e) :
    e.src = r.owner ∧ (e.storedSeq = none ∨ e.storedSeq = some r.seq) ∧
      0 < e.amount ∧ (s.accounts e.src).isSome = true := by
  obtain ⟨n,b,same,stored,pos,owner⟩ := well _ _ hit
  obtain rfl := input_unique b size (unique _ b same)
  exact ⟨rfl,stored,pos,owner⟩

theorem open_consistent {h : Hash} {s : Ledger} {ctx : Context} {t : Terms} {n : Nat}
    {pseudo : Bool} {op dp : Option Nat} (well : consistent h s) (size : bounded ⟨t.src,n⟩)
    (ok : createCode ctx s t pseudo op dp = 0) :
    consistent h (openAt s (key h ⟨t.src,n⟩) (record ctx t n op dp)) := by
  obtain ⟨hf,_,_,x,_,hit,_⟩ := (create_ok ..).mp ok
  intro k e present
  by_cases eq : k = key h ⟨t.src,n⟩
  · simp only [eq,openAt,put_same,Option.some.injEq] at present
    subst e
    refine ⟨n,size,eq.symm,?_,((create_flight _).mp hf).1,?_⟩
    · cases seq : ctx.includeSeq <;> simp [record,seq]
    · simp [openAt,record,hit]
  · simp only [openAt,put_other _ eq] at present
    obtain ⟨m,b,same,stored,pos,owner⟩ := well _ _ present
    refine ⟨m,b,same,stored,pos,?_⟩
    simp only [openAt]
    split <;> simp [owner]

theorem release_consistent {h : Hash} {s : Ledger} (well : consistent h s) (j : Key)
    (z : Entry) (toAddr : Nat) : consistent h (releaseAt s j z toAddr) := by
  intro k e hit
  by_cases eq : k = j
  · simp [releaseAt,eq,put_same] at hit
  · simp only [releaseAt,put_other _ eq] at hit
    obtain ⟨n,b,same,stored,pos,owner⟩ := well _ _ hit
    exact ⟨n,b,same,stored,pos,by simp [releaseAt,owner]⟩

def sized : Action → Prop
  | .issue _ t n _ _ _ => bounded ⟨t.src,n⟩
  | .close _ _ => True

theorem consistent_step {p : Scheme} {s : Ledger} {a : Action}
    (well : consistent p.index s) (size : sized a) :
    consistent p.index (run p s a).state := by
  by_cases ok : (run p s a).code = 0
  · cases a with
    | issue ctx t n pseudo op dp =>
      change createCode ctx s t pseudo op dp = 0 at ok
      simp only [run,create,commit,ok,if_true]
      exact open_consistent well size ok
    | close ctx op =>
      simp only [run] at ok ⊢
      obtain ⟨_,hit,_⟩ := (settle_ok ..).mp ok
      rw [settle_effect ok hit]
      exact release_consistent well _ _ _
  · rw [unchanged ok]
    exact well

theorem consistent_final (p : Scheme) (s : Ledger) (as : List Action)
    (well : consistent p.index s) (size : ∀ a, a ∈ as → sized a) :
    consistent p.index (final p s as) := by
  induction as generalizing s with
  | nil => exact well
  | cons a tail ih =>
    exact ih _ (consistent_step well (size a (by simp))) (fun b hb => size b (by simp [hb]))

theorem payee_exists {h sha : Hash} {ctx : Context} {s : Ledger} {a : Close} {e : Entry}
    (well : consistent h s) (ok : (settle h sha ctx s a).code = 0)
    (hit : s.escrows (key h (target a)) = some e) :
    (s.accounts (payee e a)).isSome = true := by
  cases a with
  | cancel => exact (well _ _ hit).choose_spec.2.2.2.2
  | finish q =>
    obtain ⟨z,y,⟨found,_⟩,_,_,dst,_⟩ := (finish_ok ..).mp ok
    cases Option.some.inj (found.symm.trans hit)
    exact Option.isSome_iff_exists.mpr ⟨y,dst⟩

/-- The observer specifies just the changed identifiers and fresh creation slots. -/
def covers (p : Scheme) (r : Roster) (s : Ledger) (a : Action) : Prop :=
  (run p s a).code = 0 → match a with
  | .issue _ t seq _ _ _ =>
    let k := key p.index ⟨t.src,seq⟩
    s.escrows k = none ∧ k ∈ r.keys ∧ t.src ∈ r.people
  | .close _ op =>
    let k := key p.index (target op)
    k ∈ r.keys ∧ ∀ e, s.escrows k = some e → payee e op ∈ r.people

def covered (p : Scheme) (r : Roster) (s : Ledger) : List Action → Prop
  | [] => True
  | a :: as => sized a ∧ covers p r s a ∧ covered p r (run p s a).state as

theorem whole_trace (p : Scheme) (r : Roster) (s : Ledger) (as : List Action)
    (well : consistent p.index s) (scope : covered p r s as) :
    consistent p.index (final p s as) ∧ supply r (final p s as) = supply r s := by
  induction as generalizing s with
  | nil => exact ⟨well,rfl⟩
  | cons a tail ih =>
    rw [covered] at scope
    have vis : visible p r s a := by
      intro ok
      have coverage := scope.2.1 ok
      cases a with
      | issue => exact coverage
      | close ctx op =>
        exact ⟨coverage.1,fun e hit => ⟨coverage.2 e hit,payee_exists well ok hit⟩⟩
    obtain ⟨valid,same⟩ := ih _ (consistent_step well scope.1) scope.2.2
    exact ⟨valid,same.trans (step _ _ _ _ vis)⟩

theorem ledger_ext {s v : Ledger} (a : s.accounts = v.accounts) (b : s.escrows = v.escrows)
    (c : s.dirs = v.dirs) (d : s.approved = v.approved) : s = v := by
  cases s; cases v; simp_all

theorem refund_inverse (s : Ledger) (k : Key) (e : Entry)
    (fresh : s.escrows k = none) (own : s.dirs e.src k = none) (dst : s.dirs e.dst k = none) :
    releaseAt (openAt s k e) k e e.src = s := by
  refine ledger_ext ?_ ?_ ?_ rfl
  · funext a
    by_cases eq : a = e.src
    · subst a
      cases hit : s.accounts e.src <;> simp [releaseAt,openAt,hit,self_inverse]
    · cases hit : s.accounts a <;> simp [releaseAt,openAt,hit,eq,released]
  · funext j
    by_cases eq : j = k
    · simp [releaseAt,eq,put_same,fresh]
    · simp [releaseAt,openAt,put_other _ eq]
  · funext a j
    by_cases eq : j = k
    · by_cases src : a = e.src
      · simp [releaseAt,eq,src,put_same,own]
      · by_cases dest : a = e.dst
        · subst a
          cases opt : e.destinationNode <;> simp [releaseAt,openAt,opt,eq,src,put_same,dst]
        · simp [releaseAt,openAt,eq,src,dest]
    · have post := release_frame (openAt s k e) k e (a := e.src) (Or.inl rfl)
      exact ((post.2.2 j eq).2 a).trans (((open_frame s k e).2.2 j eq).2 a)

theorem cancel_after_create {h sha : Hash} {ctx : Context} {s : Ledger} {t : Terms} {n : Nat}
    {pseudo : Bool} {op dp : Option Nat} (ok : createCode ctx s t pseudo op dp = 0)
    (future : Context) (now : cancelTime future.parent t = 0) (actor : Nat)
    (fresh : s.escrows (key h ⟨t.src,n⟩) = none)
    (own : s.dirs t.src (key h ⟨t.src,n⟩) = none)
    (dst : s.dirs t.dst (key h ⟨t.src,n⟩) = none) :
    let v := (create h ctx s t n pseudo op dp).state
    settle h sha future v (.cancel actor ⟨t.src,n⟩) = ⟨0,s⟩ := by
  let k := key h ⟨t.src,n⟩
  let e := record ctx t n op dp
  let v := openAt s k e
  have links : linked v k e := open_links s k (by simp [e,record]; intro; simp_all)
  have win : (settle h sha future v (.cancel actor ⟨t.src,n⟩)).code = 0 :=
    (cancel_ok ..).mpr ⟨e,links,now⟩
  have post := settle_effect win links.1
  have eq : (settle h sha future v (.cancel actor ⟨t.src,n⟩)).state = s :=
    post.trans (refund_inverse s k e fresh own dst)
  simp only [create,commit,ok,if_true]
  change settle h sha future v (.cancel actor ⟨t.src,n⟩) = _
  cases res : settle h sha future v (.cancel actor ⟨t.src,n⟩)
  simp only [res] at win eq
  simp [win,eq]

/-- Synthetic branch witnesses. The index and fingerprint functions have
    the correct output width and do no cryptographic computation. -/
def scheme : Scheme := ⟨fun _ _ => 1, fun bs _ => EscrowCondition.byte bs.length⟩

def testCtx (t : Nat) : Context := { fees := ⟨100,20⟩, parent := t, cleanup35 := true, includeSeq := true }

def start : Ledger :=
  { accounts := fun a =>
      if a = 1 then some ⟨1,0,2,0,200,0,zeroDigest⟩
      else if a = 2 then some ⟨2,0,1,0,100,0,zeroDigest⟩ else none
    escrows := fun _ => none
    dirs := fun _ _ => none
    approved := fun _ _ => false }

def cb : Blob := EscrowCondition.encode (scheme.sha256 [1]) 1
def fb : Blob := EscrowCondition.witness [1]

def terms : Terms := {src := 1, dst := 2, amount := 80, finish := some 10, cancel := some 20, lock := some cb}

def ref : Ref := ⟨1,1⟩
def testKey : Key := key scheme.index ref
def issued : Outcome := run scheme start (.issue (testCtx 10) terms 1 false (some 3) (some 4))

def claim (t : Nat) (proof : Blob := fb) : Action :=
  .close (testCtx t) (.finish { actor := 3, ref := ref, cb := some cb, fb := some proof })

def refund (t : Nat) : Action := .close (testCtx t) (.cancel 3 ref)

theorem locked_example :
    issued.code = 0 ∧ drops issued.state 1 = 120 ∧ held issued.state testKey = 80 ∧
      issued.state.dirs 1 testKey = some 3 ∧ issued.state.dirs 2 testKey = some 4 ∧
      createCode (testCtx 11) start terms false (some 3) (some 4) = 139 ∧
      createCode (testCtx 10) start { terms with amount := 81 } false (some 3) (some 4) = 129 := by
  decide

theorem finish_example :
    let result := run scheme issued.state (claim 20)
    (run scheme issued.state (claim 10)).code = 139 ∧
    (run scheme issued.state (claim 11 [])).code = -299 ∧
    (run scheme issued.state (claim 11 (EscrowCondition.witness []))).code = 146 ∧
    result.code = 0 ∧ drops result.state 2 = 180 ∧ held result.state testKey = 0 ∧
    (run scheme result.state (refund 21)).code = 138 := by decide

theorem refund_example :
    let result := run scheme issued.state (refund 21)
    (run scheme issued.state (refund 20)).code = 139 ∧
      (run scheme issued.state (claim 21)).code = 139 ∧ result.code = 0 ∧
      drops result.state 1 = 200 ∧ held result.state testKey = 0 := by decide

theorem self_example :
    let out := run scheme start (.issue (testCtx 10) {terms with dst := 1} 1 false (some 3) none)
    let result := run scheme out.state (claim 20)
    out.code = 0 ∧ result.code = 0 ∧ drops result.state 1 = 200 ∧
      (result.state.accounts 1).map (·.owners) = some 0 := by decide

#print axioms single_use
#print axioms read_owner
#print axioms whole_trace
#print axioms cancel_after_create
#print axioms finish_example
#print axioms self_example

end XRPL.EscrowTrace
