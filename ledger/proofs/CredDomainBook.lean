import CredDomainOwners
import CredDomainKeys

/-! Histories of retained permissioned-domain writes and the corresponding
    owner units. A creation requires a vacant target. No artificial ledger
    result code is assigned to collisions with another existing row. -/
namespace XRPL.CredDomainBook
open CredDomain
open CredDomainKeys (digest native)

structure Write where
  x : Packet
  facts : Facts
  issuer : Nat → Bool

structure State where
  rows : Nat → Option Row
  log : Nat → List Write

inductive Action where
  | set (x : Packet) (issuer : Nat → Bool)
  | erase (id account : Nat)

structure Event where
  action : Action
  rules : Activation.Rules
  facts : Facts
  retain : Bool

def initial : State := ⟨fun _ => none,fun _ => []⟩

def observed (e : Event) : Facts := {e.facts with fixCleanup := InvariantDomain.fixed e.rules}

def target (e : Event) : Nat :=
  match e.action with
  | .set x _ => native x (observed e)
  | .erase id _ => id

def result (s : State) (e : Event) : Result :=
  match e.action with
  | .set x issuer => execute digest x issuer (s.rows (target e)) (observed e)
  | .erase id account => remove id account (s.rows (target e)) (observed e)

def eligible (s : State) (e : Event) : Bool :=
  match e.action with
  | .set x _ => setGate e.rules && (x.domain.isSome || (s.rows (target e)).isNone)
  | .erase .. => deleteGate e.rules

def retained (s : State) (e : Event) :=
  e.retain && eligible s e && (result s e).code == 0

def trace (e : Event) (prior : List Write) : List Write :=
  match e.action with
  | .set x issuer => ⟨x,observed e,issuer⟩ :: (if x.domain.isSome then prior else [])
  | .erase .. => []

def step (s : State) (e : Event) : State :=
  if retained s e then
    ⟨fun k => if k = target e then (result s e).row else s.rows k,
      fun k => if k = target e then trace e (s.log k) else s.log k⟩
  else s

def run (s : State) (es : List Event) := es.foldl step s

def Authorized (owner : Nat) (w : Write) :=
  w.x.account = owner ∧ Good digest w.x.accepted ∧ w.x.domain ≠ some 0 ∧
    w.facts.ownerPresent = true ∧ Issued w.issuer w.x.accepted

def Creator (id : Nat) (r : Row) (first : Write) :=
  Authorized r.owner first ∧ first.x.domain = none ∧ native first.x first.facts = id ∧
    first.facts.page = some r.page ∧ first.facts.reserve ≤ first.facts.balance ∧
    seq first.x first.facts.fixCleanup = r.sequence ∧ r.sponsor = none

def Change (id : Nat) (r : Row) (w : Write) :=
  Authorized r.owner w ∧ w.x.domain = some id

def History (id : Nat) (r : Row) (log : List Write) :=
  Stored r ∧
  (∃ first changes, log = changes ++ [first] ∧ Creator id r first ∧
    ∀ w ∈ changes, Change id r w) ∧
  ∃ w older, log = w :: older ∧ Authorized r.owner w ∧
    r.accepted = DomainCredentials.makeSorted w.x.accepted ∧ r.accepted.Perm w.x.accepted

def Backed (s : State) :=
  ∀ id, match s.rows id with
  | none => s.log id = []
  | some r => History id r (s.log id)

variable {s : State} {id account : Nat} {r : Row} {x : Packet} {issuer : Nat → Bool} {e : Event}

theorem initial_ok : Backed initial := fun _ => rfl

theorem history (ok : Backed s) (h : s.rows id = some r) : History id r (s.log id) := by
  have good := ok id
  rwa [h] at good

theorem stored (ok : Backed s) (h : s.rows id = some r) : Stored r :=
  (history ok h).1

theorem latest (ok : Backed s) (h : s.rows id = some r) :
    ∃ w older, s.log id = w::older ∧ w.x.account = r.owner ∧
      r.accepted.Perm w.x.accepted ∧ Good digest w.x.accepted := by
  obtain ⟨w,older,log,auth,_,p⟩ := (history ok h).2.2
  exact ⟨w,older,log,auth.1,p,auth.2.1⟩

theorem provenance (ok : Backed s) (h : s.rows id = some r) :
    ∃ first changes, s.log id = changes ++ [first] ∧ Creator id r first ∧
      ∀ w ∈ changes, Change id r w :=
  (history ok h).2.1

theorem frame (s : State) (e : Event) (away : id ≠ target e) :
    (step s e).rows id = s.rows id ∧ (step s e).log id = s.log id := by
  simp [step,away]; split <;> simp [away]

theorem retained_iff : retained s e = true ↔
    e.retain = true ∧ eligible s e = true ∧ (result s e).code = 0 := by
  simp [retained,and_assoc]

theorem selected (yes : retained s e = true) :
    (step s e).rows (target e) = (result s e).row ∧
      (step s e).log (target e) = trace e (s.log (target e)) := by
  simp [step,yes]

theorem set_target (kind : e.action = .set x issuer) :
    target e = native x (observed e) := by simp [target,kind]

theorem explicitly (kind : e.action = .set x issuer) (given : x.domain ≠ none) :
    x.domain = some (target e) := by
  rw [set_target kind]
  cases h : x.domain <;> simp [native,CredDomainKeys.resolve,h] at *

theorem set_success (yes : retained s e = true) (kind : e.action = .set x issuer) :
    (execute digest x issuer (s.rows (target e)) (observed e)).code = 0 :=
  by simpa only [result,kind] using (retained_iff.mp yes).2.2

theorem vacant (yes : retained s e = true) (kind : e.action = .set x issuer)
    (new : x.domain = none) : s.rows (target e) = none := by
  have allowed := (retained_iff.mp yes).2.1
  simp only [eligible,kind,new,Option.isSome_none,Bool.false_or,Bool.and_eq_true,
    Option.isNone_iff_eq_none] at allowed
  exact allowed.2

theorem recorded (ok : Backed s) (yes : retained s e = true) (kind : e.action = .set x issuer) :
    ∃ row, (result s e).row = some row ∧ History (target e) row (trace e (s.log (target e))) := by
  have pass := set_success yes kind
  obtain ⟨hf,hc,_⟩ := success pass
  obtain ⟨good,nz⟩ := flight_iff.mp hf
  obtain ⟨hp,iss,_⟩ := claim_iff.mp hc
  obtain ⟨row,eq,owner,ordered,valid,_,perm⟩ := installed pass
  have auth : Authorized row.owner ⟨x,observed e,issuer⟩ := ⟨owner.symm,good,nz,hp,iss⟩
  refine ⟨row,by simpa only [result,kind],valid,?_,?_⟩
  · by_cases new : x.domain = none
    · obtain ⟨page,found,effect⟩ := created pass new
      have bal := ((create_iff new).mp pass).2.2.2.1
      rw [effect] at eq
      have same : fresh x (observed e) page = row := Option.some.inj eq
      refine ⟨⟨x,observed e,issuer⟩,[],by simp [trace,kind,new],?_,by simp⟩
      rw [←same] at auth ⊢
      exact ⟨auth,new,(set_target kind).symm,found,bal,rfl,rfl⟩
    obtain ⟨prior,before,_,effect⟩ := updated pass new
    obtain ⟨first,changes,log,origin,updates⟩ := provenance ok before
    rw [effect] at eq
    have same : change x prior = row := Option.some.inj eq
    refine ⟨first,⟨x,observed e,issuer⟩::changes,?_,?_,?_⟩
    · simp [trace,kind,log,Option.isSome_iff_ne_none.mpr new]
    · rw [←same]; exact origin
    intro w mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨auth,explicitly kind new⟩
    rw [←same]; exact updates w later
  exact ⟨⟨x,observed e,issuer⟩,_,by rw [trace,kind],auth,ordered,perm⟩

theorem preserved (ok : Backed s) (e : Event) : Backed (step s e) := by
  intro k
  by_cases away : k = target e
  · subst k
    cases retainedNow : retained s e with
    | false => simpa only [step,retainedNow,Bool.false_eq_true,if_false] using ok (target e)
    | true =>
      obtain ⟨resulting,record⟩ := selected retainedNow
      rw [resulting,record]
      cases kind : e.action with
      | set x issuer =>
        obtain ⟨row,h,good⟩ := recorded ok retainedNow kind
        rw [h]; exact good
      | erase id account =>
        have pass : (remove id account (s.rows (target e)) (observed e)).code = 0 := by
          simpa only [result,kind] using (retained_iff.mp retainedNow).2.2
        simp only [result,kind,removed pass,trace]
  rw [(frame s e away).1,(frame s e away).2]
  exact ok k

theorem repeated (ok : Backed s) (es : List Event) : Backed (run s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons a es ih => exact ih (preserved ok a)


def source (e : Event) (id : Nat) (w : Write) :=
  e.action = .set w.x w.issuer ∧ w.facts = observed e ∧ id = target e ∧
    e.retain = true ∧ setGate e.rules = true

def Produced (s : State) (e : Event) (id : Nat) (w : Write) :=
  source e id w ∧ retained s e = true

variable {w : Write} {es : List Event}

theorem produced (yes : retained s e = true) (kind : e.action = .set x issuer) :
    Produced s e (target e) ⟨x,observed e,issuer⟩ := by
  obtain ⟨keep,possible,_⟩ := retained_iff.mp yes
  simp only [eligible,kind,Bool.and_eq_true] at possible
  exact ⟨⟨kind,rfl,rfl,keep,possible.1⟩,yes⟩

theorem logged_step (m : w ∈ (step s e).log id) : w ∈ s.log id ∨ Produced s e id w := by
  by_cases atKey : id = target e
  · subst id
    cases h : retained s e with
    | false => exact .inl (by simpa [step,h] using m)
    | true =>
      rw [(selected h).2] at m
      cases kind : e.action with
      | erase _ _ => simp [trace,kind] at m
      | set x issuer =>
        rw [trace,kind] at m
        rcases List.mem_cons.mp m with rfl|prior
        · exact .inr (produced h kind)
        split at prior
        · exact .inl prior
        contradiction
  exact .inl ((frame s e atKey).2 ▸ m)

theorem from_step (s : State) (e : Event) (id : Nat) (w : Write)
    (m : w ∈ (step s e).log id) : w ∈ s.log id ∨ source e id w :=
  (logged_step m).imp (fun h => h) (fun h => h.1)

theorem logged (m : w ∈ (run s es).log id) :
    w ∈ s.log id ∨ ∃ before e after,
      es = before ++ e :: after ∧ Produced (run s before) e id w := by
  induction es generalizing s with
  | nil => exact .inl m
  | cons e es ih =>
    rcases ih (s := step s e) m with early|⟨before,item,after,eq,h⟩
    · rcases logged_step early with prior|fresh
      · exact .inl prior
      exact .inr ⟨[],e,es,rfl,fresh⟩
    exact .inr ⟨e::before,item,after,by rw [eq]; rfl,h⟩

def Quiet (id : Nat) (s : State) : List Event → Prop
  | [] => True
  | e::rest => (retained s e = true → id ≠ target e) ∧ Quiet id (step s e) rest

theorem unchanged_step (skip : retained s e = true → id ≠ target e) :
    (step s e).rows id = s.rows id ∧ (step s e).log id = s.log id := by
  cases h : retained s e with
  | false => simp [step,h]
  | true => exact frame _ _ (skip h)

theorem quiet (q : Quiet id s es) :
    (run s es).rows id = s.rows id ∧ (run s es).log id = s.log id := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨skip,tail⟩ := q
    obtain ⟨row,log⟩ := unchanged_step skip
    obtain ⟨r,l⟩ := ih tail
    exact ⟨r.trans row,l.trans log⟩

theorem most_recent {older : List Write} (m : (run s es).log id = w::older) :
    (s.log id = w::older ∧ Quiet id s es) ∨ ∃ before e after,
      es = before ++ e :: after ∧ Produced (run s before) e id w ∧
      Quiet id (step (run s before) e) after := by
  induction es generalizing s with
  | nil => exact .inl ⟨m,trivial⟩
  | cons e es ih =>
    rcases ih (s := step s e) m with ⟨head,q⟩|⟨before,item,after,eq,h,tail⟩
    · by_cases skip : retained s e = true → id ≠ target e
      · exact .inl ⟨(unchanged_step skip).2.symm.trans head,skip,q⟩
      have yes : retained s e = true := by
        cases h : retained s e
        · exact (skip (by simp [h])).elim
        rfl
      have eq : id = target e := by
        by_cases h : id = target e
        · exact h
        exact (skip (fun _ => h)).elim
      subst id
      rw [(selected yes).2] at head
      cases kind : e.action with
      | erase _ _ => simp [trace,kind] at head
      | set x issuer =>
        rw [trace,kind] at head
        cases (List.cons.inj head).1
        exact .inr ⟨[],e,es,rfl,produced yes kind,q⟩
    exact .inr ⟨e::before,item,after,by rw [eq]; rfl,h,tail⟩

theorem last_authorized (h : (run initial es).rows id = some r) :
    ∃ before e after w,
      es = before ++ e :: after ∧ Produced (run initial before) e id w ∧
      Quiet id (step (run initial before) e) after ∧
      Authorized r.owner w ∧ r.accepted.Perm w.x.accepted := by
  obtain ⟨v,older,m,auth,_,p⟩ := (history (repeated initial_ok es) h).2.2
  rcases most_recent m with ⟨bad,_⟩ | ⟨before,e,after,eq,hit,q⟩
  · contradiction
  exact ⟨before,e,after,v,eq,hit,q,auth,p⟩


theorem creator_event (h : (run initial es).rows id = some r) :
    ∃ before e after first,
      es = before ++ e :: after ∧ Produced (run initial before) e id first ∧
      (run initial before).rows id = none ∧ Creator id r first := by
  obtain ⟨first,changes,log,origin,_⟩ := provenance (repeated initial_ok es) h
  have m : first ∈ (run initial es).log id := by simp [log]
  rcases logged m with bad|⟨before,item,after,eq,hit⟩
  · contradiction
  have wasEmpty := vacant hit.2 hit.1.1 origin.2.1
  rw [←hit.1.2.2.1] at wasEmpty
  exact ⟨before,item,after,first,eq,hit,wasEmpty,origin⟩

theorem recorded_updates (h : (run initial es).rows id = some r) :
    ∃ first changes, (run initial es).log id = changes ++ [first] ∧ Creator id r first ∧
      ∀ w ∈ changes, Change id r w ∧ ∃ before e after prior,
        es = before ++ e :: after ∧ Produced (run initial before) e id w ∧
        (run initial before).rows id = some prior ∧ prior.owner = r.owner := by
  obtain ⟨first,changes,log,origin,all⟩ := provenance (repeated initial_ok es) h
  refine ⟨first,changes,log,origin,?_⟩
  intro w mem
  have change := all w mem
  have m : w ∈ (run initial es).log id := by rw [log]; exact List.mem_append_left _ mem
  rcases logged m with bad|⟨before,item,after,eq,hit⟩
  · contradiction
  have pass := set_success hit.2 hit.1.1
  obtain ⟨prior,prev,own,_⟩ := updated pass (by simp [change.2])
  rw [←hit.1.2.2.1] at prev
  exact ⟨change,before,item,after,prior,eq,hit,prev,own.trans change.1.1⟩

open CredActions (UnitOwner amount)
open CredDomainOwners (units move)

def movement (p : UnitOwner → Bool) (s : State) (e : Event) : Int :=
  if retained s e then move p (s.rows (target e)) (result s e) else 0

def charge (p : UnitOwner → Bool) (id : Nat) (s : State) (e : Event) : Int :=
  if id = target e then movement p s e else 0

def tally (p : UnitOwner → Bool) (id : Nat) (s : State) : List Event → Int
  | [] => 0
  | e::es => charge p id s e + tally p id (step s e) es

theorem movement_iff (p : UnitOwner → Bool) (s : State) (e : Event) :
    amount p (units ((step s e).rows (target e))) =
      amount p (units (s.rows (target e))) + movement p s e := by
  cases yes : retained s e with
  | false => simp [step,yes,movement]
  | true =>
    rw [(selected yes).1,movement,if_pos yes]
    cases kind : e.action with
    | set x issuer =>
      rw [result,kind]
      exact CredDomainOwners.set_projection (vacant yes kind) p
    | erase id account =>
      rw [result,kind]
      exact CredDomainOwners.delete_projection p

theorem unit_step (p : UnitOwner → Bool) (id : Nat) (s : State) (e : Event) :
    amount p (units ((step s e).rows id)) = amount p (units (s.rows id)) + charge p id s e := by
  by_cases same : id = target e
  · subst id
    rw [charge,if_pos rfl]
    exact movement_iff p s e
  simp [charge,same,(frame s e same).1]

theorem totals (p : UnitOwner → Bool) (id : Nat) (s : State) (es : List Event) :
    amount p (units ((run s es).rows id)) = amount p (units (s.rows id)) + tally p id s es := by
  induction es generalizing s with
  | nil => simp [run,tally]
  | cons e es ih =>
    rw [show run s (e::es) = run (step s e) es from rfl,ih,unit_step,tally,Int.add_assoc]

theorem from_empty (p : UnitOwner → Bool) (id : Nat) (es : List Event) :
    tally p id initial es =
      if ((run initial es).rows id).any (fun r => p (r.owner,r.sponsor)) then 1 else 0 := by
  have sum := totals p id initial es
  cases found : (run initial es).rows id <;> rw [found] at sum <;>
    simpa [initial,amount,units] using sum.symm

theorem owner_unit (id a : Nat) (es : List Event) :
    tally (fun u => u.1 == a) id initial es = 1 ↔
      ∃ r, (run initial es).rows id = some r ∧ r.owner = a := by
  rw [from_empty]
  cases (run initial es).rows id <;> simp

theorem sponsor_unit (id a : Nat) (es : List Event) :
    tally (fun u => u.2 == some a) id initial es = 0 := by
  rw [from_empty]
  cases h : (run initial es).rows id with
  | none => rfl
  | some row =>
    obtain ⟨first,_,_,origin,_⟩ := provenance (repeated initial_ok es) h
    have empty := origin.2.2.2.2.2.2
    simp [empty]


def count (p : UnitOwner → Bool) (s : State) (id : Nat) := amount p (units (s.rows id))

def total (p : UnitOwner → Bool) (s : State) (ids : List Nat) := (ids.map (count p s)).sum

def journal (p : UnitOwner → Bool) (s : State) : List Event → Int
  | [] => 0
  | e::es => movement p s e + journal p (step s e) es

variable {ids : List Nat}

theorem int_sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h t => exact h.trans t

theorem sum_step (p : UnitOwner → Bool) (s : State) (e : Event)
    (unique : ids.Nodup) (hit : target e ∈ ids) :
    total p (step s e) ids = total p s ids + movement p s e := by
  have rearrange : ((target e)::ids.erase (target e)).Perm ids :=
    List.cons_perm_iff_perm_erase.mpr ⟨hit,.refl _⟩
  have same : (ids.erase (target e)).map (count p (step s e)) =
      (ids.erase (target e)).map (count p s) := by
    apply List.map_congr_left
    intro k mem
    rw [count,count,(frame s e (unique.mem_erase_iff.mp mem).1).1]
  have line : count p (step s e) (target e) = count p s (target e) + movement p s e :=
    movement_iff p s e
  rw [total,total,←int_sum_perm (rearrange.map (count p (step s e))),
    ←int_sum_perm (rearrange.map (count p s)),List.map_cons,List.map_cons,same,
    List.sum_cons,List.sum_cons,line]
  omega

theorem balance (p : UnitOwner → Bool) (s : State)
    (unique : ids.Nodup) (cover : ∀ e ∈ es, target e ∈ ids) :
    journal p s es = total p (run s es) ids - total p s ids := by
  induction es generalizing s with
  | nil => simp [journal,run]
  | cons e es ih =>
    rw [journal,show run s (e::es) = run (step s e) es from rfl,
      ih _ (fun event mem => cover event (List.mem_cons_of_mem _ mem)),
      sum_step p s e unique (cover e List.mem_cons_self)]
    omega

theorem initial_count (p : UnitOwner → Bool) (ids : List Nat) : total p initial ids = 0 := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    have z : count p initial a = 0 := rfl
    rw [total,List.map_cons,List.sum_cons,z,Int.zero_add]
    exact ih

theorem burden (p : UnitOwner → Bool) (unique : ids.Nodup)
    (cover : ∀ e ∈ es, target e ∈ ids) :
    journal p initial es = total p (run initial es) ids := by
  rw [balance p initial unique cover,initial_count,Int.sub_zero]

end XRPL.CredDomainBook
