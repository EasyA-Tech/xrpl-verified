import CredentialPolicy

/-! Type-specific credential decisions on decoded fields and a single keyed row.
    The effects record unit changes after local rollback. -/
namespace XRPL.CredActions

abbrev Key := Nat × Nat × List Nat
abbrev UnitOwner := Nat × Option Nat

inductive Op where
  | create (subject : Nat) (uri : Option (List Nat)) (expiry : Option Nat)
  | accept (issuer : Nat)
  | delete (subject issuer : Option Nat)
  deriving DecidableEq, Repr

structure Packet where
  account : Nat
  kind : List Nat
  action : Op
  deriving DecidableEq, Repr

structure Row where
  subject : Nat
  issuer : Nat
  kind : List Nat
  uri : Option (List Nat)
  expiry : Option Nat
  accepted : Bool
  issuerPage : Nat
  subjectPage : Option Nat
  sponsor : Option Nat
  deriving DecidableEq, Repr

structure Facts where
  close : Nat
  fix33 : Bool := false
  subjectExists : Bool := true
  issuerExists : Bool := true
  pseudo : Bool := false
  sponsorCode : Int := 0
  reserve : Int := 0
  sponsor : Option Nat := none
  issuerPage : Option Nat := some 0
  subjectPage : Option Nat := some 0
  removeIssuer : Bool := true
  removeSubject : Bool := true
  deriving DecidableEq, Repr

structure Result where
  code : Int
  row : Option Row
  released : Option UnitOwner
  charged : Option UnitOwner
  deriving DecidableEq, Repr

def key (x : Packet) : Key :=
  match x.action with
  | .create subject _ _ => (subject,x.account,x.kind)
  | .accept issuer => (x.account,issuer,x.kind)
  | .delete subject issuer => (subject.getD x.account,issuer.getD x.account,x.kind)

def Row.key (r : Row) : Key := (r.subject,r.issuer,r.kind)

def owner (r : Row) := if r.accepted then r.subject else r.issuer
def unitOwner (r : Row) : UnitOwner := (owner r,r.sponsor)
def units (old : Option Row) := old.map unitOwner

def delta (out : Result) (a : Nat) : Int :=
  (if out.charged.map Prod.fst = some a then 1 else 0) -
  (if out.released.map Prod.fst = some a then 1 else 0)

def time (n : Nat) : CredentialPolicy.Time :=
  ⟨n % (2^32),Nat.mod_lt _ (by decide)⟩

def asPolicy (r : Row) : CredentialPolicy.Row :=
  ⟨r.subject,r.accepted,r.expiry.map time⟩

def expired (close : Nat) (expiry : Option Nat) : Bool :=
  expiry.any (fun e => decide (e < close))

def mask (fixFlags : Bool) : Nat := if fixFlags then 0x3fffffff else 0

def gate (enabled : Bool) : Int := if enabled then 0 else -273

def sized (v : List Nat) (limit : Nat) : Bool :=
  decide (0 < v.length ∧ v.length ≤ limit)

def flight (x : Packet) : Int :=
  match x.action with
  | .create s uri _ =>
    if s = 0 ∨ uri.any (fun b => !sized b 256) ∨ !sized x.kind 64 then -299 else 0
  | .accept i =>
    if i = 0 then -268 else if !sized x.kind 64 then -299 else 0
  | .delete s i =>
    if s = none ∧ i = none then -299
    else if s = some 0 ∨ i = some 0 then -268
    else if !sized x.kind 64 then -299 else 0

def claim (x : Packet) (old : Option Row) (f : Facts) : Int :=
  match x.action with
  | .create .. =>
    if !f.subjectExists then 138
    else if old.isSome then 149
    else if f.fix33 && f.pseudo then 196 else 0
  | .accept _ =>
    if !f.issuerExists then 133
    else match old with
      | none => 140
      | some r => if r.accepted then 149 else 0
  | .delete .. => if old.isNone then 140 else 0

def stop (code : Int) (old : Option Row) : Result := ⟨code,old,none,none⟩

def eraseCode (r : Row) (f : Facts) : Int :=
  if !f.issuerExists then 144
  else if !f.removeIssuer then -195
  else if r.subject = r.issuer then 0
  else if !f.subjectExists then 144
  else if !f.removeSubject then -195
  else 0

def erase (old : Option Row) (f : Facts) (code : Int := 0) : Result :=
  match old with
  | none => stop 140 none
  | some r =>
    if eraseCode r f ≠ 0 then stop (eraseCode r f) old
    else ⟨code,none,some (unitOwner r),none⟩

def fresh (x : Packet) (s : Nat) (uri : Option (List Nat)) (expiry : Option Nat)
    (f : Facts) (page : Nat) : Row :=
  ⟨s,x.account,x.kind,uri,expiry,s == x.account,page,
    if s = x.account then none else f.subjectPage,f.sponsor⟩

def create (x : Packet) (s : Nat) (uri : Option (List Nat)) (expiry : Option Nat)
    (old : Option Row) (f : Facts) : Result :=
  if expired f.close expiry then stop 148 old
  else if !f.issuerExists then stop (-192) old
  else if f.sponsorCode ≠ 0 then stop f.sponsorCode old
  else if f.reserve ≠ 0 then stop f.reserve old
  else match f.issuerPage with
    | none => stop 121 old
    | some page =>
      if s ≠ x.account ∧ f.subjectPage.isNone then stop 121 old
      else ⟨0,some (fresh x s uri expiry f page),none,some (x.account,f.sponsor)⟩

def changed (r : Row) (f : Facts) : Row := {r with accepted := true,sponsor := f.sponsor}

def accept (subject issuer : Nat) (old : Option Row) (f : Facts) : Result :=
  if !f.subjectExists || !f.issuerExists then stop (-192) old
  else if f.sponsorCode ≠ 0 then stop f.sponsorCode old
  else if f.reserve ≠ 0 then stop f.reserve old
  else match old with
    | none => stop (-192) old
    | some r =>
      if expired f.close r.expiry then erase old f 148
      else ⟨0,some (changed r f),some (issuer,r.sponsor),some (subject,f.sponsor)⟩

def remove (account subject issuer : Nat) (old : Option Row) (f : Facts) : Result :=
  match old with
  | none => stop (-192) old
  | some r =>
    if subject ≠ account ∧ issuer ≠ account ∧ !(expired f.close r.expiry) then stop 139 old
    else erase old f

def apply (x : Packet) (old : Option Row) (f : Facts) : Result :=
  match x.action with
  | .create s uri e => create x s uri e old f
  | .accept i => accept x.account i old f
  | .delete s i => remove x.account (s.getD x.account) (i.getD x.account) old f

def execute (x : Packet) (old : Option Row) (f : Facts) : Result :=
  if flight x ≠ 0 then stop (flight x) old
  else if claim x old f ≠ 0 then stop (claim x old f) old
  else apply x old f

theorem gate_iff {enabled : Bool} : gate enabled = 0 ↔ enabled = true := by
  cases enabled <;> decide

def Well (r : Row) : Prop :=
  r.subject ≠ 0 ∧ sized r.kind 64 = true ∧ (∀ b, r.uri = some b → sized b 256 = true) ∧
  (r.subject = r.issuer → r.accepted = true) ∧ (r.subjectPage = none ↔ r.subject = r.issuer)

def AtKey (k : Key) (old : Option Row) : Prop :=
  ∀ r, old = some r → r.key = k ∧ Well r

variable {x : Packet} {old : Option Row} {f : Facts} {r : Row} {k : Key}
  {s i a close page : Nat} {uri : Option (List Nat)} {e subject issuer : Option Nat}
  {code : Int}

theorem at_none : AtKey k none := by simp [AtKey]

theorem at_some : AtKey k (some r) ↔ r.key = k ∧ Well r := by simp [AtKey]

theorem execute_iff : (execute x old f).code = 0 ↔
    flight x = 0 ∧ claim x old f = 0 ∧ (apply x old f).code = 0 := by
  by_cases g : flight x = 0 <;> by_cases h : claim x old f = 0 <;>
    simp [execute,g,h,stop]

theorem executed (ok : (execute x old f).code = 0) :
    execute x old f = apply x old f := by
  obtain ⟨g,h,_⟩ := execute_iff.mp ok
  simp [execute,g,h]

theorem expired_iff : expired close e = true ↔ ∃ t, e = some t ∧ t < close := by
  cases e <;> simp [expired]

theorem live_iff : expired close e = false ↔ ∀ t, e = some t → close ≤ t := by
  cases e <;> simp [expired]

theorem policy_expiry (now : close < 2^32)
    (width : ∀ t, r.expiry = some t → t < 2^32) :
    CredentialPolicy.expired (time close) (asPolicy r) = expired close r.expiry := by
  apply Bool.eq_iff_iff.mpr
  rw [CredentialPolicy.expiry_iff,expired_iff]
  cases h : r.expiry with
  | none => simp [asPolicy,h]
  | some n => simp [asPolicy,h,time,Nat.mod_eq_of_lt now,Nat.mod_eq_of_lt (width n h)]

theorem policy_owner (accepted : r.accepted = true) :
    (asPolicy r).subject = owner r ∧ (asPolicy r).accepted = true := by
  simp [owner,asPolicy,accepted]

theorem create_flight (op : x.action = .create s uri e) : flight x = 0 ↔
    s ≠ 0 ∧ (∀ b, uri = some b → sized b 256 = true) ∧ sized x.kind 64 = true := by
  cases uri <;> simp [flight,op,CommonStages.ite_eq_iff]

theorem accept_flight (op : x.action = .accept i) :
    flight x = 0 ↔ i ≠ 0 ∧ sized x.kind 64 = true := by
  simp [flight,op,CommonStages.ite_eq_iff]

theorem delete_flight (op : x.action = .delete subject issuer) :
    flight x = 0 ↔ (subject ≠ none ∨ issuer ≠ none) ∧
    subject ≠ some 0 ∧ issuer ≠ some 0 ∧ sized x.kind 64 = true := by
  cases subject <;> cases issuer <;> simp [flight,op,CommonStages.ite_eq_iff,and_assoc]

theorem create_claim (op : x.action = .create s uri e) :
    claim x old f = 0 ↔ f.subjectExists = true ∧ old = none ∧ (f.fix33 = true → f.pseudo = false) := by
  cases old <;> simp [claim,op,CommonStages.ite_eq_iff]

theorem accept_claim (op : x.action = .accept i) :
    claim x old f = 0 ↔ f.issuerExists = true ∧ ∃ row, old = some row ∧ row.accepted = false := by
  cases old <;> simp [claim,op,CommonStages.ite_eq_iff]

theorem delete_claim (op : x.action = .delete subject issuer) :
    claim x old f = 0 ↔ old ≠ none := by
  cases old <;> simp [claim,op,CommonStages.ite_eq_iff]

def amount (p : UnitOwner → Bool) (u : Option UnitOwner) : Int := if u.any p then 1 else 0

def move (p : UnitOwner → Bool) (out : Result) := amount p out.charged - amount p out.released

inductive Effect (k : Key) : Option Row → Result → Prop where
  | failed (prior : Option Row) (n : Int) (nonzero : n ≠ 0) : Effect k prior (stop n prior)
  | created (newRow : Row) (valid : AtKey k (some newRow)) :
      Effect k none ⟨0,some newRow,none,some (unitOwner newRow)⟩
  | transferred (prior next : Row) (valid : AtKey k (some next))
      (before : prior.accepted = false) (after : next.accepted = true) :
      Effect k (some prior) ⟨0,some next,some (unitOwner prior),some (unitOwner next)⟩
  | removed (prior : Row) (n : Int) (result : n = 0 ∨ n = 148) :
      Effect k (some prior) ⟨n,none,some (unitOwner prior),none⟩

theorem erase_effect (h : code = 0 ∨ code = 148) : Effect k old (erase old f code) := by
  cases old with
  | none => exact .failed _ _ (by decide)
  | some row =>
    simp only [erase]
    split
    · exact .failed _ _ (by assumption)
    · exact .removed row code h

theorem fresh_ok (op : x.action = .create s uri e) (flightOK : flight x = 0)
    (dir : s ≠ x.account → f.subjectPage ≠ none) :
    AtKey (key x) (some (fresh x s uri e f page)) ∧
    unitOwner (fresh x s uri e f page) = (x.account,f.sponsor) := by
  obtain ⟨nz,size,len⟩ := (create_flight op).mp flightOK
  by_cases same : s = x.account
  · simp [at_some,Well,fresh,unitOwner,owner,key,op,Row.key,same,len,same ▸ nz]
    exact size
  · simp [at_some,Well,fresh,unitOwner,owner,key,op,Row.key,same,len,nz,dir same]
    exact size

theorem create_effect (op : x.action = .create s uri e) (flightOK : flight x = 0)
    (claimOK : claim x old f = 0) :
    Effect (key x) old (create x s uri e old f) := by
  obtain ⟨_,rfl,_⟩ := (create_claim op).mp claimOK
  unfold create
  split
  · exact .failed _ _ (by decide)
  split
  · exact .failed _ _ (by decide)
  split
  · exact .failed _ _ (by assumption)
  split
  · exact .failed _ _ (by assumption)
  cases h : f.issuerPage with
  | none => exact .failed _ _ (by decide)
  | some p =>
    simp only
    split
    · exact .failed _ _ (by decide)
    · rename_i present
      have ok := fresh_ok (f := f) (page := p) op flightOK (by simpa using present)
      rw [← ok.2]
      exact .created _ ok.1

theorem changed_ok (ok : AtKey k (some r)) :
    AtKey k (some (changed r f)) := by
  obtain ⟨eq,nz,len,size,_,node⟩ := at_some.mp ok
  exact at_some.mpr ⟨eq,nz,len,size,fun _ => rfl,node⟩

theorem accept_effect (op : x.action = .accept i) (ok : AtKey (key x) old)
    (claimOK : claim x old f = 0) :
    Effect (key x) old (accept x.account i old f) := by
  obtain ⟨_,row,rfl,before⟩ := (accept_claim op).mp claimOK
  have keys := (at_some.mp ok).1
  simp only [Row.key,key,op,Prod.mk.injEq] at keys
  have prior : unitOwner row = (i,row.sponsor) := by simp [unitOwner,owner,before,keys.2.1]
  have next : unitOwner (changed row f) = (x.account,f.sponsor) := by
    simp [unitOwner,owner,changed,keys.1]
  simp only [accept]
  split
  · exact .failed _ _ (by decide)
  split
  · exact .failed _ _ (by assumption)
  split
  · exact .failed _ _ (by assumption)
  split
  · exact erase_effect (.inr rfl)
  · rw [← prior,← next]
    exact .transferred _ _ (changed_ok ok) before rfl

theorem remove_effect : Effect k old (remove a s i old f) := by
  cases old with
  | none => exact .failed _ _ (by decide)
  | some row =>
    simp only [remove]
    split
    · exact .failed _ _ (by decide)
    · exact erase_effect (.inl rfl)

theorem effect (ok : AtKey (key x) old) : Effect (key x) old (execute x old f) := by
  unfold execute
  split
  · exact .failed _ _ (by assumption)
  split
  · exact .failed _ _ (by assumption)
  rename_i g h
  have pass : flight x = 0 := Decidable.not_not.mp g
  have good : claim x old f = 0 := Decidable.not_not.mp h
  cases op : x.action with
  | create sub u t =>
    simp only [apply,op]
    exact create_effect op pass good
  | accept iss =>
    simp only [apply,op]
    exact accept_effect op ok good
  | delete sub iss =>
    simp only [apply,op]
    exact remove_effect

theorem preserves (ok : AtKey (key x) old) : AtKey (key x) (execute x old f).row := by
  suffices ∀ prior out, AtKey (key x) prior → Effect (key x) prior out → AtKey (key x) out.row from
    this old _ ok (effect ok)
  intro prior out good h
  cases h with
  | failed => exact good
  | created _ valid => exact valid
  | transferred _ _ valid _ _ => exact valid
  | removed => exact at_none

theorem balance {out : Result} (h : Effect k old out) (p : UnitOwner → Bool) :
    amount p (units out.row) = amount p (units old) + move p out := by
  have zero : amount p none = 0 := rfl
  cases h <;> simp [move,stop,units,zero] <;> omega

theorem projection (ok : AtKey (key x) old) (p : UnitOwner → Bool) :
    amount p (units (execute x old f).row) =
      amount p (units old) + move p (execute x old f) :=
  balance (effect ok) p

theorem owner_movement (a : Nat) (out : Result) :
    move (fun u => u.1 == a) out = delta out a := by
  cases h : out.charged <;> cases k : out.released <;>
    simp [move,amount,delta,h,k]

theorem owner_change (ok : AtKey (key x) old) (a : Nat) :
    amount (fun u => u.1 == a) (units (execute x old f).row) =
      amount (fun u => u.1 == a) (units old) + delta (execute x old f) a := by
  rw [projection ok,owner_movement]

theorem rollback (ok : AtKey (key x) old)
    (bad : (execute x old f).code ≠ 0) (other : (execute x old f).code ≠ 148) :
    execute x old f = stop (execute x old f).code old := by
  suffices ∀ prior out, Effect (key x) prior out → out.code ≠ 0 → out.code ≠ 148 →
      out = stop out.code prior from this _ _ (effect ok) bad other
  intro prior out h lo hi
  cases h with
  | failed => rfl
  | created | transferred => exact (lo rfl).elim
  | removed _ _ ret => exact (hi (ret.resolve_left lo)).elim

theorem erase_iff : eraseCode r f = 0 ↔
    f.issuerExists = true ∧ f.removeIssuer = true ∧
      (r.subject = r.issuer ∨ (f.subjectExists = true ∧ f.removeSubject = true)) := by
  by_cases same : r.subject = r.issuer <;>
    simp [eraseCode,same,CommonStages.ite_eq_iff]

theorem erased (ok : eraseCode r f = 0) :
    erase (some r) f code = ⟨code,none,some (unitOwner r),none⟩ := by
  simp [erase,ok]

theorem erase_failed (err : eraseCode r f ≠ 0) :
    erase (some r) f code = stop (eraseCode r f) (some r) := by
  simp [erase,err]


end XRPL.CredActions
