import Std

/-! DIDSet and DIDDelete. A projection of the mutable view for one account.
    All numeric TERs are signed. No fee or sequence handling is included. -/
namespace XRPL.DID

abbrev Field := Option (List UInt8)

structure Fields where
  uri : Field := none
  document : Field := none
  data : Field := none
  deriving DecidableEq, Repr

def absent (x : Fields) : Bool := x.uri.isNone && x.document.isNone && x.data.isNone
def blank (x : Fields) : Bool :=
  x.uri == some [] && x.document == some [] && x.data == some []

def long (f : Field) := f.any fun xs => decide (xs.length > 256)
def preflight (x : Fields) : Int :=
  if absent x then -254
  else if blank x then -254
  else if long x.uri || long x.document || long x.data then -299
  else 0

def bounded (f : Field) : Prop := ∀ v, f = some v → v.length ≤ 256
def fits (x : Fields) := bounded x.uri ∧ bounded x.document ∧ bounded x.data
def clean (f : Field) := bounded f ∧ f ≠ some []
def canonical (x : Fields) := clean x.uri ∧ clean x.document ∧ clean x.data

theorem bounded_iff (f : Field) : long f = false ↔ bounded f := by
  cases f <;> simp [bounded,long]

theorem preflight_iff (x : Fields) : preflight x = 0 ↔
    absent x = false ∧ blank x = false ∧ fits x := by
  cases a : absent x <;> cases b : blank x <;>
    simp [preflight,a,b,fits,bounded_iff,and_assoc]

def edit (old change : Field) : Field :=
  match change with
  | none => old
  | some [] => none
  | some (b::bs) => some (b::bs)

def patch (old x : Fields) : Fields :=
  ⟨edit old.uri x.uri,edit old.document x.document,edit old.data x.data⟩

def fresh (x : Fields) := patch {} x

theorem edit_clean {old change : Field} (h : clean old) (b : bounded change) :
    clean (edit old change) := by
  match change with
  | none => exact h
  | some [] => simp [edit,clean,bounded]
  | some (a::as) => exact ⟨b,by simp [edit]⟩

theorem patch_clean {old x : Fields} (h : canonical old) (b : fits x) :
    canonical (patch old x) :=
  ⟨edit_clean h.1 b.1, edit_clean h.2.1 b.2.1,edit_clean h.2.2 b.2.2⟩

theorem fresh_clean {x : Fields} (b : fits x) : canonical (fresh x) :=
  patch_clean (by simp [canonical,clean,bounded]) b

theorem edit_repeat (old x : Field) : edit (edit old x) x = edit old x := by
  match x with
  | none | some [] | some (_::_) => rfl

theorem patch_repeat (old x : Fields) : patch (patch old x) x = patch old x := by
  simp [patch,edit_repeat]

theorem no_value (f : Field) :
    (edit none f).isNone = true ↔ f = none ∨ f = some [] := by
  match f with
  | none | some [] | some (_::_) => simp [edit]

theorem fresh_empty (x : Fields) : absent (fresh x) = true ↔
    (x.uri = none ∨ x.uri = some []) ∧
    (x.document = none ∨ x.document = some []) ∧
    (x.data = none ∨ x.data = some []) := by
  simp only [absent,fresh,patch,Bool.and_eq_true,no_value,and_assoc]

/-- The observed final page is meaningful only if a directory root exists.
    A missing root causes page zero to be created. -/
structure Config where
  fixEmpty : Bool := true
  fixDirectory : Bool := true
  supportSponsor : Bool := false
  baseReserve : Nat := 0
  increment : Nat := 0
  tailPage : Option Nat := none
  occupancy : Nat := 0

structure Row where
  owner : Nat
  page : Nat
  fields : Fields
  sponsored : Bool := false
  deriving Repr, DecidableEq

structure State where
  owner : Nat
  account : Bool := true
  balance : Int := 0
  owners : Nat := 0
  sponsored : Nat := 0
  sponsoring : Nat := 0
  accountSponsored : Bool := false
  accountsFunded : Nat := 0
  -- The counter on the resolved object sponsor, if present.
  sponsorCount : Nat := 0
  row : Option Row := none
  member : Option Nat := none
  deriving Repr, DecidableEq

def maxCount : Nat := 2^32 - 1
def delta (s : State) : Int :=
  min (2^31-1) (max (-(2^31)) (1 - (s.sponsored : Int) + s.sponsoring))

def objectUnits (c : Config) (s : State) : Nat :=
  if c.supportSponsor then min maxCount ((s.owners : Int) + delta s).toNat
  else (s.owners+1) % 2^32

def accountUnits (c : Config) (s : State) : Nat :=
  if c.supportSponsor then
    min maxCount ((if s.accountSponsored then 0 else 1) + s.accountsFunded)
  else 1

def reserve (c : Config) (s : State) : Int :=
  ↑(c.baseReserve * accountUnits c s + c.increment * objectUnits c s)

theorem reserve_plain {c : Config} {s : State} (off : c.supportSponsor = false)
    (room : s.owners < maxCount) :
    reserve c s = (↑(c.baseReserve + c.increment * (s.owners+1)) : Int) := by
  have h : s.owners+1 < 2^32 := by unfold maxCount at room; omega
  simp [reserve,objectUnits,accountUnits,off,Nat.mod_eq_of_lt h]

theorem object_units {c : Config} {s : State} (on_ : c.supportSponsor = true)
    (own : s.sponsored ≤ s.owners)
    (lo : -(2^31) ≤ 1 - (s.sponsored : Int) + s.sponsoring)
    (hi : 1 - (s.sponsored : Int) + s.sponsoring ≤ 2^31-1)
    (safe : s.owners + 1 - s.sponsored + s.sponsoring ≤ maxCount) :
    objectUnits c s = s.owners + 1 - s.sponsored + s.sponsoring := by
  simp only [objectUnits,on_,if_true,delta]
  omega

def page (c : Config) : Option Nat :=
  match c.tailPage with
  | none => some 0
  | some p =>
    if c.occupancy < 32 then some p
    else
      let next := (p+1) % 2^64
      if next = 0 then none
      else if !c.fixDirectory && next ≥ 262144 then none
      else some next

theorem page_full {c : Config} {p : Nat} (root : c.tailPage = some p) (valid : p < 2^64) :
    page c = none ↔ 32 ≤ c.occupancy ∧
      (p+1 = 2^64 ∨ (c.fixDirectory = false ∧ 262144 ≤ p+1)) := by
  by_cases e : p+1 = 2^64
  · simp [page,root,e]
  · have sm : p+1 < 2^64 := by omega
    have nz : p+1 ≠ 0 := by omega
    have d := Nat.mod_eq_of_lt sm
    simp only [page,root,d,if_neg nz,e,false_or]
    by_cases fit : c.occupancy < 32
    · simp [fit,Nat.not_le_of_gt fit]
    · cases f : c.fixDirectory <;> simp [fit,Nat.le_of_not_gt fit,f]

structure Attempt where
  code : Int
  staged : State
  deriving Repr, DecidableEq

def inserted (s : State) (x : Fields) (p : Nat) : State :=
  {s with row := some ⟨s.owner,p,fresh x,false⟩,member := some p,
          owners := min maxCount (s.owners+1)}

def created (c : Config) (s : State) (x : Fields) : Attempt :=
  if c.fixEmpty && absent (fresh x) then ⟨187,s⟩
  else if !s.account then ⟨-192,s⟩
  else if s.balance < reserve c s then ⟨141,s⟩
  else match page c with
    | none => ⟨121,{s with row := some ⟨s.owner,0,fresh x,false⟩}⟩
    | some p => ⟨0,inserted s x p⟩

def updated (s : State) (r : Row) (x : Fields) : State :=
  {s with row := some {r with fields := patch r.fields x}}

def set (c : Config) (s : State) (x : Fields) : Attempt :=
  match s.row with
  | none => created c s x
  | some r => ⟨if absent (patch r.fields x) then 187 else 0,updated s r x⟩

def removed (c : Config) (s : State) (r : Row) : State :=
  let funded := c.supportSponsor && r.sponsored
  {s with row := none, member := none, owners := s.owners - 1,
          sponsored := if funded then s.sponsored - 1 else s.sponsored,
          sponsorCount := if funded then s.sponsorCount - 1 else s.sponsorCount}

def erase (c : Config) (s : State) : Attempt :=
  match s.row with
  | none => ⟨140,s⟩
  | some r =>
    if s.member ≠ some r.page then ⟨-195,s⟩
    else if !s.account then ⟨144,{s with member := none}⟩
    else ⟨0,removed c s r⟩

inductive Action where
  | put (x : Fields)
  | delete

def run (c : Config) (s : State) : Action → Attempt
  | .put x => if preflight x = 0 then set c s x else ⟨preflight x,s⟩
  | .delete => erase c s

/-- DID effects retained on success only. Other transaction effects
    (notably fee claiming and resets) are outside this projection. -/
def retain (s : State) (a : Attempt) : State :=
  if a.code = 0 then a.staged else s

theorem discarded {s : State} {a : Attempt} (bad : a.code ≠ 0) : retain s a = s :=
  if_neg bad

theorem create_iff (c : Config) (s : State) (x : Fields) :
    (created c s x).code = 0 ↔
    (c.fixEmpty = true → absent (fresh x) = false) ∧ s.account = true ∧
    reserve c s ≤ s.balance ∧ ∃ p, page c = some p := by
  by_cases low : s.balance < reserve c s
  · cases f : c.fixEmpty <;> cases a : s.account <;> cases b : absent (fresh x) <;>
      simp [created,low,Int.not_le.mpr low,f,a,b]
  · cases hp : page c <;> cases f : c.fixEmpty <;> cases a : s.account <;>
      cases b : absent (fresh x) <;> simp [created,low,Int.not_lt.mp low,hp,f,a,b]

theorem put_iff (c : Config) (s : State) (x : Fields) :
    (run c s (.put x)).code = 0 ↔ preflight x = 0 ∧
      match s.row with
      | none => (c.fixEmpty = true → absent (fresh x) = false) ∧ s.account = true ∧
                reserve c s ≤ s.balance ∧ ∃ p, page c = some p
      | some r => absent (patch r.fields x) = false := by
  by_cases pre : preflight x = 0
  · cases h : s.row <;> simp [run,pre,set,h,create_iff]
  · simp [run,pre]

theorem delete_iff (c : Config) (s : State) :
    (erase c s).code = 0 ↔
      s.account = true ∧ ∃ r, s.row = some r ∧ s.member = some r.page := by
  cases h : s.row with
  | none => simp [erase,h]
  | some r =>
    by_cases m : s.member = some r.page <;> cases a : s.account <;> simp [erase,h,m,a]

theorem success_created {c : Config} {s : State} {x : Fields}
    (h : (created c s x).code = 0) :
    ∃ p, page c = some p ∧ created c s x = ⟨0,inserted s x p⟩ := by
  obtain ⟨empty,account,solvent,p,hp⟩ := (create_iff c s x).mp h
  refine ⟨p,hp,?_⟩
  cases f : c.fixEmpty <;> simp [created,f,account,Int.not_lt.mpr solvent,hp] at *
  exact empty

theorem success_deleted {c : Config} {s : State} (h : (erase c s).code = 0) :
    ∃ r, s.row = some r ∧ s.member = some r.page ∧ erase c s = ⟨0,removed c s r⟩ := by
  obtain ⟨a,r,e,m⟩ := (delete_iff c s).mp h
  exact ⟨r,e,m,by simp [erase,e,m,a]⟩

theorem amendment_change {c : Config} {s : State} {x : Fields} :
    ((run {c with fixEmpty := false} s (.put x)).code = 0 ∧
      (run {c with fixEmpty := true} s (.put x)).code ≠ 0) ↔
    preflight x = 0 ∧ s.row = none ∧ absent (fresh x) = true ∧ s.account = true ∧
    reserve c s ≤ s.balance ∧ ∃ p, page c = some p := by
  cases h : s.row <;> simp only [Ne,put_iff,h]
  · constructor
    · rintro ⟨⟨pre,_,acc,b,p⟩,notNew⟩
      refine ⟨pre,trivial,?_,acc,b,p⟩
      cases v : absent (fresh x)
      · exact (notNew ⟨pre,fun _ => v,acc,b,p⟩).elim
      · rfl
    · rintro ⟨pre,_,empty,acc,b,p⟩
      exact ⟨⟨pre,by simp,acc,b,p⟩,fun h => by have bad := h.2.1 trivial; simp [empty] at bad⟩
  · simp

/-- A stable count for all non-DID objects, plus local directory coherence. -/
def coherent (other : Nat) (s : State) : Prop :=
  match s.row with
  | none => s.member = none ∧ s.owners = other
  | some r => s.member = some r.page ∧ r.owner = s.owner ∧
              s.owners = other + 1 ∧ canonical r.fields

def live (s : State) : Prop := ∀ r, s.row = some r → absent r.fields = false

theorem erase_counts {c : Config} {s : State} {n : Nat} (old : coherent n s)
    (ok : (erase c s).code = 0) :
    coherent n (erase c s).staged ∧ (erase c s).staged.row = none ∧
    (erase c s).staged.owners + 1 = s.owners := by
  obtain ⟨r,e,_,eq⟩ := success_deleted ok
  simp [coherent,e] at old
  simp [eq,removed,coherent,old.2.2.1]

theorem put_coherent {c : Config} {s : State} {x : Fields} {n : Nat}
    (old : coherent n s) (room : n < maxCount)
    (ok : (run c s (.put x)).code = 0) :
    coherent n (run c s (.put x)).staged := by
  obtain ⟨pre,branch⟩ := (put_iff c s x).mp ok
  have boundedX := ((preflight_iff x).mp pre).2.2
  cases h : s.row with
  | none =>
    have made : (created c s x).code = 0 := by simpa [run,pre,set,h] using ok
    obtain ⟨p,_,eq⟩ := success_created made
    simp [coherent,h] at old
    simp [run,pre,set,h,eq,inserted,coherent,old.2,Nat.min_eq_right (Nat.succ_le_of_lt room),
      fresh_clean boundedX]
  | some r =>
    simp [coherent,h] at old
    simp [run,pre,set,h,updated,coherent,old.1,old.2.1,old.2.2.1,
      patch_clean old.2.2.2 boundedX]

theorem success_live {c : Config} {s : State} {a : Action} (fix : c.fixEmpty = true)
    (ok : (run c s a).code = 0) : live (run c s a).staged := by
  cases a with
  | delete =>
    obtain ⟨r,_,_,eq⟩ := success_deleted (c := c) (s := s) ok
    simp [live,run,eq,removed]
  | put x =>
    obtain ⟨pre,branch⟩ := (put_iff c s x).mp ok
    cases h : s.row with
    | none =>
      have made : (created c s x).code = 0 := by simpa [run,pre,set,h] using ok
      obtain ⟨p,_,eq⟩ := success_created made
      have nonempty := ((create_iff c s x).mp made).1 fix
      simp [run,pre,set,h,eq,live,inserted,nonempty]
    | some r =>
      simp [h] at branch
      simp [run,pre,set,h,live,updated,branch]

theorem preserved {c : Config} {s : State} {a : Action} {n : Nat}
    (old : coherent n s) (room : n < maxCount) (v : live s) (fix : c.fixEmpty = true) :
    coherent n (retain s (run c s a)) ∧ live (retain s (run c s a)) := by
  by_cases ok : (run c s a).code = 0
  · rw [retain,if_pos ok]
    refine ⟨?_,success_live fix ok⟩
    cases a with
    | delete => exact (erase_counts (c := c) old ok).1
    | put x => exact put_coherent old room ok
  · rw [discarded ok]
    exact ⟨old,v⟩

theorem create_delete {c : Config} {s : State} {x : Fields}
    (noneYet : s.row = none) (missing : s.member = none) (room : s.owners < maxCount)
    (ok : (run c s (.put x)).code = 0) :
    erase c (run c s (.put x)).staged = ⟨0,s⟩ := by
  have pre := ((put_iff c s x).mp ok).1
  have made : (created c s x).code = 0 := by simpa [run,pre,set,noneYet] using ok
  obtain ⟨p,_,eq⟩ := success_created made
  have account := ((create_iff c s x).mp made).2.1
  simp [run,pre,set,noneYet,eq,erase,inserted,account,removed,
    Nat.min_eq_right (Nat.succ_le_of_lt room)]
  cases s
  simp_all

theorem edit_frame {s : State} {r : Row} (existsRow : s.row = some r)
    (x : Fields) (c : Config) :
    (set c s x).staged = updated s r x ∧
    (set c s x).staged.member = s.member ∧ (set c s x).staged.owners = s.owners ∧
    (set c s x).staged.sponsored = s.sponsored ∧
    (set c s x).staged.sponsorCount = s.sponsorCount := by
  simp [set,existsRow,updated]

theorem funded_delete {c : Config} {s : State} {r : Row}
    (e : s.row = some r) (enabled : c.supportSponsor = true) (funded : r.sponsored = true)
    (ok : (erase c s).code = 0) (owner : 0 < s.sponsored) (sponsor : 0 < s.sponsorCount) :
    (erase c s).staged.sponsored + 1 = s.sponsored ∧
    (erase c s).staged.sponsorCount + 1 = s.sponsorCount := by
  obtain ⟨a,h,m,eq⟩ := success_deleted ok
  rw [e] at h
  cases h
  simp [eq,removed,enabled,funded]
  omega

/-- Transaction-specific finalizeInvariants is an unconditional success. -/
def finalizes (_ : Action) (_ : Int) := true

theorem local_finalize (a : Action) (code : Int) : finalizes a code = true := rfl

def step (s : State) (event : Config × Action) : State :=
  retain s (run event.1 s event.2)

/-- Histories project only DID actions. A fresh directory observation and
    fee schedule may be supplied for each event. -/
theorem history {s : State} {other : Nat} (old : coherent other s) (v : live s)
    (room : other < maxCount) (events : List (Config × Action))
    (fixed : ∀ e ∈ events, e.1.fixEmpty = true) :
    coherent other (events.foldl step s) ∧ live (events.foldl step s) := by
  induction events generalizing s with
  | nil => exact ⟨old,v⟩
  | cons e es ih =>
    obtain ⟨now,later⟩ := List.forall_mem_cons.mp fixed
    obtain ⟨c,l⟩ := preserved (c := e.1) (a := e.2) old room v now
    exact ih c l later

theorem repeat_put {s : State} {c d : Config} {x : Fields} (fix : c.fixEmpty = true)
    (ok : (run c s (.put x)).code = 0) :
    run d (run c s (.put x)).staged (.put x) = ⟨0,(run c s (.put x)).staged⟩ := by
  obtain ⟨pre,branch⟩ := (put_iff c s x).mp ok
  cases h : s.row with
  | none =>
    have made : (created c s x).code = 0 := by simpa [run,pre,set,h] using ok
    obtain ⟨p,_,eq⟩ := success_created made
    have nonempty := ((create_iff c s x).mp made).1 fix
    unfold fresh at nonempty
    simp [run,pre,set,h,eq,inserted,updated,fresh,patch_repeat,nonempty]
  | some r =>
    simp [h] at branch
    simp [run,pre,set,h,updated,patch_repeat,branch]

theorem failure_after_insert {s : State} {c : Config} {x : Fields}
    (noneYet : s.row = none) (account : s.account = true)
    (solvent : reserve c s ≤ s.balance) (full : page c = none)
    (value : absent (fresh x) = false) :
    set c s x = ⟨121,{s with row := some ⟨s.owner,0,fresh x,false⟩}⟩ ∧
    retain s (set c s x) = s := by
  simp [set,noneYet,created,account,Int.not_lt.mpr solvent,full,value,retain]

end XRPL.DID
