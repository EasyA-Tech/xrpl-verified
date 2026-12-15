import BookStepStream

/-! A sequence of completed stream observations shares the same step counter.
    Each CLOB callback occupies at least one counted stream position, even
    when the callback subsequently throws. -/
namespace XRPL.BookStepWalk
open BookStep BookStepStream
open Activation (Rules)

def Observation (r : Rules) (b : Stream.Book) (limit n : Nat) (x : Next) :=
  ∃ tips f, completed f (Stream.run r b n limit tips) = some x

def Chain (r : Rules) (b : Stream.Book) (limit : Nat) : Nat → List Next → Prop
  | _,[] => True
  | n,x::xs => Observation r b limit n x ∧ Chain r b limit x.counter xs

def used (s : State) := (s.calls.filter (·.key.isSome)).length

def Bound (limit : Nat) (s : State) := used s ≤ s.counter ∧ s.counter ≤ limit

variable {r : Rules} {b : Stream.Book} {n limit : Nat} {x : Next} {xs : List Next}
  {s : State} {c : Context} {m : Math} {o : Offer} {pool : Option Offer}

theorem observed (ok : Observation r b limit n x) :
    ∃ tips f, x = call r b n limit tips f := by
  obtain ⟨tips,f,h⟩ := ok
  unfold completed at h
  split at h
  · exact ⟨tips,f,(Option.some.inj h).symm⟩
  · contradiction

theorem bounded (ok : Observation r b limit n x) (room : n ≤ limit) :
    n ≤ x.counter ∧ x.counter ≤ limit ∧ (x.tip ≠ none → n < x.counter) := by
  obtain ⟨tips,f,rfl⟩ := observed ok
  obtain ⟨lo,hi,_⟩ := StreamBudget.range (r:=r) (xs:=tips) (b:=b) room
  refine ⟨lo,hi,?_⟩
  intro present
  cases hit : (call r b n limit tips f).tip with
  | none => contradiction
  | some o =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,counter,_⟩ := first hit
    rw [counter];omega

theorem executed (r : Rules) (c : Context) (m : Math) (s : State) (o : Offer) :
    let z := (execute r c m s o).state
    z.counter = s.counter ∧ used z ≤ used s + if o.key.isSome then 1 else 0 := by
  refine ⟨(BookStepMarket.preserved r c m s o).2.1,?_⟩
  by_cases same : s.calls = (execute r c m s o).state.calls
  · simp only [used,← same];omega
  obtain ⟨a,ok⟩ := BookStepGate.callback_iff.mp same
  have key := (BookStepGate.authorized ok).2.2.2.1
  simp only [used,BookStepGate.call_iff.mpr ok,List.filter_append,List.length_append,List.filter_cons,key]
  split <;> simp

theorem market (keyless : ∀ o ∈ pool, o.key = none) (q : Option Nat) :
    let z := (amm r c m (take {} x) q pool).state
    z.counter = x.counter ∧ used z = 0 := by
  rw [amm]
  split
  · exact ⟨rfl,rfl⟩
  cases eq : pool with
  | none => exact ⟨rfl,rfl⟩
  | some o =>
    let ready := {(take {} x) with ammQueries := [q.bind (StepPolicy.threshold c.policy)]}
    obtain ⟨same,le⟩ := executed r c m ready o
    have h := keyless o eq
    rw [h] at le
    exact ⟨same,Nat.eq_zero_of_le_zero le⟩

theorem reserve (hit : x.tip = some o) (ok : Observation r b limit s.counter x)
    (safe : Bound limit s) :
    Bound limit (execute r c m (take s x) o).state := by
  obtain ⟨_,hi,step⟩ := bounded ok safe.2
  have pos := step (by simp [hit])
  obtain ⟨eq,k⟩ := executed r c m (take s x) o
  refine ⟨?_,eq ▸ hi⟩
  rw [eq]
  have low : used (take s x) ≤ s.counter := safe.1
  change used (execute r c m (take s x) o).state ≤ x.counter
  split at k <;> omega

theorem repeated (safe : Bound limit s) (obs : Chain r b limit s.counter xs) :
    Bound limit (loop r c m s xs) := by
  induction xs generalizing s with
  | nil => exact safe
  | cons x xs ih =>
    rw [Chain] at obs
    rw [loop]
    cases g : x.tip with
    | none =>
      obtain ⟨low,high,_⟩ := bounded obs.1 safe.2
      exact ⟨Nat.le_trans safe.1 low,high⟩
    | some o =>
      have yes := reserve (r:=r) (c:=c) (m:=m) g obs.1 safe
      dsimp only
      split
      · apply ih yes
        rw [(executed r c m (take s x) o).1]
        exact obs.2
      · exact yes

theorem start (keyless : ∀ o ∈ pool, o.key = none)
    (obs : Chain r b limit 0 (x::xs)) :
    Bound limit (BookStep.start r c m x xs pool) := by
  rw [Chain] at obs
  obtain ⟨_,hi,strict⟩ := bounded obs.1 (Nat.zero_le _)
  have init (q : Option Nat) : Bound limit (amm r c m (take {} x) q pool).state := by
    obtain ⟨same,count⟩ := market (x:=x) (r:=r) (c:=c) (m:=m) keyless q
    rw [Bound,same,count]
    exact ⟨Nat.zero_le _,hi⟩
  rw [BookStep.start]
  cases g : x.tip with
  | none => exact init _
  | some o =>
    dsimp only
    split
    · exact init _
    split
    · exact init _
    let z := (amm r c m (take {} x) (some o.quality) pool).state
    have pos := strict (by simp [g])
    obtain ⟨same,count⟩ := market (x:=x) (r:=r) (c:=c) (m:=m) keyless (some o.quality)
    obtain ⟨head,le⟩ := executed r c m z o
    have eq : (execute r c m z o).state.counter = x.counter := head.trans same
    have live : Bound limit (execute r c m z o).state := by
      have zero : used z = 0 := count
      rw [Bound,eq];exact ⟨by split at le <;> omega,hi⟩
    split
    · apply repeated live
      rw [eq];exact obs.2
    · exact live

theorem counted (keyless : ∀ o ∈ pool, o.key = none) (obs : Chain r b limit 0 xs) :
    Bound limit (run r c m xs pool) := by
  cases xs with
  | nil =>
    rw [BookStep.empty]
    have h := market (x:=⟨none,[],0,none⟩) (r:=r) (c:=c) (m:=m) keyless none
    have eq : (amm r c m {} none pool).state.counter = 0 := h.1
    have zero : used (amm r c m {} none pool).state = 0 := h.2
    change Bound limit (amm r c m {} none pool).state
    rw [Bound,eq,zero]
    exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | cons x xs => exact start keyless obs

theorem machine (keyless : ∀ o ∈ pool, o.key = none)
    (obs : Chain r b limit 0 xs) (word : limit < 2^32) :
    let n := (run r c m xs pool).counter
    (BitVec.ofNat 32 n).toNat = n := by
  dsimp only
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (counted (c:=c) (m:=m) keyless obs).2 word)]

theorem from_chain (obs : Chain r b limit n xs) (mem : x ∈ xs) :
    ∃ prior, Observation r b limit prior x := by
  induction xs generalizing n with
  | nil => contradiction
  | cons y ys ih =>
    rw [Chain] at obs
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨n,obs.1⟩
    · exact ih obs.2 later

theorem source {a : Call} {i : Nat}
    (keyless : ∀ p ∈ pool, p.key = none) (obs : Chain r b limit 0 xs)
    (member : a ∈ (run r c m xs pool).calls) (key : a.key = some i) :
    ∃ prior tips f t e, (Stream.run r b prior limit tips).tip = some t ∧
      t.index = i ∧ t.entry = some e ∧ StreamFilter.Eligible r b t.quality e ∧
      allowed r c (offer f t e) = true ∧ StepPolicy.checkQuality c.policy t.quality = true ∧
      (run r c m xs pool).current = some t.quality := by
  obtain ⟨o,mem,eq,current,_,_,ok,q⟩ := BookStepTrace.identified member
  rcases List.mem_append.mp mem with amm|lob
  · have none := keyless o (by simpa using amm)
    rw [eq,none] at key
    contradiction
  obtain ⟨x,inside,hit⟩ := List.mem_filterMap.mp lob
  obtain ⟨prior,h⟩ := from_chain obs inside
  obtain ⟨tips,f,rfl⟩ := observed h
  obtain ⟨t,e,selected,row,rfl⟩ := mapped.mp hit
  obtain ⟨_,_,_,_,_,_,_,judge⟩ := StreamSelection.selected.mp selected
  obtain ⟨u,row',eligible,_⟩ := StreamFilter.judged.mp judge
  obtain rfl := Option.some.inj (row'.symm.trans row)
  exact ⟨prior,tips,f,t,u,selected,Option.some.inj (eq.symm.trans key),row,eligible,ok,q,current⟩

end XRPL.BookStepWalk
