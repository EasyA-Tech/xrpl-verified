import StateTable

/-! The invariant visitor's journal and its common unvisited frame are
    derived from the final table, including redundant modifications. -/
namespace XRPL.StateJournal
open StateTable
open SHAMap (Key)
open Accounting (Entry Change oldEntries newEntries accepts total cap State Commit)

def snapshot (b : Base) (ks : List Key) : List Entry := ks.filterMap b

def state (b : Base) (ks : List Key) (drops : Int) : State := ⟨snapshot b ks,drops⟩

variable {b : Base} {t : Table} {os : List Command} {ks : List Key}
  {header fee authorized : Int}

theorem cons_snapshot (b : Base) (k : Key) (ks : List Key) :
    snapshot b (k :: ks) = (b k).toList ++ snapshot b ks := by
  cases hit : b k <;> simp [snapshot,hit]

theorem cons_visit (b : Base) (t : Table) (k : Key) (ks : List Key) :
    visits b t (k :: ks) = (StateCell.visit (b k) (t.item k)).toList ++ visits b t ks := by
  unfold visits
  rw [List.filterMap_cons]
  cases StateCell.visit (b k) (t.item k) <;> rfl

theorem cons_frame (b : Base) (t : Table) (k : Key) (ks : List Key) :
    stable b t (k :: ks) = (StateCell.frame (b k) (t.item k)).toList ++ stable b t ks := by
  unfold stable
  rw [List.filterMap_cons]
  cases StateCell.frame (b k) (t.item k) <;> rfl

theorem cons_before (change : Change) (cs : List Change) :
    oldEntries (change :: cs) = change.before.toList ++ oldEntries cs := by
  unfold oldEntries
  rw [List.filterMap_cons]
  cases change.before <;> rfl

theorem cons_after (change : Change) (cs : List Change) :
    newEntries (change :: cs) = (Accounting.liveAfter change).toList ++ newEntries cs := by
  unfold newEntries
  rw [List.filterMap_cons]
  cases Accounting.liveAfter change <;> rfl

theorem keep_head {a : Option Entry} {xs ys zs : List Entry} (p : xs.Perm (ys ++ zs)) :
    (a.toList ++ xs).Perm (ys ++ (a.toList ++ zs)) := by
  cases a with
  | none => exact p
  | some x => exact (List.Perm.cons x p).trans List.perm_middle.symm

theorem comparison (ok : Valid b t) (ks : List Key) :
    (snapshot b ks).Perm (oldEntries (visits b t ks) ++ stable b t ks) ∧
    (snapshot (result b t) ks).Perm (newEntries (visits b t ks) ++ stable b t ks) := by
  induction ks with
  | nil => exact ⟨.nil,.nil⟩
  | cons k ks ih =>
    rw [cons_snapshot,cons_snapshot,cons_visit,cons_frame]
    cases hit : StateCell.visit (b k) (t.item k) with
    | none =>
      obtain ⟨frame,post⟩ := StateCell.silent hit
      change result b t k = b k at post
      rw [frame,post]
      exact ⟨keep_head ih.1,keep_head ih.2⟩
    | some c =>
      obtain ⟨before,after,frame⟩ := StateCell.before_entry (ok.1 k) hit
      change Accounting.liveAfter c = result b t k at after
      simp only [frame,Option.toList_none,Option.toList_some,List.nil_append,
        List.singleton_append,cons_before,cons_after,before,after,List.append_assoc]
      exact ⟨ih.1.append_left _,ih.2.append_left _⟩

/-- Journal contents in raw callback order, stripping keys only after
    constructing the keyed visitor. -/
theorem journal (ok : Valid b t) (ks : List Key) :
    let cs := (events b t ks).map Prod.snd
    let untouched := stable b t ks
    (snapshot b ks).Perm (oldEntries cs ++ untouched) ∧
    (snapshot (result b t) ks).Perm (newEntries cs ++ untouched) := by
  rw [event_changes]
  exact comparison ok ks

theorem valid_history (hit : run b os = some t) (extra : List Key) :
    let ks := domain os extra
    let cs := visits b t ks
    let frame := stable b t ks
    ks.Nodup ∧ Covers t ks ∧
    (snapshot b ks).Perm (oldEntries cs ++ frame) ∧
    (snapshot (result b t) ks).Perm (newEntries cs ++ frame) :=
  ⟨order_unique _,covers hit extra,comparison (run_valid hit) _⟩

theorem announced (ok : Valid b t) (clean : Registered b t) (ks : List Key) :
    (snapshot (read b t) ks).Perm (newEntries (visits b t ks) ++ stable b t ks) := by
  rw [← (read_iff ..).mpr clean]
  exact (comparison ok ks).2

theorem acceptance (ok : Valid b t) :
    accepts (visits b t ks) fee authorized = true ↔
      0 ≤ fee ∧ fee < cap ∧ fee ≤ authorized ∧
      total (snapshot (result b t) ks) + fee = total (snapshot b ks) ∧
      (visits b t ks).all Accounting.balancesOK = true ∧
      (visits b t ks).all Accounting.clean = true := by
  obtain ⟨pre,post⟩ := comparison ok ks
  rw [Accounting.accepts_iff,Accounting.total_perm pre,Accounting.total_perm post,
    Accounting.total_append,Accounting.total_append]
  simp only [Int.add_right_comm _ (total (stable b t ks)),Int.add_left_inj]

/-- Header conservation is derived from the amount actually forwarded by
    the table. The comparison against an external transaction authorization
    remains a separate invariant gate. -/
theorem committed (ok : Valid b t) (checked : accepts (visits b t ks) t.destroyed authorized = true)
    (header : Int) :
    Commit (state b ks header) (state (result b t) ks (header-t.destroyed)) t.destroyed authorized := by
  obtain ⟨pre,post⟩ := comparison ok ks
  exact .apply (visits b t ks) (stable b t ks) pre post checked rfl

theorem from_history (hit : run b os = some t) (extra : List Key)
    (checked : accepts (visits b t (domain os extra)) (burns os) authorized = true)
    (header : Int) :
    let ks := domain os extra
    Commit (state b ks header) (state (result b t) ks (header-burns os)) (burns os) authorized := by
  rw [← (run_fee hit).1] at checked ⊢
  exact committed (run_valid hit) checked header

theorem supply (hit : run b os = some t) (extra : List Key)
    (checked : accepts (visits b t (domain os extra)) fee authorized = true)
    (matched : t.destroyed = fee) (header : Int) :
    let ks := domain os extra
    0 ≤ fee ∧ fee < cap ∧ fee ≤ authorized ∧
    total (snapshot (result b t) ks) + fee = total (snapshot b ks) ∧
    (state (result b t) ks (header-t.destroyed)).headerDrops + fee = header ∧
    (Accounting.accountsInRange (snapshot b ks) →
      Accounting.accountsInRange (snapshot (result b t) ks)) := by
  subst fee
  exact Accounting.commit_accounting (committed (run_valid hit) checked header)

theorem checked_burn (ok : Valid b t) (lo : t.destroyed ≤ header) (hi : header ≤ cap) :
    Arithmetic.checkedSub header t.destroyed = some (header - t.destroyed) := by
  have pos := ok.2.1
  unfold cap at hi
  have fits : Arithmetic.fits header := by
    unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  rw [Arithmetic.checkedSub_exact fits]
  exact Arithmetic.expected_some.mpr ⟨by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega,rfl⟩

theorem enough (ok : Valid b t) (checked : accepts (visits b t ks) t.destroyed authorized = true)
    (initial : total (snapshot b ks) ≤ header)
    (remaining : 0 ≤ total (snapshot (result b t) ks)) : t.destroyed ≤ header := by
  have eq := ((acceptance ok).mp checked).2.2.2.1
  omega

theorem bounded_accumulation (b : Base) (t : Table) (ks : List Key) (room : size t ks < 2^64)
    (fields : ∀ k c, (k,c) ∈ events b t ks → Accounting.bounded c) :
    Accounting.intermediatesSafe 0 (visits b t ks) := by
  apply Accounting.accumulator_safe
  · rw [visit_size]; exact room
  intro c mem
  rw [← event_changes] at mem
  obtain ⟨⟨k,c'⟩,hit,rfl⟩ := List.mem_map.mp mem
  exact fields k c' hit

/-- The net accumulator equals the difference between the two projected holdings. -/
theorem magnitude (ok : Valid b t) (uncharged : (visits b t ks).all Accounting.clean = true) :
    Accounting.visit 0 (visits b t ks) =
      total (snapshot (result b t) ks) - total (snapshot b ks) := by
  obtain ⟨left,right⟩ := comparison ok ks
  rw [Accounting.visit_difference _ _ uncharged,Accounting.total_perm left,
    Accounting.total_perm right,Accounting.total_append,Accounting.total_append]
  omega

/-- Each transaction starts a new ApplyStateTable over the previous result.
    All commands use the same finite roster so shared frames compose. -/
structure Accepted (ks : List Key) (b : Base) (header : Int) (ops : List Command)
    (t : Table) (authorization : Int) : Prop where
  execution : run b ops = some t
  covers : Covers t ks
  unique : ks.Nodup
  checks : accepts (visits b t ks) t.destroyed authorization = true
  funds : t.destroyed ≤ header

inductive History (ks : List Key) : Base → Int → Base → Int → Int → Int → Prop where
  | nil (b : Base) (header : Int) : History ks b header b header 0 0
  | cons {b u header final fee auth ops t f}
      (head : Accepted ks b header ops t f)
      (tail : History ks (result b t) (header-t.destroyed) u final fee auth) :
      History ks b header u final (t.destroyed+fee) (f+auth)

theorem accepted_step (h : Accepted ks b header os t authorized) :
    Commit (state b ks header) (state (result b t) ks (header-t.destroyed)) t.destroyed authorized :=
  committed (run_valid h.execution) h.checks header

theorem trace {u : Base} {final : Int} (h : History ks b header u final fee authorized) :
    Accounting.Trace (state b ks header) (state u ks final) fee authorized := by
  induction h with
  | nil => exact .empty _
  | cons head _ ih => exact .next (accepted_step head) ih

theorem history_accounting {u : Base} {final : Int} (h : History ks b header u final fee authorized) :
    0 ≤ fee ∧ fee ≤ authorized ∧ total (snapshot u ks) + fee = total (snapshot b ks) ∧
    final + fee = header ∧
    (Accounting.accountsInRange (snapshot b ks) → Accounting.accountsInRange (snapshot u ks)) :=
  Accounting.trace_accounting (trace h)

theorem history_frame {u : Base} {final : Int} (h : History ks b header u final fee authorized)
    {k : Key} (away : k ∉ ks) : u k = b k := by
  induction h with
  | nil => rfl
  | cons head _ ih => exact ih.trans (outside head.covers away).1

theorem strict_ext {α : Type} (n : α → Nat) (xs ys : List α)
    (left : xs.Pairwise (fun x y => n x < n y))
    (right : ys.Pairwise (fun x y => n x < n y))
    (same : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact ((List.not_mem_nil (a := y)) ((same y).mpr List.mem_cons_self)).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact ((List.not_mem_nil (a := x)) ((same x).mp List.mem_cons_self)).elim
    | cons y ys =>
      obtain ⟨lowX,sx⟩ := List.pairwise_cons.mp left
      obtain ⟨lowY,sy⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        rcases List.mem_cons.mp ((same x).mp List.mem_cons_self) with xy | memY
        · exact xy
        rcases List.mem_cons.mp ((same y).mpr List.mem_cons_self) with yx | memX
        · exact yx.symm
        exact (Nat.not_lt.mpr (Nat.le_of_lt (lowX _ memX)) (lowY _ memY)).elim
      subst y
      have tail : ∀ z, z ∈ xs ↔ z ∈ ys := by
        intro z
        by_cases eq : z = x
        · subst z
          exact iff_of_false (fun hx => Nat.lt_irrefl _ (lowX _ hx))
            (fun hy => Nat.lt_irrefl _ (lowY _ hy))
        · simpa [eq] using same z
      rw [ih ys sx sy tail]

theorem ordered_events (b : Base) (t : Table) (ops : List Command) (extra : List Key) :
    (events b t (domain ops extra)).Pairwise
      (fun x y => rank x.1 < rank y.1) :=
  (List.pairwise_map (f := Prod.fst) (R := fun x y => rank x < rank y)).mp (event_sorted b t ops extra)

/-- Even the order and multiplicity of callbacks are insensitive to the
    extra keys chosen for the common frame. -/
theorem same_events (hit : run b os = some t) (xs ys : List Key) :
    events b t (domain os xs) = events b t (domain os ys) := by
  refine strict_ext (fun pair : Key × Change => rank pair.1) _ _ (ordered_events b t os xs)
    (ordered_events b t os ys) ?_
  rintro ⟨k,c⟩
  rw [event_iff (covers hit xs),event_iff (covers hit ys)]

theorem same_visits (hit : run b os = some t) (xs ys : List Key) :
    visits b t (domain os xs) = visits b t (domain os ys) := by
  rw [← event_changes,← event_changes,same_events hit xs ys]

theorem extend (hit : run b os = some t) (extra : List Key)
    (checked : accepts (visits b t (domain os [])) t.destroyed authorized = true)
    (funds : t.destroyed ≤ header) :
    Accepted (domain os extra) b header os t authorized :=
  ⟨hit,covers hit extra,order_unique _,by rw [same_visits hit extra []]; exact checked,funds⟩

theorem history_drops {u : Base} {final : Int}
    (h : History ks b header u final fee authorized) (lo : 0 ≤ header) (hi : header ≤ cap) :
    0 ≤ final ∧ final ≤ header ∧ Arithmetic.checkedSub header fee = some final := by
  have eq := history_accounting h
  have post : 0 ≤ final := by
    clear hi eq
    induction h with
    | nil => exact lo
    | cons head _ ih => exact ih (by have := head.funds; omega)
  unfold cap at hi
  have fits : Arithmetic.fits header := by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega
  refine ⟨post,by omega,?_⟩
  rw [Arithmetic.checkedSub_exact fits]
  exact Arithmetic.expected_some.mpr ⟨by unfold Arithmetic.fits Arithmetic.lo Arithmetic.hi; omega,by omega⟩

end XRPL.StateJournal
