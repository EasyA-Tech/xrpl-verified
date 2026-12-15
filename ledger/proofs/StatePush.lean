import StateJournal

/-! Applying a child ApplyStateTable to a parent via the RawView interface. -/
namespace XRPL.StatePush
open SHAMap (Key)
open StateTable
open StateJournal (snapshot state)
open TreeUpdate (sameKey sameKey_iff)

def commands (d : Table) : List Key → List Command
  | [] => []
  | j :: js => match StateCell.forward (d.item j) with
    | none => commands d js
    | some op => .atKey j op :: commands d js

def flush (d : Table) (ks : List Key) := Command.burn d.destroyed :: commands d ks

def merge (p d : Table) : Table :=
  ⟨fun k => StateCell.combine (p.item k) (d.item k), p.destroyed + d.destroyed⟩

variable {b : Base} {p d : Table} {ks : List Key} {k : Key}

theorem commands_fee (d : Table) (ks : List Key) : burns (commands d ks) = 0 := by
  induction ks with
  | nil => rfl
  | cons j js ih => simp only [commands]; split <;> exact ih

theorem no_burn (d : Table) (ks : List Key) (n : Int) : Command.burn n ∉ commands d ks := by
  induction ks with
  | nil => simp [commands]
  | cons j js ih => simp only [commands]; split <;> simp [ih]

theorem flush_fee (d : Table) (ks : List Key) : burns (flush d ks) = d.destroyed := by
  simp [flush,burns,commands_fee]

theorem local_away (d : Table) (miss : k ∉ ks) : localOps k (commands d ks) = [] := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at miss
    simp only [commands]
    split <;> simp [localOps,sameKey_iff,miss.1,ih miss.2]

theorem local_present (d : Table) (nd : ks.Nodup) (mem : k ∈ ks) :
    localOps k (commands d ks) = (StateCell.forward (d.item k)).toList := by
  induction ks with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨away,dup⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq|hit
    · subst j
      cases e : StateCell.forward (d.item k) <;>
        simp [commands,e,localOps,sameKey_iff,local_away d away]
    · have ne : k ≠ j := by rintro rfl; exact away hit
      simp only [commands]
      split <;> simp [localOps,sameKey_iff,ne,ih dup hit]

theorem local_flush (nd : ks.Nodup) (cover : Covers d ks) (k : Key) :
    localOps k (flush d ks) = (StateCell.forward (d.item k)).toList := by
  simp only [flush,localOps]
  by_cases mem : k ∈ ks
  · exact local_present d nd mem
  rw [local_away d mem]
  cases eq : StateCell.forward (d.item k) with
  | none => rfl
  | some op =>
    exact False.elim (mem (cover k (by rw [← StateCell.active_forward,eq]; rfl)))

theorem local_pushed (hp : Valid b p) (hd : Valid (read b p) d)
    (nd : ks.Nodup) (cover : Covers d ks) (k : Key) :
    localRun (b k) (p.item k) (localOps k (flush d ks)) = some ((merge p d).item k) := by
  rw [local_flush nd cover]
  have hit := StateCell.push_ok (hp.1 k) (hd.1 k)
  cases eq : StateCell.forward (d.item k) <;>
    simp [StateCell.push,eq,localRun,merge] at hit ⊢ <;> exact hit

theorem table_ext {x y : Table} (cells : ∀ k, x.item k = y.item k)
    (fee : x.destroyed = y.destroyed) : x = y := by
  cases x; cases y
  simp only [Table.mk.injEq]
  exact ⟨funext cells,fee⟩

theorem replay_flush (hp : Valid b p) (hd : Valid (read b p) d)
    (nd : ks.Nodup) (cover : Covers d ks) (room : p.destroyed + d.destroyed ≤ Arithmetic.hi) :
    replay b p (flush d ks) = some (merge p d) := by
  have pre : Ready b p (flush d ks) := by
    refine ⟨?_,by rw [flush_fee]; exact room,fun k => ⟨_,local_pushed hp hd nd cover k⟩⟩
    intro n mem
    simp [flush,no_burn] at mem
    exact mem ▸ hd.2.1
  obtain ⟨t,hit⟩ := (replay_iff hp).mpr pre
  rw [hit]
  apply congrArg some
  apply table_ext
  · exact fun k => Option.some.inj ((project hit k).symm.trans (local_pushed hp hd nd cover k))
  · rw [(burned hp hit).1,flush_fee]; rfl

theorem merge_result (hp : Valid b p) (announced : Registered b p) (d : Table) :
    result b (merge p d) = result (read b p) d :=
  funext fun k => StateCell.combine_read (hp.1 k) (announced k)

theorem merge_registered (announced : Registered b p) (d : Table) :
    Registered b (merge p d) := fun k => StateCell.combine_registered _ _ (announced k)

theorem merge_valid (hp : Valid b p) (hd : Valid (read b p) d)
    (room : p.destroyed + d.destroyed ≤ Arithmetic.hi) : Valid b (merge p d) :=
  ⟨fun k => StateCell.combine_valid (hp.1 k) (hd.1 k),Int.add_nonneg hp.2.1 hd.2.1,room⟩

theorem merge_covers (pc : Covers p ks) (dc : Covers d ks) : Covers (merge p d) ks := by
  intro k hit
  cases eq : StateCell.forward (d.item k) with
  | none =>
    simp only [merge,StateCell.combine_neutral _ _ eq] at hit
    exact pc k hit
  | some op => exact dc k (by rw [← StateCell.active_forward,eq]; rfl)

theorem replay_from_history {xs ys : List Command} (parent : run b xs = some p)
    (child : run (read b p) ys = some d) (extra : List Key)
    (room : p.destroyed + d.destroyed ≤ Arithmetic.hi) :
    run b (xs ++ flush d (domain ys extra)) = some (merge p d) := by
  unfold run at parent ⊢
  rw [replay_append,parent]
  exact replay_flush (run_valid parent) (run_valid child) (order_unique _) (covers child extra) room

theorem flush_initial (hd : Valid b d) (nd : ks.Nodup) (cover : Covers d ks) :
    ∃ t, run b (flush d ks) = some t ∧ result b t = result b d ∧
      Registered b t ∧ t.destroyed = d.destroyed := by
  have same : read b initial = b := rfl
  have room : initial.destroyed + d.destroyed ≤ Arithmetic.hi := by
    simpa [initial] using hd.2.2
  exact ⟨merge initial d, replay_flush (initial_valid b) (same.symm ▸ hd) nd cover room,
    merge_result (initial_valid b) (initial_registered b) d,
    merge_registered (initial_registered b) d,Int.zero_add _⟩

def Tests (base : Option Accounting.Entry) (c : StateCell.Cell) : Prop :=
  ∀ x, StateCell.visit base c = some x →
    Accounting.balancesOK x = true ∧ Accounting.clean x = true

theorem tests_combine {base : Option Accounting.Entry} {x y : StateCell.Cell}
    (ann : StateCell.registered base x) (hp : StateCell.Valid base x)
    (hd : StateCell.Valid (StateCell.visible base x) y)
    (left : Tests base x) (right : Tests (StateCell.visible base x) y) :
    Tests base (StateCell.combine x y) := by
  cases x <;> cases y <;>
    simp [Tests,StateCell.registered,StateCell.Valid,StateCell.visible,StateCell.visit,
      StateCell.combine,Accounting.balancesOK] at * <;>
    first | exact left | exact right | simp_all [Accounting.clean]

theorem tests_iff (b : Base) (d : Table) (ks : List Key) :
    ((visits b d ks).all Accounting.balancesOK = true ∧
    (visits b d ks).all Accounting.clean = true) ↔
    ∀ k ∈ ks, Tests (b k) (d.item k) := by
  simp only [List.all_eq_true,visits,List.mem_filterMap]
  constructor
  · rintro ⟨r,s⟩ k mem x hit
    exact ⟨r _ ⟨k,mem,hit⟩,s _ ⟨k,mem,hit⟩⟩
  · intro ok
    constructor
    · rintro x ⟨k,mem,hit⟩; exact (ok _ mem _ hit).1
    · rintro x ⟨k,mem,hit⟩; exact (ok _ mem _ hit).2

/-- Additive authorizations here are an arithmetic upper bound for
    accounting checks on two accepted journals over the same domain. -/
theorem merged_accepts {a c : Int} (hp : Valid b p) (hd : Valid (read b p) d)
    (ann : Registered b p)
    (left : Accounting.accepts (visits b p ks) p.destroyed a = true)
    (right : Accounting.accepts (visits (read b p) d ks) d.destroyed c = true)
    (bound : p.destroyed + d.destroyed < Accounting.cap) :
    Accounting.accepts (visits b (merge p d) ks) (merge p d).destroyed (a+c) = true := by
  have room : p.destroyed + d.destroyed ≤ Arithmetic.hi := by
    unfold Accounting.cap at bound
    unfold Arithmetic.hi
    omega
  obtain ⟨_,_,pa,pnet,pt⟩ := (StateJournal.acceptance hp).mp left
  obtain ⟨_,_,da,dnet,dt⟩ := (StateJournal.acceptance hd).mp right
  refine (StateJournal.acceptance (merge_valid hp hd room)).mpr
    ⟨Int.add_nonneg hp.2.1 hd.2.1,bound,Int.add_le_add pa da,?_,(tests_iff ..).mpr ?_⟩
  · rw [merge_result hp ann,(read_iff ..).mpr ann] at *
    simp only [merge]
    omega
  · exact fun k mem => tests_combine (ann k) (hp.1 k) (hd.1 k)
      ((tests_iff ..).mp pt k mem) ((tests_iff ..).mp dt k mem)

theorem merged_commit {a c : Int} (hp : Valid b p) (hd : Valid (read b p) d)
    (ann : Registered b p) (nd : ks.Nodup) (pc : Covers p ks) (dc : Covers d ks)
    (left : Accounting.accepts (visits b p ks) p.destroyed a = true)
    (right : Accounting.accepts (visits (read b p) d ks) d.destroyed c = true)
    (bound : p.destroyed + d.destroyed < Accounting.cap) (header : Int) :
    ∃ t, replay b p (flush d ks) = some t ∧ Covers t ks ∧ Registered b t ∧
      result b t = result (read b p) d ∧
      Accounting.Commit (state b ks header)
        (state (result b t) ks (header - (p.destroyed + d.destroyed)))
        (p.destroyed + d.destroyed) (a+c) := by
  have room : p.destroyed + d.destroyed ≤ Arithmetic.hi := by
    unfold Accounting.cap at bound
    unfold Arithmetic.hi
    omega
  exact ⟨merge p d, replay_flush hp hd nd dc room, merge_covers pc dc, merge_registered ann d,
    merge_result hp ann d, StateJournal.committed (merge_valid hp hd room)
      (merged_accepts hp hd ann left right bound) header⟩

end XRPL.StatePush
