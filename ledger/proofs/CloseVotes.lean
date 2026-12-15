import Std

/-! The close-time vote inside Consensus::updateOurPositions, for
    nonnegative network times in seconds and elapsed times in ms. -/
namespace XRPL.CloseVotes

inductive Stage where
  | init | mid | late | stuck
  deriving DecidableEq, Repr

def cutoff : Stage → Nat
  | .init => 0 | .mid => 50 | .late => 85 | .stuck => 200

def weight : Stage → Nat
  | .init => 50 | .mid => 65 | .late => 70 | .stuck => 95

def nextStage : Stage → Stage
  | .init => .mid | .mid => .late | .late | .stuck => .stuck

def advance (s : Stage) (pct rounds minimum : Nat) : Stage :=
  if nextStage s ≠ s ∧ minimum ≤ rounds ∧ cutoff (nextStage s) ≤ pct then nextStage s else s

def progress (ms previousMs : Nat) := ms * 100 / max previousMs 5000

theorem progress_iff (ms previousMs k : Nat) :
    k ≤ progress ms previousMs ↔ k * max previousMs 5000 ≤ ms * 100 :=
  Nat.le_div_iff_mul_le (by omega)

theorem stage_mono (s : Stage) (pct rounds minimum : Nat) :
    cutoff s ≤ cutoff (advance s pct rounds minimum) ∧
    weight s ≤ weight (advance s pct rounds minimum) := by
  unfold advance
  split <;> cases s <;> decide

theorem high_stage (s : Stage) {pct rounds minimum : Nat} (time : 200 ≤ pct)
    (count : minimum ≤ rounds) : advance s pct rounds minimum = nextStage s := by
  cases s <;> simp [advance,nextStage,cutoff,count] <;> omega

structure Peer where
  seen : Nat
  raw : Nat
  -- Whether its transaction set ID matches our post-update set ID.
  matchesSet : Bool
  deriving Repr

structure Times where
  now : Nat
  resolution : Nat
  ours : Nat
  peers : List Peer
  deriving Repr

def fresh (v : Times) : List Peer := v.peers.filter (fun p => decide (v.now - 20 < p.seen))

def rounded (seconds interval : Nat) : Nat :=
  if seconds = 0 ∨ interval = 0 then seconds
  else let t := seconds + interval / 2; t - t % interval

def votes (v : Times) (proposing : Bool) : List Nat :=
  let peers := (fresh v).map (fun p => rounded p.raw v.resolution)
  if proposing then rounded v.ours v.resolution :: peers else peers

theorem fresh_iff (v : Times) (p : Peer) (clock : 20 ≤ v.now) :
    p ∈ fresh v ↔ p ∈ v.peers ∧ v.now < p.seen + 20 := by
  simp [fresh]
  omega

theorem rounded_multiple (seconds interval : Nat) :
    rounded seconds interval = if interval = 0 then seconds
      else interval * ((seconds + interval / 2) / interval) := by
  by_cases zero : interval = 0
  · simp [rounded,zero]
  have hp : 0 < interval := by omega
  by_cases s : seconds = 0
  · simp [rounded,zero,s,Nat.div_eq_of_lt (show interval / 2 < interval by omega)]
  have eq := Nat.mod_add_div (seconds + interval / 2) interval
  simp [rounded,s,zero]
  omega

theorem vote_count (v : Times) (proposing : Bool) :
    (votes v proposing).length = (fresh v).length + proposing.toNat := by
  cases proposing <;> simp [votes]

def required (participants percent : Nat) : Nat :=
  let n := (participants * percent + percent / 2) / 100
  if n = 0 then 1 else n

theorem required_iff (n p k : Nat) :
    required n p ≤ k ↔ 1 ≤ k ∧ n*p + p/2 < (k+1)*100 := by
  dsimp only [required]
  split <;> omega

theorem weight_bound (s : Stage) (n : Nat) : required n (weight s) ≤ required n 95 := by
  have h := (required_iff n 95 (required n 95)).mp (Nat.le_refl _)
  rw [required_iff]
  cases s <;> simp only [weight] <;> omega

theorem attainable (n : Nat) (pos : 0 < n) :
    required n 95 ≤ n ∧ required n 75 ≤ required n 95 := by
  have h := (required_iff n 95 (required n 95)).mp (Nat.le_refl _)
  rw [required_iff,required_iff]
  omega

def distinct : List Nat → List Nat
  | [] => []
  | t :: ts => if t ∈ ts then distinct ts else t :: distinct ts

theorem distinct_mem (t : Nat) (ts : List Nat) : t ∈ distinct ts ↔ t ∈ ts := by
  induction ts with
  | nil => simp [distinct]
  | cons a ts ih =>
    rw [distinct]
    split
    · rename_i mem
      simp only [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ mem) id⟩
    simp [ih]

theorem distinct_unique (ts : List Nat) : (distinct ts).Nodup := by
  induction ts with
  | nil => simp [distinct]
  | cons a ts ih =>
    rw [distinct]
    split <;> simp_all [distinct_mem]

def keys (ts : List Nat) := (distinct ts).mergeSort (fun a b => decide (b ≤ a))

theorem keys_mem (t : Nat) (ts : List Nat) : t ∈ keys ts ↔ t ∈ ts := by
  simp [keys,distinct_mem]

theorem keys_order (ts : List Nat) :
    (keys ts).Pairwise (fun a b => b ≤ a) ∧ (keys ts).Nodup := by
  constructor
  · have h := List.sorted_mergeSort (le := fun a b : Nat => decide (b ≤ a))
      (fun a b c => by simp; omega) (fun a b => by simp; omega) (distinct ts)
    simpa [keys] using h
  exact ((List.mergeSort_perm _ _).nodup_iff).mpr (distinct_unique ts)

structure Selection where
  time : Nat
  threshold : Nat
  agreed : Bool
  deriving Repr

def update (count : Nat → Nat) (need : Nat) (s : Selection) (t : Nat) : Selection :=
  if count t ≥ s.threshold then
    ⟨t,count t,s.agreed || decide (need ≤ count t)⟩
  else s

def walk (count : Nat → Nat) (need : Nat) (s : Selection) (ts : List Nat) :=
  ts.foldl (update count need) s

theorem walk_agrees (count : Nat → Nat) (need : Nat) (s : Selection) (ts : List Nat) :
    (walk count need s ts).agreed = true ↔
    s.agreed = true ∨ ∃ t ∈ ts, s.threshold ≤ count t ∧ need ≤ count t := by
  induction ts generalizing s with
  | nil => simp [walk]
  | cons t ts ih =>
    change (walk count need (update count need s t) ts).agreed = true ↔ _
    rw [ih]
    simp only [List.mem_cons,exists_eq_or_imp,update]
    by_cases eligible : s.threshold ≤ count t
    · by_cases enough : need ≤ count t
      · simp [eligible,enough]
      simp only [ge_iff_le,eligible,if_true,Bool.or_eq_true,decide_eq_true_eq,enough,
        or_false,and_false,false_or]
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨k,mem,le,h⟩
        exact ⟨k,mem,by omega,h⟩
      rintro ⟨k,mem,_,h⟩
      exact ⟨k,mem,by omega,h⟩
    simp [eligible]

theorem walk_bound (count : Nat → Nat) (need : Nat) (s : Selection) (ts : List Nat) (n : Nat)
    (base : s.threshold ≤ n) (bound : ∀ t ∈ ts, count t ≤ n) :
    (walk count need s ts).threshold ≤ n := by
  induction ts generalizing s with
  | nil => exact base
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bound
    apply ih (update count need s t) _ tail
    unfold update
    split <;> assumption

theorem walk_fixed (count : Nat → Nat) (need : Nat) (s : Selection) (ts : List Nat)
    (low : ∀ t ∈ ts, count t < s.threshold) : walk count need s ts = s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp low
    change walk count need (update count need s t) ts = s
    rw [update,if_neg (by omega)]
    exact ih tail

/-- With descending times, the last eligible maximum is the earliest such time. -/
theorem last_maximum (count : Nat → Nat) (need : Nat) (s : Selection) (before after : List Nat)
    (t : Nat) (eligible : s.threshold ≤ count t) (maximal : ∀ x ∈ before, count x ≤ count t)
    (last : ∀ x ∈ after, count x < count t) :
    (walk count need s (before ++ t :: after)).time = t := by
  have le := walk_bound count need s before (count t) eligible maximal
  change ((before ++ t :: after).foldl (update count need) s).time = t
  rw [List.foldl_append,List.foldl_cons]
  change (walk count need (update count need (walk count need s before) t) after).time = t
  rw [update,if_pos le,walk_fixed _ _ _ _ last]

def select (ts : List Nat) (s : Stage) : Selection :=
  walk (fun t => ts.count t) (required ts.length 75)
    ⟨0,required ts.length (weight s),false⟩ (keys ts)

def next (v : Times) (s : Stage) (pct : Nat) :=
  if (fresh v).isEmpty then s else advance s pct 0 0

def choose (v : Times) (proposing : Bool) (s : Stage) : Nat × Bool :=
  if (fresh v).isEmpty then (rounded v.ours v.resolution,true)
  else let out := select (votes v proposing) s; (out.time,out.agreed)

def Concentrated (ts : List Nat) (s : Stage) : Prop :=
  ∃ t ∈ ts, required ts.length (weight s) ≤ ts.count t ∧ required ts.length 75 ≤ ts.count t

theorem select_iff (ts : List Nat) (s : Stage) :
    (select ts s).agreed = true ↔ Concentrated ts s := by
  simp [select,walk_agrees,keys_mem,Concentrated]

theorem close_iff (v : Times) (proposing : Bool) (s : Stage) :
    (choose v proposing s).2 = true ↔ fresh v = [] ∨ Concentrated (votes v proposing) s := by
  by_cases h : fresh v = [] <;> simp [choose,h,select_iff]

def Strong (v : Times) (proposing : Bool) : Prop :=
  fresh v = [] ∨ ∃ t, required (votes v proposing).length 95 ≤ (votes v proposing).count t

theorem strong_agrees {v : Times} {proposing : Bool} (s : Stage) (strong : Strong v proposing) :
    (choose v proposing s).2 = true := by
  rw [close_iff]
  rcases strong with alone|⟨t,enough⟩
  · exact Or.inl alone
  right
  have pos := ((required_iff _ _ _).mp enough).1
  have n : 0 < (votes v proposing).length := Nat.lt_of_lt_of_le pos List.count_le_length
  exact ⟨t,List.count_pos_iff.mp pos,Nat.le_trans (weight_bound ..) enough,Nat.le_trans (attainable _ n).2 enough⟩

theorem unanimous {v : Times} {proposing : Bool}
    (same : ∃ t, ∀ x ∈ votes v proposing, t = x) : Strong v proposing := by
  by_cases alone : fresh v = []
  · exact Or.inl alone
  obtain ⟨t,h⟩ := same
  have n : 0 < (votes v proposing).length := by
    rw [vote_count]
    have p := List.length_pos_iff.mpr alone
    omega
  exact Or.inr ⟨t,(List.count_eq_length.mpr h).symm ▸ (attainable _ n).1⟩

theorem earliest_time (ts : List Nat) (s : Stage) (t : Nat)
    (eligible : required ts.length (weight s) ≤ ts.count t)
    (maximal : ∀ x ∈ ts, ts.count x ≤ ts.count t)
    (earliest : ∀ x ∈ ts, ts.count x = ts.count t → t ≤ x) :
    (select ts s).time = t := by
  have pos := ((required_iff _ _ _).mp eligible).1
  have mem := (keys_mem t ts).mpr (List.count_pos_iff.mp pos)
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp mem
  obtain ⟨order,unique⟩ := keys_order ts
  rw [eq] at order unique
  have later := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1
  have diff := (List.nodup_cons.mp (List.pairwise_append.mp unique).2.1).1
  unfold select
  rw [eq]
  apply last_maximum _ _ _ _ _ _ eligible
  · intro x h
    exact maximal x ((keys_mem ..).mp (by simp [eq,h]))
  intro x h
  have inc := later x h
  have ne : t ≠ x := fun hx => diff (hx.symm ▸ h)
  have inTs := (keys_mem x ts).mp (by simp [eq,h])
  have top := maximal x inTs
  have early := earliest x inTs
  omega

theorem none_eligible (ts : List Nat) (s : Stage)
    (low : ∀ t ∈ ts, ts.count t < required ts.length (weight s)) :
    (select ts s).time = 0 ∧ (select ts s).agreed = false := by
  have h : ∀ t ∈ keys ts, ts.count t < required ts.length (weight s) :=
    fun t mem => low t ((keys_mem ..).mp mem)
  unfold select
  rw [walk_fixed _ _ _ _ h]
  exact ⟨rfl,rfl⟩

theorem no_fresh_iff (v : Times) (clock : 20 ≤ v.now) :
    fresh v = [] ↔ ∀ p ∈ v.peers, p.seen + 20 ≤ v.now := by
  rw [fresh,List.filter_eq_nil_iff]
  simp
  constructor <;> intro h p mem <;> have le := h p mem <;> omega

theorem high_close_step (v : Times) (s : Stage) (pct : Nat)
    (high : 200 ≤ pct) (present : fresh v ≠ []) : next v s pct = nextStage s := by
  simp [next,present,high_stage s high (by decide : 0 ≤ 0)]

theorem three_updates (s : Stage) :
    nextStage (nextStage (nextStage s)) = .stuck := by
  cases s <;> rfl

/-- Updating the local proposal's time can also be triggered by a set
    change or by the local 12-second refresh interval. -/
def positionTime (v : Times) (ourSeen : Nat) (changed : Bool) (winner : Nat) :=
  if changed || winner != rounded v.ours v.resolution || ourSeen ≤ v.now - 12
  then winner else v.ours

theorem position_rounds (v : Times) (ourSeen : Nat) (changed : Bool) (winner : Nat)
    (aligned : rounded winner v.resolution = winner) :
    rounded (positionTime v ourSeen changed winner) v.resolution = winner := by
  unfold positionTime
  split
  · exact aligned
  rename_i hold
  simp at hold
  exact hold.1.2.symm

theorem vote_examples :
    required 5 70 = 3 ∧ required 5 75 = 4 ∧ required 5 95 = 5 ∧
    (select [30,20,30,20] .init).time = 20 ∧
    (select [30,20,30,20] .init).agreed = false ∧
    (select [0,0,0] .stuck).agreed = true := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · apply earliest_time
    · decide
    · intro x mem
      simp at mem
      rcases mem with rfl|rfl|rfl|rfl <;> decide
    intro x mem
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl <;> decide
  · apply Bool.eq_false_iff.mpr
    rw [Ne,select_iff]
    rintro ⟨x,mem,_,h⟩
    simp at mem
    rcases mem with rfl|rfl|rfl|rfl <;> revert h <;> decide
  rw [select_iff]
  exact ⟨0,by decide,by decide,by decide⟩

end XRPL.CloseVotes
