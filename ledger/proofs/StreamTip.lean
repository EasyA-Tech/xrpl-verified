import StreamCleanup
import BookTipRange

/-! Map successful BookTip results to stream candidates. Entry data are
    supplied at each observer call, with the cursor's actual presence bit. -/
namespace XRPL.StreamTip
open Stream StreamBudget
open Activation (Rules)
open BookTip (Cursor View)
open BookTipHistory (hits calls results)
open BookTipRange (Single)
variable {r : Rules} {b : Book} {n limit base : Nat} {t : Tip} {xs : List Tip}
  {s : Cursor} {vs : List View}

def enrich (value : Cursor → Entry) (s : Cursor) : Tip :=
  ⟨s.dir,s.index,s.quality,if s.entry then some (value s) else none⟩

def observed (value : Cursor → Entry) (s : Cursor) (vs : List View) :=
  (hits s vs).map (enrich value)

def live (value : Cursor → Entry) (r : Rules) (b : Book) (n limit : Nat)
    (s : Cursor) (vs : List View) := run r b n limit (observed value s vs)

def Ordered (xs : List Tip) := xs.Pairwise (fun a b => a.quality ≤ b.quality)

variable {value : Cursor → Entry}

theorem quality (one : Single base s) :
    Ordered (observed value s vs) := by
  rw [Ordered,observed,List.pairwise_map]
  exact BookTipRange.nondecreasing one vs

theorem seen (one : Single base s) (mem : t ∈ observed value s vs) :
    ∃ c ∈ hits s vs, t = enrich value c ∧ c.valid = true ∧
      0 < t.quality ∧ t.quality < 2^64 ∧ t.entry.isSome = c.entry := by
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
  have ok := (BookTipRange.history one vs c hit).1
  exact ⟨c,hit,rfl,ok.2.1,ok.2.2.2.1,ok.2.2.2.2,by cases h : c.entry <;> simp [enrich,h]⟩

theorem picked (one : Single base s) (sel : (live value r b n limit s vs).tip = some t) :
    ∃ c ∈ hits s vs, t = enrich value c ∧ c.valid = true ∧ c.entry = true ∧
      StreamFilter.Eligible r b c.quality (value c) := by
  obtain ⟨_,pre,rest,a,eq,_,_,hit⟩ := StreamSelection.selected.mp sel
  have mem : t ∈ observed value s vs := by rw [eq];simp
  obtain ⟨c,yes,rfl,active,_,_,entry⟩ := seen one mem
  obtain ⟨e,found,good,_⟩ := StreamFilter.judged.mp hit
  have key : c.entry = true := by rw [← entry,found];rfl
  have same : value c = e := by simpa [enrich,key] using found
  exact ⟨c,yes,rfl,active,key,same.symm ▸ good⟩

theorem raw_le {quality : Nat} (order : Ordered xs)
    (selected : (run r b n limit xs).tip = some t)
    (raw : (run r b n limit xs).raw = some quality) : quality ≤ t.quality := by
  obtain ⟨yes,pre,rest,_,eq,_,_,_⟩ := StreamSelection.selected.mp selected
  rw [StreamSelection.raw yes,eq] at raw
  rw [Ordered,eq] at order
  cases pre with
  | nil =>
    have same : t.quality = quality := Option.some.inj raw
    omega
  | cons h pre =>
    have same : h.quality = quality := Option.some.inj raw
    rw [← same]
    exact (List.pairwise_cons.mp order).1 t (by simp)

theorem filter_agrees {cs : List Cursor} {a b : Cursor → Option Nat}
    (h : ∀ c ∈ cs, a c = b c) : cs.filterMap a = cs.filterMap b := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨same,all⟩ := List.forall_mem_cons.mp h
    rw [List.filterMap_cons,List.filterMap_cons,same,ih all]

theorem delete_map (one : Single base s) (count : Nat) :
    ((observed value s vs).take count).filterMap StreamCleanup.touched =
      ((hits s vs).take count).filterMap BookTip.erase := by
  rw [observed,← List.map_take,List.filterMap_map]
  apply filter_agrees
  intro c mem
  have active := (BookTipRange.history one vs c (List.mem_of_mem_take mem)).1.2.1
  cases g : c.entry <;> simp [StreamCleanup.touched,enrich,BookTip.erase,active,g]

theorem replay (one : Single base s)
    (exactCalls : (results s vs).length =
      (skipped r b n limit (observed value s vs)).length+1) :
    calls s vs = (BookTip.erase s).toList ++ (live value r b n limit s vs).consumed := by
  let tips := observed value s vs
  let gone := skipped r b n limit tips
  have pre : gone <+: tips := (before r b n limit tips).1
  have eq : tips.take gone.length = gone := by
    obtain ⟨tail,hs⟩ := pre
    exact (congrArg (List.take gone.length) hs.symm).trans List.take_left
  have taken := delete_map (vs := vs) (value := value) one gone.length
  rw [show (observed value s vs).take gone.length = gone from eq] at taken
  rw [BookTipHistory.erasures,BookTipHistory.previous,exactCalls,List.take_succ_cons,
    live,(StreamCleanup.format r b n limit tips).2.2,taken]
  cases e : BookTip.erase s <;> simp [e,gone,tips]

theorem fresh (value : Cursor → Entry) (r : Rules) (b : Book) (n limit : Nat) (vs : List View)
    (exactCalls : (results (BookTip.openBook b.pays b.gets b.domain) vs).length =
      (skipped r b n limit (observed value (BookTip.openBook b.pays b.gets b.domain) vs)).length+1) :
    calls (BookTip.openBook b.pays b.gets b.domain) vs =
      (live value r b n limit (BookTip.openBook b.pays b.gets b.domain) vs).consumed :=
  replay (BookTipRange.initial ..) exactCalls

end XRPL.StreamTip
