import ReachableForward

/-! The most recent cache writer at a forward index is a successful
reverse invocation. The witness is an occurrence in the same trace. -/
namespace XRPL.ReachablePrior
open Strand StrandPath
open BookStep (Amounts)

def Latest (f : Observe) (trace : List Request) (i : Nat) (a : Amounts) : Prop :=
  ∃ pre q post, trace = pre ++ q :: post ∧ q.serial = pre.length ∧ q.index = i ∧
    q.dir = .reverse ∧ failure (f q) = none ∧ (f q).amount = a ∧
    ∀ p ∈ post, p.index ≠ i

def History (f : Observe) (s : State) : Prop :=
  ∀ q ∈ s.trace, q.dir = .forward →
    ∃ pre post a, s.trace = pre ++ q :: post ∧ q.serial = pre.length ∧
      q.prior.amount = some a ∧ Latest f pre q.index a

def Cover (f : Observe) (s : State) (i : Nat) : Prop :=
  ∀ k, i ≤ k → k < s.steps.length → ∃ a, read s.steps k = some a ∧ Latest f s.trace k a

variable {cfg : Config} {f : Observe} {s : State} {i j k n b : Nat}
    {maximum : Option Nat} {xs : List Request} {a : Amounts} {q : Request} {d : Dir}

theorem retain (h : Latest f xs k a) (ne : q.index ≠ k) :
    Latest f (xs ++ [q]) k a := by
  obtain ⟨pre,p,post,eq,serial,index,dir,ok,amount,clear⟩ := h
  refine ⟨pre,p,post ++ [q],by simp [eq],serial,index,dir,ok,amount,?_⟩
  intro u hu
  rcases List.mem_append.mp hu with old | sole
  · exact clear u old
  exact (List.mem_singleton.mp sole).symm ▸ ne

theorem past (h : History f s)
    (call : d = .forward → ∃ a, read s.steps i = some a ∧ Latest f s.trace i a) :
    History f (invoke f s i d b) := by
  intro req mem dir
  simp only [invoke,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · obtain ⟨pre,post,v,eq,serial,prior,writer⟩ := h req old dir
    exact ⟨pre,post ++ [ask s i d b],v,by simp [invoke,eq],serial,prior,writer⟩
  obtain ⟨v,cached,writer⟩ := call dir
  change d = .forward at dir
  subst d
  exact ⟨s.trace,[],v,rfl,rfl,Reachable.available cached _,writer⟩

theorem preserve (h : Cover f s i) : Cover f (invoke f s i d b) (i+1) := by
  intro k lo hi
  simp only [invoke,List.length_set] at hi
  obtain ⟨v,read',writer⟩ := h k (by omega) hi
  refine ⟨v,?_,retain writer (show i ≠ k by omega)⟩
  simp only [StrandPath.read,invoke,List.getElem?_set_ne (show i ≠ k by omega)]
  exact read'

theorem write (co : Coherent f) (h : Cover f s (i+1)) (inside : i < s.steps.length)
    (ok : (invoke f s i .reverse b).reason = none) :
    Cover f (invoke f s i .reverse b) i := by
  have change := changed co (by decide : Dir.reverse ≠ .valid) inside ok
  intro k lo hi
  by_cases eq : k = i
  · subst k
    exact ⟨_,change.2.2,s.trace,ask s i .reverse b,[],rfl,rfl,rfl,rfl,ok,rfl,by simp⟩
  rw [change.1] at hi
  obtain ⟨v,entry,writer⟩ := h k (by omega) hi
  refine ⟨v,?_,retain writer (show i ≠ k by omega)⟩
  rw [StrandPath.read,change.2.1 _ eq]
  exact entry

theorem require_past (h : History f s) (dry mismatch : Failure) (ok : Bool) :
    History f (require s dry mismatch ok) := by
  unfold require
  (repeat' split) <;> exact h

theorem step (co : Coherent f) (start : History f s) (h : Cover f s (i+1))
    (inside : i < s.steps.length) :
    let z := reverseStep cfg f maximum s i b
    History f z ∧ (z.reason = none → Cover f z (max 1 i)) := by
  let z := invoke f s i .reverse b
  have track : History f z := past start (by simp)
  have len : z.steps.length = s.steps.length := List.length_set
  change History f (adjust cfg f maximum z i b) ∧ _
  unfold reverseStep
  change _ ∧ ((adjust cfg f maximum z i b).reason = none → Cover f (adjust cfg f maximum z i b) _)
  unfold adjust
  split
  next bad => exact ⟨track,fun no => False.elim (by simp [no] at bad)⟩
  next good =>
    have live : z.reason = none := by simpa using good
    have seen : Cover f z i := write co h inside live
    split
    · exact ⟨track,fun no => False.elim (by simp [failed] at no)⟩
    split
    next over =>
      obtain ⟨rfl,cap,rfl,_⟩ := StrandReverse.exceeds_iff.mp over
      let u := {z with sandbox := cfg.base}
      have here : History f u := track
      have ready : Cover f u 0 := seen
      have pre : History f (invoke f u 0 .forward cap) :=
        past here (fun _ => seen 0 (Nat.le_refl _) (by omega))
      refine ⟨require_past (s := limited (invoke f u 0 .forward cap) 0) pre _ _ _,?_⟩
      intro ok
      unfold inputLimit at ok ⊢
      dsimp only at ok ⊢
      rw [StrandReverse.require_same ok]
      exact preserve (b := cap) (d := .forward) ready
    split
    · let u := {z with sandbox := cfg.base,funds := cfg.base}
      have here : History f u := track
      have pre : History f (invoke f u i .reverse z.amount.get) := past here (by simp)
      refine ⟨require_past (s := limited (invoke f u i .reverse z.amount.get) i) pre _ _ _,?_⟩
      intro ok
      have fresh : Cover f u (i+1) := fun k lo hi => seen k (by omega) hi
      have yes := (StrandReverse.retry_ok.mp ok).1
      have latest := write (b := z.amount.get) co fresh
        (show i < u.steps.length by change i < z.steps.length; omega) yes
      unfold retry at ok ⊢
      dsimp only at ok ⊢
      rw [StrandReverse.require_same ok]
      exact fun k lo hi => latest k (by omega) hi
    exact ⟨track,fun _ k lo hi => seen k (by omega) hi⟩

theorem down (co : Coherent f) (start : History f s) (h : Cover f s i)
    (inside : i ≤ s.steps.length) :
    let z := descend cfg f maximum i s b
    History f z ∧ (z.reason = none → Cover f z 1) := by
  induction i generalizing s b with
  | zero => exact ⟨start,fun _ k lo hi => h k (by omega) hi⟩
  | succ i ih =>
    have current := step (cfg := cfg) (maximum := maximum) (b := b) co start h inside
    by_cases ok : (reverseStep cfg f maximum s i b).reason = none
    · rw [StrandForward.descending ok]
      cases i with
      | zero => exact current
      | succ i =>
        have width : (reverseStep cfg f maximum s (i+1) b).steps.length = s.steps.length := by
          unfold reverseStep adjust
          have same (st : State) (dry mismatch : Failure) (valid : Bool) :
              (require st dry mismatch valid).steps = st.steps := by
            unfold require
            (repeat' split) <;> rfl
          (repeat' split) <;> simp [inputLimit,retry,same,limited,failed,invoke]
        exact ih current.1 (by simpa using current.2 ok) (by omega)
    rw [StrandForward.descend_stop ok]
    exact ⟨current.1,fun bad => False.elim (ok bad)⟩

theorem up (start : History f s) (h : Cover f s i) (inside : i+n ≤ s.steps.length) :
    History f (ascend f n s i b) := by
  induction n generalizing s i b with
  | zero => exact start
  | succ n ih =>
    have called : History f (invoke f s i .forward b) :=
      past start (fun _ => h i (Nat.le_refl _) (by omega))
    by_cases ok : (forwardStep f s i b).reason = none
    · rw [StrandForward.ascending ok,StrandForward.same ok]
      exact ih called (preserve h) (by simp [invoke];omega)
    rw [StrandForward.ascend_stop ok]
    exact require_past called _ _ _

theorem walk_history {steps : List Cache} (co : Coherent f) :
    History f (walk cfg steps maximum b f) := by
  unfold walk
  simp only
  split
  · simp [History,init,failed]
  split
  · simp [History,init,failed]
  let z := descend cfg f maximum steps.length (init cfg steps) b
  have past : History f z ∧ (z.reason = none → Cover f z 1) :=
    down co (by simp [History,init]) (by intro k low high; simp [init] at high; omega) (Nat.le_refl _)
  change History f (resume f steps.length z)
  by_cases ok : z.reason = none
  · obtain ⟨_,seg⟩ := StrandInvariant.reverse_pass (s := init cfg steps) (i := steps.length)
      (budget := b) (target := b) (size := steps.length) co
      ⟨rfl,Nat.le_refl _,.nil _ _⟩ ok
    have len : z.steps.length = steps.length := seg.1
    cases lim : z.limit with
    | none =>
      rw [StrandForward.kept ok lim]
      exact past.1
    | some pair =>
      obtain ⟨i,v⟩ := pair
      rw [StrandForward.resumed ok lim]
      by_cases out : steps.length ≤ i+1
      · rw [Nat.sub_eq_zero_of_le out,ascend]
        exact past.1
      exact up past.1 (fun k lo hi => past.2 ok k (by omega) hi) (by omega)
  rw [resume,if_pos (by cases h : z.reason <;> simp_all)]
  exact past.1

theorem debug_history (start : History f s) : History f (debug cfg f s b) := by
  have visit {z : State} (h : History f z) (n i x : Nat) : History f (verify f n z i x) := by
    induction n generalizing z i x with
    | zero => exact h
    | succ n ih =>
      have fwd : History f (invoke f z i .valid x) := past h (by simp)
      rw [verify]
      split
      · exact fwd
      exact ih fwd _ _
  rw [debug]
  split
  · exact visit (z := {s with sandbox := cfg.base,funds := cfg.base}) start _ _ _
  exact start

theorem writer {steps : List Cache} (co : Coherent f)
    (mem : q ∈ (run cfg steps maximum b f).trace) (dir : q.dir = .forward) :
    ∃ pre post a, (run cfg steps maximum b f).trace = pre ++ q :: post ∧
      q.serial = pre.length ∧ q.prior.amount = some a ∧ Latest f pre q.index a := by
  let w := walk cfg steps maximum b f
  have h : History f w := walk_history co
  have final : ∃ z, (finish cfg f w).trace = z.trace ∧ History f z := by
    rw [finish]
    split
    · exact ⟨w,rfl,h⟩
    split
    · exact ⟨w,rfl,h⟩
    next a eq => exact ⟨debug cfg f w a.pay,rfl,debug_history h⟩
  obtain ⟨z,eq,valid⟩ := final
  change (run cfg steps maximum b f).trace = z.trace at eq
  rw [eq] at mem ⊢
  exact valid q mem dir

theorem linked {steps : List Cache} (c : Reachable.Local cfg f)
    (mem : q ∈ (run cfg steps maximum b f).trace) (dir : q.dir = .forward) :
    ∃ pre r mid post, (run cfg steps maximum b f).trace =
       (pre ++ r :: mid) ++ q :: post ∧
       r.serial = pre.length ∧ r.serial < q.serial ∧ r.index = q.index ∧
       r.dir = .reverse ∧ failure (f r) = none ∧
       (∀ p ∈ mid, p.index ≠ q.index) ∧
       q.prior.amount = some (f r).amount ∧ q.amount ≤ (f r).amount.pay ∧
       (failure (f q) = none → (f q).amount.get ≤ (f r).amount.get) := by
  obtain ⟨_,post,a,eq,num,prior,pre,r,mid,rfl,serial,index,d,ok,rfl,clear⟩ :=
    writer c.stored mem dir
  obtain ⟨t,cached,origin,le⟩ := ReachableForward.trace c mem dir
  cases Option.some.inj (prior.symm.trans cached)
  have strict : r.serial < q.serial := by simp [serial,num]
  exact ⟨pre,r,mid,post,eq,serial,strict,index,d,ok,clear,prior,le,c.forward q dir _ prior origin le⟩

end XRPL.ReachablePrior
