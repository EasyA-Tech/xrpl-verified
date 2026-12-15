import RootSeal
import TreeUpdate

/-! Conservation, replay and proof-path accounting at the stored tree,
    including disjoint post-processing. See ../RootTotals.md. -/
namespace XRPL.RootTotals
open SHAMap Pipeline Settlement RootView
open RootCodec (Row)
open RootSeal (Closed)
open scoped Classical
noncomputable section

def drops (t : Tree) (k : Key) : Int :=
  ((TreeUpdate.getRow t k).map Row.balance).getD 0

def counter (t : Tree) (k : Key) : Nat :=
  ((TreeUpdate.getRow t k).map Row.sequence).getD 0

def total (t : Tree) (ks : List Key) : Int := (ks.map (drops t)).sum

def untouched (edits : List Mutation.Edit) (k : Key) : Prop :=
  ∀ op ∈ edits, op.key ≠ k

variable {e : Policy} {h : Hash} {height : Nat} {rs : List Receipt} {s u : State}
   {t v : Tree} {ms : List Record.Mark} {items : List Closure.Item}
   {parent : Finality.Header} {clock : Seal.Timing} {b : Seal.Block}
   {edits : List Mutation.Edit} {k : Key} {ks : List Key} {r : Receipt} {n : Nat}

theorem decoded (t : Tree) (k : Key) : TreeUpdate.getRow t k = read t k := by
  rw [TreeUpdate.getRow,TreeUpdate.get_eq]
  rfl

theorem agree (mirror : Mirror e h height rs s t) (watch : watched rs n) :
    drops t (e.key n) = Roster.balance e s (e.key n) ∧
    counter t (e.key n) = seqNo e s (e.key n) := by
  simp only [drops,counter,decoded,Roster.balance,seqNo,mirror.agree n watch]
  cases read t (e.key n) <;> exact ⟨rfl,rfl⟩

theorem watched_key (mem : k ∈ affected e rs) : ∃ n, watched rs n ∧ e.key n = k := by
  obtain ⟨p,hp,side⟩ := (Roster.participants_mem ..).mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  cases r with
  | paid p =>
    rcases side with src|dst
    · exact ⟨p.src,⟨_,hr,Or.inl rfl⟩,src.symm⟩
    · exact ⟨p.dst,⟨_,hr,Or.inr rfl⟩,dst.symm⟩
  | charged p f =>
    exact ⟨p.src,⟨_,hr,Or.inl rfl⟩,side.elim Eq.symm Eq.symm⟩

theorem source_affected (e : Policy) (mem : r ∈ rs) : source e r ∈ affected e rs := by
  have hit := ((covered e rs).2 r mem).1
  cases r <;> exact hit

theorem address_safe (cl : Closed e h parent clock s t items rs u edits ms b) (n : Nat) :
    untouched edits (e.key n) := fun op hop => cl.maintenance op hop n

theorem affected_safe (cl : Closed e h parent clock s t items rs u edits ms b)
    (mem : k ∈ affected e rs) : untouched edits k := by
  obtain ⟨n,_,rfl⟩ := watched_key mem
  exact address_safe cl n

theorem frame (cl : Closed e h parent clock s t items rs u edits ms b)
    (safe : untouched edits k) (outside : k ∉ affected e rs) :
    lookup k 0 b.state.tree = lookup k 0 t := by
  obtain ⟨_,_,tr,done⟩ := cl.stored
  exact (Mutation.untouched tr.post.storedOk.1 done safe).trans (tr.frame k outside)

theorem roster_total (mirror : Mirror e h height rs s t)
    (inside : ∀ k ∈ ks, ∃ n, watched rs n ∧ e.key n = k) :
    total t ks = Roster.total e s ks := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro k mem
  obtain ⟨n,see,rfl⟩ := inside k mem
  exact (agree mirror see).1

theorem affected_total (mirror : Mirror e h height rs s t) :
    total t (affected e rs) = Roster.total e s (affected e rs) :=
  roster_total mirror (fun _ mem => watched_key mem)

theorem accounted (cl : Closed e h parent clock s t items rs u edits ms b) :
    total b.state.tree (affected e rs) + (rs.map fee).sum = total t (affected e rs) ∧
    (b.header.drops.val : Int) - total b.state.tree (affected e rs) =
      (parent.drops.val : Int) - total t (affected e rs) := by
  have hdr := (RootSeal.header_accounting cl).2.1
  have balance := cl.checked.total
  rw [affected_total cl.start,affected_total cl.post]
  exact ⟨balance,by omega⟩

theorem fee_limits (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b) :
    0 ≤ (rs.map fee).sum ∧ (rs.map fee).sum ≤ total t (affected e rs) ∧
    (rs.map fee).sum ≤ (rs.map fun r => (packet r).fee).sum ∧
    (parent.drops.val : Int) - (b.header.drops.val : Int) = (rs.map fee).sum := by
  rw [affected_total cl.start]
  have hdr := (RootSeal.header_accounting cl).2.1
  exact ⟨(fees cl.checked.chain).1,fee_bound codec cl.start.abstractOk cl.checked.chain,
    cl.checked.upper,by omega⟩

theorem net_key (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (safe : untouched edits k) :
    drops b.state.tree k = drops t k + (rs.map fun r => Roster.delta e (posting r) k).sum ∧
    counter b.state.tree k = counter t k + (rs.map (consumes e k)).sum := by
  by_cases hit : k ∈ affected e rs
  · obtain ⟨n,see,rfl⟩ := watched_key hit
    obtain ⟨ba,sa⟩ := agree cl.start see
    obtain ⟨bb,sb⟩ := agree cl.post see
    rw [ba,bb,sa,sb]
    exact ⟨(balances_along codec cl.start.abstractOk cl.checked.chain _).1,
      ((sequences codec cl.start.abstractOk cl.checked.chain).2.2 _).1⟩
  · have same := frame cl safe hit
    have reads : TreeUpdate.getRow b.state.tree k = TreeUpdate.getRow t k := by
      simp only [decoded,RootView.read,same]
    have zeros (qs : List Receipt) (sub : qs ⊆ rs) :
        (qs.map fun r => Roster.delta e (posting r) k).sum = 0 ∧
        (qs.map (consumes e k)).sum = 0 := by
      induction qs with
      | nil => exact ⟨rfl,rfl⟩
      | cons r qs ih =>
        have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        have mem : r ∈ rs := sub List.mem_cons_self
        have both := (covered e rs).2 r mem
        have src : k ≠ e.key (posting r).src := fun eq => hit (eq.symm ▸ both.1)
        have dst : k ≠ e.key (posting r).dst := fun eq => hit (eq.symm ▸ both.2)
        have payer : k ≠ source e r := fun eq => hit (eq.symm ▸ source_affected e mem)
        simp only [List.map_cons,List.sum_cons,tail.1,tail.2]
        simp [Roster.delta,consumes,src,dst,payer]
    obtain ⟨a,c⟩ := zeros rs (fun _ h => h)
    rw [a,c,Int.add_zero,Nat.add_zero]
    simp only [drops,counter,reads,and_self]

theorem total_change (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (safe : ∀ k ∈ ks, untouched edits k) :
    total b.state.tree ks - total t ks = Roster.total e u ks - Roster.total e s ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have rest := ih (fun j hj => safe j (List.mem_cons_of_mem _ hj))
    have changed := (net_key codec cl (safe k List.mem_cons_self)).1
    have modeled := (balances_along codec cl.start.abstractOk cl.checked.chain k).1
    simp only [total,Roster.total,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem covering_total (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (safe : ∀ k ∈ ks, untouched edits k) (nd : ks.Nodup) (sup : affected e rs ⊆ ks) :
    total b.state.tree ks + (rs.map fee).sum = total t ks ∧
    (b.header.drops.val : Int) - total b.state.tree ks = (parent.drops.val : Int) - total t ks := by
  have covered' : ∀ c ∈ rs, Roster.covers e ks (posting c) := by
    intro c mem
    have old := (covered e rs).2 c mem
    exact ⟨sup old.1,sup old.2⟩
  have change := total_change codec cl safe
  have abstractLaw := conserve codec cl.start.abstractOk cl.checked.chain nd covered'
  have hdr := (RootSeal.header_accounting cl).2.1
  omega


theorem has_row (m : Mirror e h height rs s t) (mem : k ∈ affected e rs)
    (nonempty : readAt e s k ≠ none) : ∃ x, TreeUpdate.getRow t k = some x ∧ RootCodec.Valid x := by
  obtain ⟨n,see,rfl⟩ := watched_key mem
  cases old : readAt e s (e.key n) with
  | none => exact False.elim (nonempty old)
  | some a =>
    obtain ⟨x,hit,valid,_⟩ := RootView.extract m see old
    exact ⟨x,(decoded ..).trans hit,valid⟩

theorem stored_rows (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (mem : k ∈ affected e rs) :
    ∃ x y, TreeUpdate.getRow t k = some x ∧ TreeUpdate.getRow b.state.tree k = some y ∧
      RootCodec.Valid x ∧ RootCodec.Valid y ∧
      y.balance = x.balance + (rs.map fun r => Roster.delta e (posting r) k).sum ∧
      y.sequence = x.sequence + (rs.map (consumes e k)).sum := by
  have present := (affected_before codec cl.start.abstractOk cl.checked.chain k mem).1
  have dom := (balances_along codec cl.start.abstractOk cl.checked.chain k).2.2
  obtain ⟨x,hx,vx⟩ := has_row cl.start mem present
  obtain ⟨y,hy,vy⟩ := has_row cl.post mem (fun absent => present (dom.mp absent))
  refine ⟨x,y,hx,hy,vx,vy,?_⟩
  simpa [drops,counter,hx,hy] using net_key codec cl (affected_safe cl mem)

theorem final_sequence (codec : CodecOK e) (ok : Mutation.canonical s.tree) (ch : Chain e s rs u) :
    ∀ r ∈ rs, (packet r).seq < seqNo e u (source e r) := by
  induction ch with
  | nil => simp
  | @cons s bs r v rs u app rest ih =>
    have good := Settlement.canonical codec ok app
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · have start := (advance codec ok app).1
      have inc := ((sequences codec ok (.cons app rest)).2.2 (source e q)).1
      rw [inc,start,List.map_cons,List.sum_cons]
      simp [consumes]
      omega
    · exact ih good q tail

theorem stored_stale (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (mem : r ∈ rs) :
    counter t (source e r) ≤ (packet r).seq ∧ (packet r).seq < counter b.state.tree (source e r) := by
  have see : watched rs (packet r).src := ⟨r,mem,Or.inl rfl⟩
  unfold source
  rw [(agree cl.start see).2,(agree cl.post see).2]
  exact ⟨((sequences codec cl.start.abstractOk cl.checked.chain).2.2 _).2 r mem rfl,
    final_sequence codec cl.start.abstractOk cl.checked.chain r mem⟩

theorem state_reuse (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (mem : r ∈ rs) (same : parent.state = b.header.state) :
    ∃ x ∈ walk h (source e r) 0 t, ∃ y ∈ walk h (source e r) 0 b.state.tree,
      HashException h x y := by
  apply RootView.distinguish (cl.origin.digest.symm.trans (same.trans cl.header.digest))
  intro eq
  have moved := stored_stale codec cl mem
  have diff := Nat.ne_of_lt (Nat.lt_of_le_of_lt moved.1 moved.2)
  exact diff (by simp only [counter,decoded,eq])

def inspect (h : Hash) (digest : Digest) (paths : Key → List Node) : List Key → Option Int
  | [] => some 0
  | k :: tail => do
    let x ← RootView.check h k digest (paths k)
    let rest ← inspect h digest paths tail
    some (x.balance + rest)

def ExceptionAt (h : Hash) (t : Tree) (ks : List Key) (paths : Key → List Node) : Prop :=
  ∃ k ∈ ks, ∃ x ∈ walk h k 0 t, ∃ y ∈ paths k, HashException h x y

theorem read_total (present : ∀ k ∈ ks, ∃ x, TreeUpdate.getRow t k = some x) (h : Hash) :
    inspect h (root h t) (AccountJournal.proofFor h t) ks = some (total t ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨x,hx⟩ := present k List.mem_cons_self
    have tail := ih (fun j hj => present j (List.mem_cons_of_mem _ hj))
    have first := (opening h t k).trans ((decoded ..).symm.trans hx)
    change RootView.check h k (root h t) (AccountJournal.proofFor h t k) = some x at first
    rw [inspect,first]
    simp only [Option.bind_eq_bind,Option.some_bind,tail]
    simp [total,drops,hx]

theorem stored_paths (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b) :
    inspect h parent.state (AccountJournal.proofFor h t) (affected e rs) =
      some (total t (affected e rs)) ∧
    inspect h b.header.state (AccountJournal.proofFor h b.state.tree) (affected e rs) =
      some (total b.state.tree (affected e rs)) := by
  rw [cl.origin.digest,cl.header.digest]
  constructor
  · apply read_total
    intro k mem
    obtain ⟨x,_,left,_⟩ := stored_rows codec cl mem
    exact ⟨x,left⟩
  · apply read_total
    intro k mem
    obtain ⟨_,y,_,right,_⟩ := stored_rows codec cl mem
    exact ⟨y,right⟩

theorem inspect_sound {paths : Key → List Node} {sum : Int}
    (ok : inspect h (root h t) paths ks = some sum) (free : ¬ExceptionAt h t ks paths) :
    sum = total t ks := by
  induction ks generalizing sum with
  | nil => simpa [inspect,total] using ok.symm
  | cons k ks ih =>
    simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq] at ok
    obtain ⟨x,hx,rest,hr,rfl⟩ := ok
    have real := (RootView.check_binding hx).2.resolve_right (fun bad => free ⟨k,List.mem_cons_self,bad⟩)
    have tail := ih hr (by
      rintro ⟨q,hq,bad⟩
      exact free ⟨q,List.mem_cons_of_mem _ hq,bad⟩)
    change _ = drops t k + total t ks
    rw [tail]
    simp [drops,decoded,real]


theorem audit (cl : Closed e h parent clock s t items rs u edits ms b)
    {before after : Key → List Node} {x y : Int}
    (initial : inspect h parent.state before (affected e rs) = some x)
    (final : inspect h b.header.state after (affected e rs) = some y) :
    (y + (rs.map fee).sum = x ∧ x - y = (parent.drops.val : Int) - (b.header.drops.val : Int)) ∨
    ExceptionAt h t (affected e rs) before ∨ ExceptionAt h b.state.tree (affected e rs) after := by
  by_cases problem : ExceptionAt h t (affected e rs) before ∨ ExceptionAt h b.state.tree (affected e rs) after
  · exact Or.inr problem
  have old : parent.state = root h t := cl.origin.digest
  rw [old] at initial
  rw [cl.header.digest] at final
  rw [inspect_sound initial (not_or.mp problem).1,inspect_sound final (not_or.mp problem).2]
  have laws := accounted cl
  exact Or.inl ⟨laws.1,by omega⟩

theorem stale_opening (codec : CodecOK e) (cl : Closed e h parent clock s t items rs u edits ms b)
    (mem : r ∈ rs) {path : List Node} {x : Row}
    (accepted : RootView.check h (source e r) b.header.state path = some x) :
    (packet r).seq < x.sequence ∨
    ∃ a ∈ walk h (source e r) 0 b.state.tree, ∃ y ∈ path, HashException h a y := by
  rw [cl.header.digest] at accepted
  rcases (RootView.check_binding accepted).2 with real | bad
  · exact Or.inl (by simpa [counter,decoded,real] using (stored_stale codec cl mem).2)
  exact Or.inr bad

end
end XRPL.RootTotals

#print axioms XRPL.RootTotals.accounted
#print axioms XRPL.RootTotals.covering_total
#print axioms XRPL.RootTotals.stored_rows
#print axioms XRPL.RootTotals.stored_paths
#print axioms XRPL.RootTotals.audit
#print axioms XRPL.RootTotals.stale_opening

