import BridgeSeries

/-! Track the origin of the votes counted by native account creation.
    Stored votes at the starting point have a separate case. -/
namespace XRPL.BridgeCreateVotes
open BridgeSeries (View Item result world exec run envelope native request)
open BridgeWindow (votes hold advance Edit)
open BridgeWitness (Vote Eligible Unique)
open SignedClose (Primitives)
open BridgeSignature (Accepted)
open BridgeSetup (Spec Row)

def Input (x : Item) :=
  FlightKey.Bytes x.key ∧ FlightKey.Bytes x.signature

def evidence (q : Primitives) (b : Spec) (x : Item) :=
  BridgeSignature.vote q (envelope b x)

def Incoming (q : Primitives) (b : Spec) (k : Nat) (a : Vote) (x : Item) :=
  x.count = k ∧ a = evidence q b x ∧
  Accepted x.reads.cleanup q (envelope b x) ∧ Eligible x.reads.witnesses a

def Seen (q : Primitives) (b : Spec) (k : Nat) (a : Vote) (xs : List Item) :=
  ∃ x ∈ xs, Incoming q b k a x

def ballot (q : Primitives) (v : View) (x : Item) :=
  BridgeWitness.add x.reads.witnesses (votes (world v).window x.count)
    (evidence q v.row.spec x)

def selected (q : Primitives) (v : View) (x : Item) :=
  BridgeWitness.selected true (evidence q v.row.spec x).fields (ballot q v x).votes

variable {q : Primitives} {v w : View} {x : Item} {xs : List Item} {k : Nat}
    {a b : Vote} {ys : List Vote} {rs : List Nat} {e : BridgeWitness.Env}

theorem put (h : a ∈ BridgeWitness.put b ys) : a = b ∨ a ∈ ys := by
  induction ys with
  | nil => simp [BridgeWitness.put] at h; exact .inl h
  | cons y ys ih =>
    rw [BridgeWitness.put] at h
    split at h
    · rcases List.mem_cons.mp h with eq|mem
      · exact .inl eq
      exact .inr (List.mem_cons_of_mem _ mem)
    rcases List.mem_cons.mp h with eq|mem
    · exact .inr (List.mem_cons.mpr (.inl eq))
    exact (ih mem).imp_right (List.mem_cons_of_mem _)

theorem added (h : a ∈ (BridgeWitness.add e ys b).votes) : a = b ∨ a ∈ ys := by
  by_cases good : BridgeWitness.keyCode e b = 0
  · rw [BridgeWitness.add_votes good] at h
    exact put (BridgeWitness.clean_mem.mp h).1
  have mem : a ∈ BridgeWitness.clean e ys := by
    simpa [BridgeWitness.add,BridgeWitness.reconcile,BridgeWitness.insert,
      BridgeWitness.allowed,good] using h
  exact .inr (BridgeWitness.clean_mem.mp mem).1

theorem holds {page : Nat} (h : a ∈ votes
    (hold (world v).window x.count x.reads.witnesses (evidence q v.row.spec x) page) k) :
    a ∈ votes (world v).window k ∨ (x.count = k ∧ a = evidence q v.row.spec x) := by
  by_cases same : k = x.count
  · subst k
    simp only [votes,BridgeWindow.stored,Option.map_some,Option.getD_some] at h
    rcases added h with eq|old
    · exact .inr ⟨rfl,eq⟩
    exact .inl old
  exact .inl (by simpa [hold,votes,same] using h)

theorem old_or_new (n : native v.row.spec) (valid : Input x)
    (h : a ∈ votes (world (exec q v x).2).window k) :
    a ∈ votes (world v).window k ∨ Incoming q v.row.spec k a x := by
  cases eq : result q v x with
  | error _ =>
    rw [BridgeSeries.rollback eq] at h
    exact .inl h
  | ok pair =>
    obtain ⟨ev,u⟩ := pair
    obtain ⟨accepted,eligible,_⟩ := BridgeSeries.signed n valid.1 valid.2 eq
    rw [exec,eq] at h
    change a ∈ votes u.window k at h
    obtain ⟨_,_,action⟩ := BridgeArrival.certified.mp eq
    rcases BridgeArrival.post_iff.mp action with ⟨_,park⟩|⟨_,_,done⟩
    · obtain ⟨_,prior⟩ := BridgeArrival.park_iff.mp park
      have present : ∃ p, a ∈ votes (hold (world v).window x.count x.reads.witnesses
          (evidence q v.row.spec x) p) k := by
        rcases prior with ⟨row,_,rfl⟩|⟨_,p,_,rfl⟩
        · exact ⟨row.page,h⟩
        exact ⟨p,h⟩
      obtain ⟨_,mem⟩ := present
      rcases holds mem with old|⟨atK,rfl⟩
      · exact .inl old
      exact .inr ⟨atK,rfl,accepted,eligible⟩
    obtain ⟨_,_,rfl⟩ := BridgeArrival.complete_iff.mp done
    change a ∈ votes (advance (world v).window x.count) k at h
    by_cases same : k = x.count
    · simp [same,votes,BridgeWindow.frozen] at h
    exact .inl (by simpa [votes,advance,same] using h)

theorem origin (n : native v.row.spec) (valid : ∀ x ∈ xs, Input x)
    (h : a ∈ votes (world (run q v xs).2).window k) :
    a ∈ votes (world v).window k ∨ Seen q v.row.spec k a xs := by
  induction xs generalizing v with
  | nil => exact .inl h
  | cons x xs ih =>
    rcases ih (v := (exec q v x).2) n (fun y mem => valid y (List.mem_cons_of_mem _ mem)) h
      with old|⟨y,mem,seen⟩
    · rcases old_or_new n (valid x List.mem_cons_self) old with initial|new
      · exact .inl initial
      exact .inr ⟨x,List.mem_cons_self,new⟩
    exact .inr ⟨y,List.mem_cons_of_mem _ mem,seen⟩

theorem unique (ok : BridgeWindow.Valid (world v).window) (x : Item) (q : Primitives) :
    Unique (selected q v x) :=
  BridgeWitness.selected_unique _ _ (BridgeWitness.add_unique _ _
    (BridgeWindow.votes_unique ok x.count))

theorem selected_on_consumption {u : BridgeArrival.World}
    (ok : result q v x = .ok (.consume k rs,u)) :
    k = x.count ∧ v.row.claimCount + 1 = x.count ∧
    BridgeWitness.Quorum x.reads.witnesses (selected q v x) rs ∧
    evidence q v.row.spec x ∈ selected q v x := by
  obtain ⟨eq,_,h,next,quorum,_⟩ := BridgeArrival.accepted.mp ok
  exact ⟨eq,next,quorum,BridgeWitness.selected_add (BridgeWitness.key_iff.mpr h.authorized)⟩

theorem cumulative (n : native v.row.spec) (valid : ∀ y ∈ x::xs, Input y)
    {u : BridgeArrival.World} (ok : result q (run q v xs).2 x = .ok (.consume k rs,u))
    (mem : a ∈ selected q (run q v xs).2 x) :
    Eligible x.reads.witnesses a ∧
    BridgeWitness.matchesFields true (evidence q v.row.spec x).fields a = true ∧
    (a ∈ votes (world v).window k ∨ Seen q v.row.spec k a (xs ++ [x])) := by
  have hx := valid x List.mem_cons_self
  have same : (run q v xs).2.row.spec = v.row.spec := by rw [BridgeSeries.row]
  have fresh := BridgeSeries.signed (by rwa [same]) hx.1 hx.2 ok
  obtain ⟨rfl,_,_,_⟩ := selected_on_consumption ok
  obtain ⟨present,matchFields⟩ := BridgeWitness.selected_mem.mp mem
  rw [same] at matchFields
  refine ⟨BridgeWitness.add_valid present,matchFields,?_⟩
  rcases added present with eq|prior
  · rw [same] at eq fresh
    exact .inr ⟨x,by simp,rfl,eq,fresh.1,by rw [eq]; exact fresh.2.1⟩
  rcases origin n (fun y hy => valid y (List.mem_cons_of_mem _ hy)) prior with old|⟨y,hy,submit⟩
  · exact .inl old
  exact .inr ⟨y,List.mem_append_left _ hy,submit⟩

theorem from_empty {r : Row} (n : native r.spec)
    (initial : r.claimCount = 0) (valid : ∀ y ∈ x::xs, Input y)
    {u : BridgeArrival.World} {accounts : BridgeTransfer.Accounts}
    (ok : result q (run q (BridgeSeries.initial r accounts) xs).2 x = .ok (.consume k rs,u)) :
    let v := (run q (BridgeSeries.initial r accounts) xs).2
    let group := selected q v x
    Unique group ∧ BridgeWitness.Quorum x.reads.witnesses group rs ∧
    ∀ a ∈ group, Eligible x.reads.witnesses a ∧
      BridgeWitness.matchesFields true (evidence q r.spec x).fields a = true ∧
      Seen q r.spec k a (xs ++ [x]) := by
  have start : BridgeWindow.Valid (world (BridgeSeries.initial r accounts)).window := by
    simp [BridgeWindow.Valid,world,BridgeSeries.initial,initial]
  have safe := BridgeWindow.valid start (BridgeSeries.trace q _ xs)
  refine ⟨unique safe _ _,(selected_on_consumption ok).2.2.1,?_⟩
  intro a mem
  obtain ⟨one,two,prior|new⟩ := cumulative n valid ok mem
  · simp [world,BridgeSeries.initial,votes] at prior
  exact ⟨one,two,new⟩

theorem weight {u : BridgeArrival.World}
    (ok : result q v x = .ok (.consume k rs,u)) (bounded : BridgeWitness.Bounded x.reads.witnesses)
    (len : (votes (world v).window x.count).length ≤ 256) :
    x.reads.witnesses.quorum ≤ BridgeWitness.total x.reads.witnesses (selected q v x) ∧
    rs = (selected q v x).map Vote.reward ∧ rs.length ≤ 257 := by
  have h := (selected_on_consumption ok).2.2.1
  have width : (selected q v x).length ≤ 257 :=
    Nat.le_trans (BridgeWitness.selected_sub _ _ _).length_le
      (Nat.le_trans (BridgeWitness.add_length _ _ _) (Nat.succ_le_succ len))
  obtain ⟨lo,eq⟩ := (BridgeWitness.quorum_exact bounded width).mp h
  exact ⟨lo,eq,by rw [eq,List.length_map]; exact width⟩

theorem stale (seen : v.slots k = some p) (old : k ≤ v.row.claimCount)
    (q : Primitives) (xs : List Item) :
    (run q v xs).2.slots k = some p ∧ ¬BridgeWindow.Valid (world v).window := by
  refine ⟨((BridgeWindow.earlier (BridgeSeries.trace q v xs) old).1).trans seen,?_⟩
  intro valid
  exact Nat.not_lt_of_ge old (valid.2 k p seen).1

theorem malformed (seen : v.slots k = some p) (dupe : ¬Unique p.votes) :
    ¬BridgeWindow.Valid (world v).window := fun valid => dupe (valid.2 _ _ seen).2.2.2

end XRPL.BridgeCreateVotes
