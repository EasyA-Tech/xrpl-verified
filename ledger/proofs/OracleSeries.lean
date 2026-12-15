import Std

/-! PriceDataSeries for a decoded OracleSet transaction. The two currencies
    are compared as unsigned 160-bit values represented by natural numbers. -/
namespace XRPL.OracleSeries

abbrev Key := Nat × Nat

structure Entry where
  base : Nat
  quote : Nat
  price : Option Nat
  scale : Option Nat
  deriving DecidableEq, Repr

def key (e : Entry) : Key := (e.base,e.quote)
def keys (xs : List Entry) := xs.map key
def Distinct (xs : List Entry) := (keys xs).Nodup

def Pair (existsRow : Bool) (e : Entry) :=
  e.base ≠ e.quote ∧ e.scale.getD 0 ≤ 20 ∧ (e.price = none → existsRow = true)

def test (existsRow : Bool) (xs : List Entry) : Bool :=
  decide (keys xs).Nodup && xs.all (fun e =>
    e.base != e.quote && decide (e.scale.getD 0 ≤ 20) && (e.price.isSome || existsRow))

structure Plan where
  pairs : List Key
  missing : List Key
  deriving DecidableEq, Repr

def Plan.count (p : Plan) := p.pairs.length
def Plan.miss (p : Plan) := !p.missing.isEmpty

def reserve (count : Nat) := if count > 5 then 2 else 1

def put (k : Key) (ks : List Key) := if k ∈ ks then ks else k::ks
def priced (xs : List Entry) := xs.filter (fun a => a.price.isSome)
def deleted (xs : List Entry) := xs.filter (fun a => a.price.isNone)

def seed (xs : List Entry) : Plan :=
  ⟨(keys (priced xs)).foldr put [], (keys (deleted xs)).foldr put []⟩

def visit (p : Plan) (e : Entry) : Plan :=
  if key e ∈ p.pairs then p
  else if key e ∈ p.missing then {p with missing := p.missing.erase (key e)}
  else {p with pairs := key e :: p.pairs}

def plan (old xs : List Entry) := old.foldl visit (seed xs)

def read (k : Key) (xs : List Entry) : Option Entry :=
  xs.find? (fun e => key e == k)

def clear (e : Entry) : Entry := {e with price := none,scale := none}
def erase (k : Key) (xs : List Entry) := xs.filter (fun e => key e != k)
def insert (e : Entry) (xs : List Entry) := e :: erase (key e) xs

def le (x y : Entry) :=
  decide (x.base < y.base ∨ (x.base = y.base ∧ x.quote ≤ y.quote))

def sort (xs : List Entry) := xs.mergeSort le

def Ordered (xs : List Entry) :=
  xs.Pairwise (fun x y => x.base < y.base ∨ (x.base = y.base ∧ x.quote < y.quote))

def start (old : List Entry) := (old.map clear).foldr insert []

def replace (xs : List Entry) (e : Entry) : Entry :=
  {e with scale := e.scale <|> (read (key e) xs).bind Entry.scale}

def write (xs : List Entry) (e : Entry) :=
  if e.price.isNone then erase (key e) xs else insert (replace xs e) xs

def update (old xs : List Entry) := sort (xs.foldl write (start old))
def create (fixOrder : Bool) (xs : List Entry) :=
  if fixOrder then sort (xs.foldr insert []) else xs

variable {old xs ys : List Entry} {existsRow : Bool} {e a : Entry} {k : Key}

theorem test_iff : test existsRow xs = true ↔ Distinct xs ∧ ∀ e ∈ xs, Pair existsRow e := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Distinct,List.all_eq_true,Pair]
  refine and_congr_right fun _ => ?_
  apply forall_congr'; intro e
  apply forall_congr'; intro _
  cases h : e.price <;> simp [and_assoc]

theorem test_distinct (g : test existsRow xs = true) : Distinct xs := (test_iff.mp g).1

theorem reserve_bound (count : Nat) : 1 ≤ reserve count ∧ reserve count ≤ 2 := by
  unfold reserve; split <;> decide

theorem distinct_cons : Distinct (e::xs) ↔ key e ∉ keys xs ∧ Distinct xs :=
  List.nodup_cons

theorem present (mem : e ∈ xs) : key e ∈ keys xs := List.mem_map_of_mem mem

theorem read_none : read k xs = none ↔ k ∉ keys xs := by
  simp [read,List.find?_eq_none,keys]

theorem read_member (ok : Distinct xs) (mem : e ∈ xs) : read (key e) xs = some e := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := distinct_cons.mp ok
    rcases List.mem_cons.mp mem with rfl|later
    · simp [read]
    have ne : key a ≠ key e := by intro h; rw [h] at fresh; exact fresh (present later)
    simpa [read,ne] using ih rest later

theorem read_iff (ok : Distinct xs) : read k xs = some e ↔ e ∈ xs ∧ key e = k := by
  refine ⟨fun h => ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp (List.find?_some (p := fun a => key a == k) h)⟩,?_⟩
  rintro ⟨mem,rfl⟩; exact read_member ok mem

theorem filter (p : Entry → Bool) (ok : Distinct xs) : Distinct (xs.filter p) :=
  List.Nodup.sublist (List.Sublist.map key List.filter_sublist) ok

theorem sort_perm (xs : List Entry) : (sort xs).Perm xs := List.mergeSort_perm _ _

theorem sort_distinct (ok : Distinct xs) : Distinct (sort xs) :=
  ((sort_perm xs).map key).nodup_iff.mpr ok

theorem read_sort (ok : Distinct xs) (k : Key) : read k (sort xs) = read k xs := by
  apply Option.eq_of_eq_some
  intro e
  rw [read_iff (sort_distinct ok),read_iff ok,(sort_perm xs).mem_iff]

theorem sort_order (ok : Distinct xs) : Ordered (sort xs) := by
  have trans (a b c : Entry) (ab : le a b = true) (bc : le b c = true) : le a c = true := by
    simp only [le,decide_eq_true_eq] at *; omega
  have total (a b : Entry) : (le a b || le b a) = true := by
    simp only [Bool.or_eq_true,le,decide_eq_true_eq]; omega
  have nd : (sort xs).Pairwise (fun x y => key x ≠ key y) :=
    List.pairwise_map.mp (sort_distinct ok)
  apply (List.sorted_mergeSort trans total xs).imp₂ _ nd
  intro x y lt ne
  simp only [le,decide_eq_true_eq,key,ne_eq,Prod.mk.injEq] at lt ne
  omega

theorem erase_key : k ∈ keys (erase (key e) xs) ↔ k ∈ keys xs ∧ k ≠ key e := by
  simp only [keys,List.mem_map,erase,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨_,⟨mem,ne⟩,rfl⟩; exact ⟨⟨_,mem,rfl⟩,ne⟩
  rintro ⟨⟨_,mem,rfl⟩,ne⟩
  exact ⟨_,⟨mem,ne⟩,rfl⟩

theorem insert_distinct (e : Entry) (ok : Distinct xs) : Distinct (insert e xs) := by
  rw [insert,distinct_cons]
  exact ⟨by simp [erase_key],filter _ ok⟩

theorem assembled (xs : List Entry) : Distinct (xs.foldr insert []) := by
  induction xs with
  | nil => simp [Distinct,keys]
  | cons e xs ih => exact insert_distinct e ih

theorem identity (ok : Distinct xs) : xs.foldr insert [] = xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨fresh,rest⟩ := distinct_cons.mp ok
    simp only [List.foldr_cons,insert,ih rest,erase,List.cons.injEq,true_and]
    apply List.filter_eq_self.mpr
    intro a mem
    exact bne_iff_ne.mpr (fun eq => fresh (List.mem_map.mpr ⟨a,mem,eq⟩))

theorem reset_keys (xs : List Entry) : keys (xs.map clear) = keys xs := by
  simp [keys,Function.comp_def,key,clear]

theorem start_eq (ok : Distinct old) : start old = old.map clear :=
  identity (by rwa [Distinct,reset_keys])

theorem start_count (ok : Distinct old) : (start old).length = old.length := by
  rw [start_eq ok,List.length_map]

theorem create_distinct (g : test false xs = true) (fix : Bool) :
    Distinct (create fix xs) := by
  cases fix
  · exact test_distinct g
  exact sort_distinct (assembled _)

theorem create_perm (g : test false xs = true) (fix : Bool) : (create fix xs).Perm xs := by
  cases fix
  · exact .refl _
  simp only [create,identity (test_distinct g),if_true]
  exact sort_perm xs

theorem create_count (g : test false xs = true) (fix : Bool) : (create fix xs).length = xs.length :=
  (create_perm g fix).length_eq

theorem create_order (xs : List Entry) : Ordered (create true xs) := sort_order (assembled _)

theorem write_distinct (ok : Distinct xs) (e : Entry) : Distinct (write xs e) := by
  unfold write
  split
  · exact filter _ ok
  exact insert_distinct _ ok

theorem written (ok : Distinct old) (xs : List Entry) : Distinct (xs.foldl write old) := by
  induction xs generalizing old with
  | nil => exact ok
  | cons a xs ih => exact ih (write_distinct ok a)

theorem update_distinct (old xs : List Entry) : Distinct (update old xs) :=
  sort_distinct (written (assembled _) _)

theorem update_order (old xs : List Entry) : Ordered (update old xs) :=
  sort_order (written (assembled _) _)

theorem create_read (g : test false xs = true) (fix : Bool) (k : Key) :
    read k (create fix xs) = read k xs := by
  apply Option.eq_of_eq_some
  intro a
  rw [read_iff (create_distinct g fix),read_iff (test_distinct g),(create_perm g fix).mem_iff]

theorem start_read (ok : Distinct old) (k : Key) :
    read k (start old) = (read k old).map clear := by
  rw [start_eq ok,read,List.find?_map]; rfl

theorem read_away (ok : Distinct old) (ne : key e ≠ k) :
    read k (write old e) = read k old := by
  apply Option.eq_of_eq_some
  intro a
  rw [read_iff (write_distinct ok e),read_iff ok]
  by_cases eq : key a = k
  · have diff : a ≠ replace old e := by
      intro h; rw [h] at eq; exact ne eq
    unfold write; split <;> simp [eq,erase,insert,diff,show key (replace old e) = key e from rfl,Ne.symm ne]
  simp [eq]

theorem read_same (ok : Distinct old) (e : Entry) :
    read (key e) (write old e) = if e.price.isNone then none else some (replace old e) := by
  unfold write; split
  · simp [read_none,erase_key]
  exact read_member (insert_distinct _ ok) List.mem_cons_self

theorem read_state_away (ok : Distinct old) (abs : k ∉ keys xs) :
    read k (xs.foldl write old) = read k old := by
  induction xs generalizing old with
  | nil => rfl
  | cons a xs ih =>
    have na : key a ≠ k := by intro h; rw [←h] at abs; exact abs (present List.mem_cons_self)
    have nx : k ∉ keys xs := fun h => abs (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons,ih (write_distinct ok a) nx,read_away ok na]

theorem read_state_hit (ok : Distinct old) (nd : Distinct xs) (mem : e ∈ xs) :
    read (key e) (xs.foldl write old) =
      if e.price.isNone then none else some (replace old e) := by
  induction xs generalizing old with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := distinct_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|later
    · rw [List.foldl_cons,read_state_away (write_distinct ok e) fresh,read_same ok]
    have ne : key a ≠ key e := by intro h; rw [h] at fresh; exact fresh (present later)
    rw [List.foldl_cons,ih (write_distinct ok a) rest later]
    simp only [replace,read_away ok ne]

theorem start_distinct (old : List Entry) : Distinct (start old) := assembled _

theorem updated (ok : Distinct old) (g : test true xs = true) (mem : e ∈ xs) :
    read (key e) (update old xs) = if e.price.isNone then none else some e := by
  rw [update,read_sort (written (start_distinct _) _),read_state_hit (start_distinct _) (test_distinct g) mem]
  unfold replace; rw [start_read ok]
  have scale : (e.scale <|> ((read (key e) old).map clear).bind Entry.scale) = e.scale := by
    cases read (key e) old <;> cases e.scale <;> rfl
  rw [scale]

theorem omitted (ok : Distinct old) (abs : k ∉ keys xs) :
    read k (update old xs) = (read k old).map clear := by
  rw [update,read_sort (written (start_distinct _) _),read_state_away (start_distinct _) abs,start_read ok]


theorem put_distinct (ks : List Key) : (ks.foldr put []).Nodup := by
  induction ks with
  | nil => simp
  | cons a ks ih =>
    rw [List.foldr_cons,put]
    split
    · exact ih
    exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem put_mem (ks : List Key) : k ∈ ks.foldr put [] ↔ k ∈ ks := by
  induction ks generalizing k with
  | nil => rfl
  | cons a ks ih =>
    rw [List.foldr_cons,put,List.mem_cons]
    split
    · rename_i h
      rw [ih]
      exact ⟨Or.inr,fun t => t.elim (fun eq => eq.symm ▸ (ih (k := a)).mp h) id⟩
    rw [List.mem_cons,ih]

def Unique (p : Plan) := p.pairs.Nodup ∧ p.missing.Nodup

theorem seed_unique (xs : List Entry) : Unique (seed xs) :=
  ⟨put_distinct _,put_distinct _⟩

variable {p : Plan}

theorem visit_unique (ok : Unique p) (e : Entry) : Unique (visit p e) := by
  unfold visit; split
  · exact ok
  split
  · exact ⟨ok.1,List.Nodup.erase _ ok.2⟩
  exact ⟨List.nodup_cons.mpr ⟨by assumption,ok.1⟩,ok.2⟩

theorem fold_unique (old : List Entry) (ok : Unique p) : Unique (old.foldl visit p) := by
  induction old generalizing p with
  | nil => exact ok
  | cons a old ih => exact ih (visit_unique ok a)

theorem plan_unique (old xs : List Entry) : Unique (plan old xs) :=
  fold_unique old (seed_unique xs)

theorem visit_away (p : Plan) (ne : k ≠ key e) :
    (k ∈ (visit p e).pairs ↔ k ∈ p.pairs) ∧
    (k ∈ (visit p e).missing ↔ k ∈ p.missing) := by
  unfold visit; split
  · simp
  split <;> simp [ne,List.mem_erase_of_ne ne]

theorem plan_away (p : Plan) (abs : k ∉ keys old) :
    (k ∈ (old.foldl visit p).pairs ↔ k ∈ p.pairs) ∧
    (k ∈ (old.foldl visit p).missing ↔ k ∈ p.missing) := by
  induction old generalizing p with
  | nil => simp
  | cons a old ih =>
    have na : k ≠ key a := by intro h; rw [h] at abs; exact abs (present List.mem_cons_self)
    have nx : k ∉ keys old := fun h => abs (List.mem_cons_of_mem _ h)
    obtain ⟨one,two⟩ := ih (visit p a) nx
    exact ⟨one.trans (visit_away p na).1,two.trans (visit_away p na).2⟩

theorem visit_hit (ok : Unique p) (e : Entry) :
    (key e ∈ (visit p e).pairs ↔ key e ∈ p.pairs ∨ key e ∉ p.missing) ∧
    (key e ∈ (visit p e).missing ↔ key e ∈ p.pairs ∧ key e ∈ p.missing) := by
  by_cases add : key e ∈ p.pairs
  · simp [visit,add]
  by_cases del : key e ∈ p.missing <;> simp [visit,add,del,ok.2.not_mem_erase]

theorem plan_hit (ok : Unique p) (nd : Distinct old) (h : k ∈ keys old) :
    (k ∈ (old.foldl visit p).pairs ↔ k ∈ p.pairs ∨ k ∉ p.missing) ∧
    (k ∈ (old.foldl visit p).missing ↔ k ∈ p.pairs ∧ k ∈ p.missing) := by
  induction old generalizing p with
  | nil => contradiction
  | cons a old ih =>
    obtain ⟨fresh,rest⟩ := distinct_cons.mp nd
    rcases List.mem_cons.mp h with rfl|later
    · obtain ⟨one,two⟩ := plan_away (visit p a) fresh
      exact ⟨one.trans (visit_hit ok a).1,two.trans (visit_hit ok a).2⟩
    have ne : k ≠ key a := by intro eq; rw [←eq] at fresh; exact fresh later
    obtain ⟨one,two⟩ := visit_away p ne
    rw [List.foldl_cons]
    simpa only [one,two] using ih (visit_unique ok a) rest later


theorem same_pair (ok : Distinct xs) (ma : a ∈ xs) (me : e ∈ xs) (eq : key a = key e) :
    a = e := by
  apply Option.some.inj
  rw [←read_member ok ma,eq,read_member ok me]

theorem seed_away (h : k ∉ keys xs) :
    k ∉ (seed xs).pairs ∧ k ∉ (seed xs).missing := by
  simp only [seed,put_mem,priced,deleted,keys,List.mem_map,List.mem_filter]
  exact ⟨fun ⟨a,⟨m,_⟩,eq⟩ => h (List.mem_map.mpr ⟨a,m,eq⟩),
    fun ⟨a,⟨m,_⟩,eq⟩ => h (List.mem_map.mpr ⟨a,m,eq⟩)⟩

theorem seed_hit (nd : Distinct xs) (h : e ∈ xs) :
    (key e ∈ (seed xs).pairs ↔ e.price ≠ none) ∧
    (key e ∈ (seed xs).missing ↔ e.price = none) := by
  simp only [seed,put_mem,priced,deleted,keys,List.mem_map,List.mem_filter,
    Option.isNone_iff_eq_none,Option.isSome_iff_ne_none]
  constructor
  · refine ⟨?_,fun t => ⟨e,⟨h,t⟩,rfl⟩⟩
    rintro ⟨a,⟨m,t⟩,eq⟩; rwa [←same_pair nd m h eq]
  refine ⟨?_,fun t => ⟨e,⟨h,t⟩,rfl⟩⟩
  rintro ⟨a,⟨m,t⟩,eq⟩; rwa [←same_pair nd m h eq]

theorem seed_disjoint (nd : Distinct xs) (k : Key) :
    ¬ (k ∈ (seed xs).pairs ∧ k ∈ (seed xs).missing) := by
  by_cases h : k ∈ keys xs
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨one,two⟩ := seed_hit nd mem
    simp [one,two]
  exact fun c => (seed_away h).1 c.1

theorem missing_iff (ok : Distinct old) (nd : Distinct xs) (k : Key) :
    k ∈ (plan old xs).missing ↔ k ∈ keys (deleted xs) ∧ k ∉ keys old := by
  by_cases h : k ∈ keys old
  · rw [plan,(plan_hit (seed_unique _) ok h).2]
    simp [h,seed_disjoint nd]
  rw [plan,(plan_away _ h).2]
  simp [seed,put_mem,h]

theorem plan_eq (ok : Distinct old) (g : test true xs = true) (k : Key) :
    k ∈ keys (update old xs) ↔ k ∈ (plan old xs).pairs := by
  rw [←Decidable.not_iff_not,←read_none]
  by_cases h : k ∈ keys xs
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨one,two⟩ := seed_hit (test_distinct g) mem
    rw [updated ok g mem,plan]
    by_cases prev : key e ∈ keys old
    · rw [(plan_hit (seed_unique _) ok prev).1,one,two]
      cases e.price <;> simp
    rw [(plan_away _ prev).1,one]
    cases e.price <;> simp
  obtain ⟨one,two⟩ := seed_away h
  rw [omitted ok h]
  change (clear <$> read k old) = none ↔ _
  rw [Option.map_eq_none,read_none,plan]
  by_cases prev : k ∈ keys old
  · rw [(plan_hit (seed_unique _) ok prev).1]
    simp [prev,two]
  rw [(plan_away _ prev).1]
  simp [prev,one]


theorem same_perm {α : Type} [DecidableEq α] {ls rs : List α} (ld : ls.Nodup) (rd : rs.Nodup)
    (membership : ∀ x, x ∈ ls ↔ x ∈ rs) : ls.Perm rs := by
  induction ls generalizing rs with
  | nil =>
    cases rs with
    | nil => exact .nil
    | cons a rs => exact False.elim (by simpa using membership a)
  | cons a ls ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ld
    rw [List.cons_perm_iff_perm_erase]
    refine ⟨(membership a).mp List.mem_cons_self,ih rest (List.Nodup.erase a rd) ?_⟩
    intro x
    rw [rd.mem_erase_iff,←membership,List.mem_cons]
    by_cases h : x = a
    · simp [h,fresh]
    simp [h]

theorem update_perm (ok : Distinct old) (g : test true xs = true) :
    (keys (update old xs)).Perm (plan old xs).pairs :=
  same_perm (update_distinct _ _) (plan_unique _ _).1 (plan_eq ok g)

theorem update_count (ok : Distinct old) (g : test true xs = true) :
    (update old xs).length = (plan old xs).count := by
  simpa [keys,Plan.count] using (update_perm ok g).length_eq

theorem create_priced (g : test false xs = true) (mem : e ∈ xs) : e.price ≠ none := by
  intro h
  have absurd := ((test_iff.mp g).2 e mem).2.2 h
  contradiction

theorem only_priced (g : test false xs = true) : priced xs = xs ∧ deleted xs = [] := by
  constructor
  · exact List.filter_eq_self.mpr (fun _ h => Option.isSome_iff_ne_none.mpr (create_priced g h))
  exact List.filter_eq_nil_iff.mpr
    (fun _ h a => create_priced g h (Option.isNone_iff_eq_none.mp a))

theorem create_plan_perm (g : test false xs = true) :
    (keys xs).Perm (plan [] xs).pairs := by
  apply same_perm (test_distinct g) (plan_unique _ _).1
  intro k
  simp [plan,seed,put_mem,(only_priced g).1]

theorem create_plan (g : test false xs = true) : (plan [] xs).count = xs.length := by
  simpa [keys,Plan.count] using (create_plan_perm g).length_eq.symm

theorem create_no_missing (g : test false xs = true) : (plan [] xs).missing = [] := by
  simp [plan,seed,(only_priced g).2,keys]


theorem miss_iff (ok : Distinct old) (nd : Distinct xs) :
    (plan old xs).miss = false ↔ ∀ e ∈ xs, e.price = none → key e ∈ keys old := by
  have hnot (b : Bool) : ((!b) = false) ↔ b = true := by cases b <;> decide
  simp only [Plan.miss,hnot,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,
    missing_iff ok nd,not_and,Decidable.not_not]
  constructor
  · exact fun h e mem noPrice => h (key e)
      (present (List.mem_filter.mpr ⟨mem,Option.isNone_iff_eq_none.mpr noPrice⟩))
  intro h k mem
  obtain ⟨a,hf,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ma,noPrice⟩ := List.mem_filter.mp hf
  exact h a ma (Option.isNone_iff_eq_none.mp noPrice)

theorem update_mem (ok : Distinct old) (g : test true xs = true) :
    e ∈ update old xs ↔ (e ∈ xs ∧ e.price ≠ none) ∨
      (∃ a ∈ old, key a ∉ keys xs ∧ clear a = e) := by
  constructor
  · intro h
    have rd := read_member (update_distinct _ _) h
    by_cases hit : key e ∈ keys xs
    · obtain ⟨a,mem,eq⟩ := List.mem_map.mp hit
      rw [←eq,updated ok g mem] at rd
      split at rd
      · contradiction
      rename_i ne
      cases Option.some.inj rd
      exact Or.inl ⟨mem,fun noPrice => ne (Option.isNone_iff_eq_none.mpr noPrice)⟩
    rw [omitted ok hit] at rd
    cases hr : read (key e) old with
    | none => rw [hr] at rd; contradiction
    | some a =>
      obtain ⟨mem,eq⟩ := (read_iff ok).mp hr
      rw [hr] at rd
      exact Or.inr ⟨a,mem,eq.symm ▸ hit,Option.some.inj rd⟩
  rintro (⟨mem,priced⟩|⟨a,mem,abs,rfl⟩)
  · have rd : read (key e) (update old xs) = some e := by
      simp [updated ok g mem,priced]
    exact ((read_iff (update_distinct _ _)).mp rd).1
  have rd : read (key a) (update old xs) = some (clear a) := by
    rw [omitted ok abs,read_member ok mem]; rfl
  exact ((read_iff (update_distinct _ _)).mp rd).1

def Valid (e : Entry) :=
  e.base ≠ e.quote ∧ e.scale.getD 0 ≤ 20 ∧ (e.price = none → e.scale = none)

theorem create_valid (g : test false xs = true) (fix : Bool) : ∀ e ∈ create fix xs, Valid e := by
  intro e h
  have mem := (create_perm g fix).mem_iff.mp h
  obtain ⟨ne,bound,_⟩ := (test_iff.mp g).2 e mem
  exact ⟨ne,bound,fun noPrice => (create_priced g mem noPrice).elim⟩

theorem update_valid (ok : Distinct old) (valid : ∀ e ∈ old, Valid e) (g : test true xs = true) :
    ∀ e ∈ update old xs, Valid e := by
  intro e h
  rcases (update_mem ok g).mp h with ⟨mem,priced⟩|⟨a,mem,_,rfl⟩
  · obtain ⟨ne,bound,_⟩ := (test_iff.mp g).2 e mem
    exact ⟨ne,bound,fun noPrice => (priced noPrice).elim⟩
  exact ⟨(valid a mem).1,by simp [clear],fun _ => rfl⟩


theorem distinct_nodup (ok : Distinct xs) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨fresh,rest⟩ := distinct_cons.mp ok
    exact List.nodup_cons.mpr ⟨fun h => fresh (present h),ih rest⟩

theorem canonical (ox : Ordered xs) (oy : Ordered ys) (perm : xs.Perm ys) : xs = ys := by
  apply List.Perm.eq_of_sorted _ ox oy perm
  intro a b _ _ ab ba
  omega

theorem test_perm (g : test existsRow xs = true) (p : xs.Perm ys) :
    test existsRow ys = true := by
  obtain ⟨nd,all⟩ := test_iff.mp g
  exact test_iff.mpr ⟨(p.map key).nodup_iff.mp nd,fun e mem => all e (p.mem_iff.mpr mem)⟩

theorem create_invariant (g : test false xs = true) (p : xs.Perm ys) :
    create true xs = create true ys := by
  apply canonical (create_order _) (create_order _)
  exact ((create_perm g true).trans p).trans (create_perm (test_perm g p) true).symm

theorem update_invariant {prior : List Entry} (ok : Distinct old) (g : test true xs = true)
    (q : old.Perm prior) (p : xs.Perm ys) : update old xs = update prior ys := by
  apply canonical (update_order _ _) (update_order _ _)
  apply same_perm (distinct_nodup (update_distinct _ _)) (distinct_nodup (update_distinct _ _))
  intro e
  have priorOk : Distinct prior := (q.map key).nodup_iff.mp ok
  rw [update_mem ok g,update_mem priorOk (test_perm g p)]
  simp only [p.mem_iff,q.mem_iff,keys,(p.map key).mem_iff]

theorem plan_invariant {prior : List Entry} (ok : Distinct old) (g : test true xs = true)
    (q : old.Perm prior) (p : xs.Perm ys) :
    (plan old xs).count = (plan prior ys).count ∧ (plan old xs).miss = (plan prior ys).miss := by
  have priorOk : Distinct prior := (q.map key).nodup_iff.mp ok
  have valid := test_perm g p
  constructor
  · rw [←update_count ok g,←update_count priorOk valid,update_invariant ok g q p]
  have equiv : (plan old xs).miss = false ↔ (plan prior ys).miss = false := by
    rw [miss_iff ok (test_distinct g),miss_iff priorOk (test_distinct valid)]
    simp only [p.mem_iff,keys,(q.map key).mem_iff]
  simpa using equiv


/- The source first scans the transaction from left to right. This version
   keeps both sets at each step and exits at the first malformed entry. -/

def step (existsRow : Bool) (p : Plan) (e : Entry) : Option Plan :=
  if e.base = e.quote then none
  else if key e ∈ p.pairs ∨ key e ∈ p.missing then none
  else if e.scale.getD 0 > 20 then none
  else if e.price.isSome then some {p with pairs := key e :: p.pairs}
  else if existsRow then some {p with missing := key e :: p.missing}
  else none

def collect (existsRow : Bool) (p : Plan) : List Entry → Option Plan
  | [] => some p
  | e::es => (step existsRow p e).bind (fun next => collect existsRow next es)

def Fresh (p : Plan) (e : Entry) := key e ∉ p.pairs ∧ key e ∉ p.missing

def advance (p : Plan) (e : Entry) : Plan :=
  if e.price.isSome then {p with pairs := key e :: p.pairs}
  else {p with missing := key e :: p.missing}

variable {q : Plan}

theorem step_iff : step existsRow p e = some q ↔
    Pair existsRow e ∧ Fresh p e ∧ q = advance p e := by
  cases existsRow <;> cases h : e.price <;>
    simp [step,Pair,Fresh,advance,h,not_or,eq_comm (a := q),and_assoc,and_comm,and_left_comm]

theorem collect_cons : collect existsRow p (e::xs) = some q ↔
    Pair existsRow e ∧ Fresh p e ∧ collect existsRow (advance p e) xs = some q := by
  simp [collect,Option.bind_eq_some,step_iff,and_assoc]

theorem advance_fresh : Fresh (advance p e) a ↔ key a ≠ key e ∧ Fresh p a := by
  cases h : e.price <;> simp [advance,Fresh,h,and_assoc,and_comm,and_left_comm]

theorem advance_tail :
    (∀ a ∈ xs, Fresh (advance p e) a) ↔ (key e ∉ keys xs ∧ ∀ a ∈ xs, Fresh p a) := by
  constructor
  · intro h
    constructor
    · intro seen
      obtain ⟨a,mem,hit⟩ := List.mem_map.mp seen
      exact (advance_fresh.mp (h a mem)).1 hit
    exact fun a mem => (advance_fresh.mp (h a mem)).2
  rintro ⟨free,later⟩ a mem
  exact advance_fresh.mpr ⟨fun eq => free (List.mem_map.mpr ⟨a,mem,eq⟩),later a mem⟩

theorem collect_iff : (∃ q, collect existsRow p xs = some q) ↔
    test existsRow xs = true ∧ ∀ a ∈ xs, Fresh p a := by
  induction xs generalizing p with
  | nil => simp [collect,test,keys]
  | cons e xs ih =>
    simp only [collect_cons,exists_and_left,ih,advance_tail,test_iff,distinct_cons,
      List.forall_mem_cons]
    exact ⟨fun ⟨a,b,⟨c,d⟩,f,u⟩ => ⟨⟨⟨f,c⟩,a,d⟩,b,u⟩,
      fun ⟨⟨⟨f,c⟩,a,d⟩,b,u⟩ => ⟨a,b,⟨c,d⟩,f,u⟩⟩

theorem accepted_iff : (∃ q, collect existsRow ⟨[],[]⟩ xs = some q) ↔
    test existsRow xs = true := by
  simp [collect_iff,Fresh]


theorem collected (run : collect existsRow p xs = some q) :
    q.pairs.Perm (keys (priced xs) ++ p.pairs) ∧
    q.missing.Perm (keys (deleted xs) ++ p.missing) := by
  induction xs generalizing p with
  | nil =>
    simp [collect] at run
    rw [run]; exact ⟨.refl _,.refl _⟩
  | cons e xs ih =>
    obtain ⟨one,two⟩ := ih (collect_cons.mp run).2.2
    cases h : e.price with
    | none =>
      simp [advance,h,keys,priced,deleted] at one two ⊢
      exact ⟨one,two.trans List.perm_middle⟩
    | some value =>
      simp [advance,h,keys,priced,deleted] at one two ⊢
      exact ⟨one.trans List.perm_middle,two⟩

theorem put_eq {ks : List Key} (nd : ks.Nodup) : ks.foldr put [] = ks := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    obtain ⟨abs,rest⟩ := List.nodup_cons.mp nd
    rw [List.foldr_cons,ih rest,put,if_neg abs]

def Equivalent (p q : Plan) := p.pairs.Perm q.pairs ∧ p.missing.Perm q.missing

theorem seed_equivalent (run : collect existsRow ⟨[],[]⟩ xs = some q) :
    Equivalent q (seed xs) := by
  have nd := test_distinct (accepted_iff.mp ⟨q,run⟩)
  have np : Distinct (priced xs) := filter _ nd
  have nm : Distinct (deleted xs) := filter _ nd
  simpa only [Equivalent,seed,put_eq np,put_eq nm,List.append_nil] using collected run

theorem erase_decidable (k : Key) (ks : List Key) :
    ks.erase k = @List.erase Key instBEqOfDecidableEq ks k := by
  rw [List.erase_eq_eraseP,@List.erase_eq_eraseP Key instBEqOfDecidableEq]
  apply congrArg (fun f => ks.eraseP f)
  funext a
  rw [Bool.eq_iff_iff,beq_iff_eq,@beq_iff_eq Key instBEqOfDecidableEq]

theorem visit_equivalent (eq : Equivalent p q) (e : Entry) :
    Equivalent (visit p e) (visit q e) := by
  unfold visit
  simp only [eq.1.mem_iff,eq.2.mem_iff]; split
  · exact eq
  split
  · refine ⟨eq.1,?_⟩
    simp only [erase_decidable]
    exact eq.2.erase (key e)
  exact ⟨eq.1.cons _,eq.2⟩

theorem visits_equivalent (eq : Equivalent p q) (old : List Entry) :
    Equivalent (old.foldl visit p) (old.foldl visit q) := by
  induction old generalizing p q with
  | nil => exact eq
  | cons e old ih => exact ih (visit_equivalent eq e)

theorem collected_plan (run : collect existsRow ⟨[],[]⟩ xs = some q) (old : List Entry) :
    Equivalent (old.foldl visit q) (plan old xs) :=
  visits_equivalent (seed_equivalent run) old

theorem observations_equal (eq : Equivalent p q) : p.count = q.count ∧ p.miss = q.miss := by
  refine ⟨eq.1.length_eq,?_⟩
  have empty : p.missing.isEmpty = q.missing.isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,List.isEmpty_iff,← List.length_eq_zero_iff,← List.length_eq_zero_iff,eq.2.length_eq]
  simp [Plan.miss,empty]


/- The first unequal byte determines the order in BaseUInt. -/

abbrev Bytes := List (Fin 256)

def unsigned (acc : Nat) : Bytes → Nat
  | [] => acc
  | b::bs => unsigned (256 * acc + b.val) bs

def before : Bytes → Bytes → Prop
  | x::xs,y::ys => x.val < y.val ∨ (x = y ∧ before xs ys)
  | _,_ => False

variable {bs cs : Bytes} {u v : Nat}

theorem bytes_bound (bs : Bytes) (h : u < v) : unsigned u bs < v * 256^bs.length := by
  induction bs generalizing u v with
  | nil => simpa [unsigned] using h
  | cons x xs ih =>
    rw [unsigned,List.length_cons,Nat.pow_succ',←Nat.mul_assoc]
    apply ih
    omega

theorem currency_bound (len : bs.length = 20) : unsigned 0 bs < 2^160 := by
  have bound := bytes_bound bs (u := 0) (v := 1) (by decide)
  rw [len] at bound
  exact bound

theorem bytes_equal (len : bs.length = cs.length) :
    unsigned u bs = unsigned v cs ↔ u = v ∧ bs = cs := by
  induction bs generalizing cs u v with
  | nil => cases cs <;> simp_all [unsigned]
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons y ys =>
      rw [unsigned,unsigned,ih (Nat.succ.inj len),List.cons.injEq,Fin.ext_iff]
      by_cases h : u = v
      · subst v; simp
      rcases Nat.lt_or_gt_of_ne h with lt|gt <;> omega

theorem bytes_order (len : bs.length = cs.length) :
    unsigned u bs < unsigned v cs ↔ u < v ∨ (u = v ∧ before bs cs) := by
  induction bs generalizing cs u v with
  | nil => cases cs <;> simp_all [unsigned,before]
  | cons x xs ih =>
    cases cs with
    | nil => contradiction
    | cons y ys =>
      rw [unsigned,unsigned,ih (Nat.succ.inj len),before,Fin.ext_iff]
      by_cases h : u = v
      · subst v; simp
      rcases Nat.lt_or_gt_of_ne h with lt|gt <;> omega

theorem currency_order {b c d f : Bytes}
    (lb : b.length = 20) (lc : c.length = 20) (ld : d.length = 20) (lf : f.length = 20) :
    (unsigned 0 b < unsigned 0 d ∨
      (unsigned 0 b = unsigned 0 d ∧ unsigned 0 c < unsigned 0 f)) ↔
    (before b d ∨ (b = d ∧ before c f)) := by
  simp [bytes_order (lb.trans ld.symm),bytes_equal (lb.trans ld.symm),bytes_order (lc.trans lf.symm)]


/- Projection with a removed pair, a stale pair, a replacement without
   scale and an insertion at a new key. All amounts are synthetic. -/

def original : List Entry :=
  [⟨5,6,some 11,some 2⟩,⟨1,2,some 13,some 1⟩,⟨3,4,some 17,some 3⟩]

def incoming : List Entry :=
  [⟨3,4,none,none⟩,⟨5,6,some 19,none⟩,⟨1,3,some 23,some 4⟩]

theorem example_update :
    test true incoming = true ∧ (plan original incoming).miss = false ∧
    (plan original incoming).count = 3 ∧ update original incoming =
      [⟨1,2,none,none⟩,⟨1,3,some 23,some 4⟩,⟨5,6,some 19,none⟩] := by
  refine ⟨by decide,by decide,by decide,?_⟩
  apply canonical (update_order _ _) (by simp [Ordered])
  apply (sort_perm _).trans
  exact List.perm_middle (α := Entry) (l₁ := [⟨1,3,some 23,some 4⟩,⟨5,6,some 19,none⟩]) (l₂ := [])

theorem example_create :
    test false original = true ∧ create false original = original ∧ create true original =
      [⟨1,2,some 13,some 1⟩,⟨3,4,some 17,some 3⟩,⟨5,6,some 11,some 2⟩] := by
  refine ⟨by decide,rfl,?_⟩
  apply canonical (create_order _) (by simp [Ordered])
  apply (create_perm (xs := original) (by decide) true).trans
  exact (List.perm_middle (α := Entry) (l₁ := [⟨1,2,some 13,some 1⟩,⟨3,4,some 17,some 3⟩]) (l₂ := [])).symm

theorem example_missing :
    (plan original [⟨1,3,none,none⟩]).miss = true ∧ test false incoming = false := by
  decide

end XRPL.OracleSeries
