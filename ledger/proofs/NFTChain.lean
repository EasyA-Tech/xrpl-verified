import NFTPage

/-! Consequences of local page checks along a supplied sequence of
    previous-page links. No ledger lookup consistency is built into a row. -/
namespace XRPL.NFTChain
open NFTLayout NFTPage
open InvariantCleanup (target typeOK)

structure Node where
  index : Word
  page : Page

def GoodNode (n : Node) := WellFormed false n.index n.page

def Known (xs : List Row) (n : Node) : Prop :=
  ∃ x ∈ xs, target x.2.1 = 80 ∧ typeOK x.2.1 = true ∧ erased x = false ∧
    keyAt x = n.index ∧ current x = n.page

def Backlinks : Option Word → List Node → Prop
  | _, [] => True
  | prev, a :: ns => a.page.prev = prev ∧ Backlinks (some a.index) ns

def Chain (prev : Option Word) (ns : List Node) : Prop :=
  Backlinks prev ns ∧ ∀ n ∈ ns, GoodNode n

def Separated (a b : Node) : Prop :=
  owner a.index = owner b.index ∧ slot a.index ≤ lower b.page ∧ slot a.index < slot b.index

def tokens (ns : List Node) := ns.flatMap fun n => ids n.page

def successor (base token : Word) (ns : List Node) :=
  ns.find? fun n => decide (locate base token < n.index)

def contains (base token : Word) (ns : List Node) :=
  (successor base token ns).any fun n => (ids n.page).contains token

variable {prev : Option Word} {ns : List Node} {a b n : Node}
  {k token : Word} {r : Activation.Rules} {xs : List Row}

theorem known_good (h : check r xs = true) (kn : Known xs n) : GoodNode n := by
  obtain ⟨x,mem,tag,types,live,ix,pg⟩ := kn
  unfold GoodNode
  rw [← ix,← pg]
  exact live_page h mem tag types live

/-- Untouched pages can instead carry a previously established local proof. -/
theorem from_check (h : check r xs = true) (links : Backlinks prev ns)
    (coverage : ∀ y ∈ ns, Known xs y ∨ GoodNode y) : Chain prev ns :=
  ⟨links, fun y m => (coverage y m).elim (known_good h) id⟩

theorem split (h : Chain prev (a :: ns)) :
    a.page.prev = prev ∧ GoodNode a ∧ Chain (some a.index) ns :=
  ⟨h.1.1,h.2 a (by simp),h.1.2,fun _ m => h.2 _ (List.mem_cons_of_mem _ m)⟩

theorem above (h : Chain (some k) ns) (m : n ∈ ns) :
    owner k = owner n.index ∧ slot k ≤ lower n.page ∧ slot k < slot n.index := by
  induction ns generalizing k with
  | nil => contradiction
  | cons a ns ih =>
    obtain ⟨link,good,tail⟩ := split h
    obtain ⟨same,lt⟩ := good.links.1 k link
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨same.symm,by simp [lower,link],lt⟩
    obtain ⟨next,low,high⟩ := ih tail mem
    exact ⟨same.symm.trans next,by omega,by omega⟩

theorem separated (h : Chain prev ns) : ns.Pairwise Separated := by
  induction ns generalizing prev with
  | nil => simp
  | cons a ns ih =>
    have tail := (split h).2.2
    exact List.pairwise_cons.mpr ⟨fun _ m => above tail m,ih tail⟩

theorem increasing (h : Chain prev ns) :
    (ns.map Node.index).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (separated h).imp fun s => order_iff.mpr (Or.inr ⟨s.1,s.2.2⟩)

theorem distinct_keys (h : Chain prev ns) : (ns.map Node.index).Nodup :=
  (increasing h).imp BitVec.ne_of_lt

theorem cross (goodA : GoodNode a) (goodB : GoodNode b) (gap : Separated a b)
    {u v : Word} (hu : u ∈ ids a.page) (hv : v ∈ ids b.page) :
    slot u < slot v := by
  have bound := (placed goodA hu).2
  have start := (placed goodB hv).1
  have := gap.2.1
  omega

theorem ordered (h : Chain prev ns) : (tokens ns).Pairwise Earlier := by
  rw [tokens,List.pairwise_flatMap]
  refine ⟨fun y m => ordered_ids (h.2 y m),?_⟩
  apply (separated h).imp_of_mem
  intro x y mx my gap u hu v hv
  exact Or.inl (cross (h.2 x mx) (h.2 y my) gap hu hv)

theorem distinct_tokens (h : Chain prev ns) : (tokens ns).Nodup :=
  distinct (ordered h)

theorem token_capacity (h : Chain prev ns) :
    ns.length ≤ (tokens ns).length ∧ (tokens ns).length ≤ 32 * ns.length := by
  induction ns generalizing prev with
  | nil => decide
  | cons a ns ih =>
    obtain ⟨_,good,tail⟩ := split h
    have first := good.size.1 rfl
    have lim := good.size.2
    have rec := ih tail
    unfold tokens ids at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    omega

/-- For a token actually in a page, a strict successor scan of the
    supplied keys returns that precise page. -/
theorem find_page (h : Chain prev ns) (mem : n ∈ ns)
    (same : owner k = owner n.index) (present : token ∈ ids n.page) :
    successor k token ns = some n := by
  induction ns generalizing prev with
  | nil => contradiction
  | cons a ns ih =>
    obtain ⟨_,good,tail⟩ := split h
    obtain ⟨own,low⟩ := locate_parts k token
    unfold successor
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · have hi := (placed good present).2
      have hit : locate k token < n.index :=
        order_iff.mpr (Or.inr ⟨own.trans same,by rw [low]; exact hi⟩)
      simp [hit]
    · obtain ⟨oa,bound,_⟩ := above tail m
      have lo := (placed (tail.2 n m) present).1
      have skip : ¬locate k token < a.index := by
        rw [order_iff]
        omega
      rw [decide_eq_false skip]
      exact ih tail m

theorem unique_page (h : Chain prev ns) (left : a ∈ ns) (right : b ∈ ns)
    (first : token ∈ ids a.page) (second : token ∈ ids b.page)
    (same : owner a.index = owner b.index) : a = b := by
  have x := find_page (k := a.index) h left rfl first
  have y := find_page (k := a.index) h right same second
  exact Option.some.inj (x.symm.trans y)

theorem find_iff (h : Chain prev ns) (same : ∀ y ∈ ns, owner k = owner y.index) :
    contains k token ns = true ↔ token ∈ tokens ns := by
  constructor
  · unfold contains
    cases hs : successor k token ns with
    | none => simp
    | some y =>
      intro hit
      have m : y ∈ ns := List.mem_of_find?_eq_some hs
      have mem : token ∈ ids y.page := List.contains_iff.mp hit
      exact List.mem_flatMap.mpr ⟨y,m,mem⟩
  · intro hit
    obtain ⟨y,m,present⟩ := List.mem_flatMap.mp hit
    unfold contains
    rw [find_page h m (same y m) present]
    exact List.contains_iff.mpr present

theorem owner_chain (h : Chain prev (a :: ns)) :
    ∀ y ∈ a :: ns, owner a.index = owner y.index := by
  intro y m
  rcases List.mem_cons.mp m with rfl|mem
  · rfl
  · exact (above (split h).2.2 mem).1

theorem search (h : Chain prev (a :: ns)) :
    contains a.index token (a :: ns) = true ↔ token ∈ tokens (a :: ns) :=
  find_iff h (owner_chain h)

/-- A single pass and the supplied predecessor chain are enough to lift
    local checks to global order and successful membership lookup. -/
theorem checked_directory (h : check r xs = true) (links : Backlinks none (a :: ns))
    (coverage : ∀ y ∈ a :: ns, Known xs y ∨ GoodNode y) :
    ((a :: ns).map Node.index).Nodup ∧ (tokens (a :: ns)).Pairwise Earlier ∧
    (tokens (a :: ns)).Nodup ∧
    (∀ t, contains a.index t (a :: ns) = true ↔ t ∈ tokens (a :: ns)) := by
  have chain := from_check h links coverage
  exact ⟨distinct_keys chain,ordered chain,distinct_tokens chain,fun _ => search chain⟩

end XRPL.NFTChain
