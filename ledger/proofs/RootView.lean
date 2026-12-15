import RootCodec
import Record

/-! A representation invariant between the abstract account projection and
    a second canonical SHAMap whose payloads are actual required-field bytes.
    Only the addresses referenced by this ledger are queried. -/
namespace XRPL.RootView
open SHAMap AccountJournal Pipeline Settlement RootCodec
open scoped Classical
noncomputable section

def read (t : Tree) (k : Key) : Option Row := (lookup k 0 t).bind decode

def touches (n : Nat) (r : Receipt) : Prop :=
  n = (packet r).src ∨ n = (packet r).dst

def watched (rs : List Receipt) (n : Nat) : Prop := ∃ r ∈ rs, touches n r

def compatible (h : Hash) (height : Nat) (rs : List Receipt) (x : Row) : Prop :=
  ∀ q ∈ rs, x.previousID = TxMap.txID h q → x.previousLedger = height

structure Mirror (e : Policy) (h : Hash) (height : Nat) (rs : List Receipt)
    (s : State) (t : Tree) : Prop where
  abstractOk : Mutation.canonical s.tree
  storedOk : Mutation.canonical t
  agree : ∀ n, watched rs n →
    readAt e s (e.key n) = (read t (e.key n)).map project
  name : ∀ n, watched rs n → ∀ x, read t (e.key n) = some x → x.address = n
  history : ∀ n, watched rs n → ∀ x, read t (e.key n) = some x → compatible h height rs x

variable {e : Policy} {h : Hash} {height : Nat} {rs qs : List Receipt}
  {s u : State} {t v : Tree} {k : Key} {n : Nat} {x : Row} {a : Account}

theorem read_iff : read t k = some x ↔ Valid x ∧ lookup k 0 t = some (RootCodec.encode x) := by
  unfold read
  cases lookup k 0 t with
  | none => simp
  | some data => simp only [Option.some_bind,decode_iff,Option.some.injEq]

theorem extract (m : Mirror e h height rs s t) (see : watched rs n)
    (old : readAt e s (e.key n) = some a) :
    ∃ x, read t (e.key n) = some x ∧ Valid x ∧ x.address = n ∧
      compatible h height rs x ∧ project x = a := by
  rw [m.agree n see] at old
  obtain ⟨r,hit,eq⟩ := Option.map_eq_some.mp old
  exact ⟨r,hit,(read_iff.mp hit).1,m.name n see r hit,m.history n see r hit,eq⟩

theorem names_unique (m : Mirror e h height rs s t) {b : Nat}
    (p : watched rs n) (q : watched rs b) (hit : read t (e.key n) = some x)
    (alias : e.key n = e.key b) : n = b := by
  have l := m.name _ p _ hit
  rw [alias] at hit
  exact l.symm.trans (m.name _ q _ hit)

theorem restrict (m : Mirror e h height rs s t) (sub : qs ⊆ rs) : Mirror e h height qs s t := by
  have enlarge (b : Nat) : watched qs b → watched rs b := by
    rintro ⟨r,mem,hit⟩
    exact ⟨r,sub mem,hit⟩
  exact ⟨m.abstractOk,m.storedOk,fun b hb => m.agree b (enlarge b hb),
    fun b hb => m.name b (enlarge b hb),
    fun b hb y hit q mem => m.history b (enlarge b hb) y hit q (sub mem)⟩

/-- Per-key alternatives. Writes must preserve the address, record the current
    ledger, and decode to the exact projected post-state value. -/
def Local (e : Policy) (height : Nat) (s u : State) (t v : Tree) (k : Key) : Prop :=
  (lookup k 0 v = lookup k 0 t ∧ readAt e u k = readAt e s k) ∨
  ∃ old cur, read t k = some old ∧ Valid cur ∧ cur.address = old.address ∧
    cur.previousLedger = height ∧ lookup k 0 v = some (RootCodec.encode cur) ∧
    readAt e u k = some (project cur)

theorem preserve (m : Mirror e h height rs s t) (cu : Mutation.canonical u.tree)
    (cv : Mutation.canonical v) (step : ∀ key, Local e height s u t v key) :
    Mirror e h height rs u v := by
  have each (b : Nat) (see : watched rs b) :
      readAt e u (e.key b) = (read v (e.key b)).map project ∧
      ∀ y, read v (e.key b) = some y → y.address = b ∧ compatible h height rs y := by
    rcases step (e.key b) with ⟨same,prior⟩|⟨old,cur,found,ok,name,seq,now,out⟩
    · have eq : read v (e.key b) = read t (e.key b) := by simp only [read,same]
      rw [eq,prior]
      exact ⟨m.agree b see,fun y hy => ⟨m.name b see y hy,m.history b see y hy⟩⟩
    · have now' := read_iff.mpr ⟨ok,now⟩
      rw [now',out]
      refine ⟨rfl,?_⟩
      intro y hy
      obtain rfl := Option.some.inj hy
      exact ⟨name.trans (m.name b see old found),fun _ _ _ => seq⟩
  exact ⟨cu,cv,fun b hb => (each b hb).1,fun b hb y hy => ((each b hb).2 y hy).1,
    fun b hb y hy => ((each b hb).2 y hy).2⟩

def check (h : Hash) (k : Key) (expected : Digest) (path : List Node) : Option Row :=
  (verifyProofPath h k expected path).bind decode

theorem opening (h : Hash) (t : Tree) (k : Key) :
    check h k (root h t) (walk h k 0 t).reverse = read t k := by
  rw [check,complete,read]

theorem check_binding {path : List Node}
    (got : check h k (root h t) path = some x) :
    Valid x ∧ (read t k = some x ∨
      ∃ a ∈ walk h k 0 t, ∃ b ∈ path, HashException h a b) := by
  obtain ⟨data,verified,decoded⟩ := Option.bind_eq_some.mp got
  obtain ⟨ok,rfl⟩ := decode_iff.mp decoded
  refine ⟨ok,?_⟩
  by_cases same : lookup k 0 t = some (RootCodec.encode x)
  · exact Or.inl (read_iff.mpr ⟨ok,same⟩)
  exact Or.inr (false_proof_reduction verified same)

theorem actual_proof (m : Mirror e h height rs s t) (see : watched rs n)
    (old : readAt e s (e.key n) = some a) :
    ∃ x, Valid x ∧ x.address = n ∧ project x = a ∧
      check h (e.key n) (root h t) (walk h (e.key n) 0 t).reverse = some x := by
  obtain ⟨y,got,ok,name,_,eq⟩ := extract m see old
  exact ⟨y,ok,name,eq,(opening ..).trans got⟩

theorem distinguish (same : root h t = root h v) (diff : read t k ≠ read v k) :
    ∃ a ∈ walk h k 0 t, ∃ b ∈ walk h k 0 v, HashException h a b := by
  apply binding_reduction same
  intro e
  exact diff (by simp only [read,e])

end
end XRPL.RootView
