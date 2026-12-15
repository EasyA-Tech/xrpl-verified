import PathScan

/-! Exact shape of separated nonempty paths. No empty segments are
    accepted at either boundary or between two delimiters. -/
namespace XRPL.PathSplit
open PathField PathBits PathScan
open FlowInterface (Element)
variable {ps : Paths} {xs : List Symbol} {p : List Element} {bs tail : List Nat}

def Nonempty (ps : Paths) := ps ≠ [] ∧ ∀ p ∈ ps, p ≠ []
def ValidPaths (ps : Paths) := Nonempty ps ∧ ∀ p ∈ ps, ∀ e ∈ p, Legal e

theorem skip (p cur : List Element) (xs : List Symbol) :
    separate cur (p.map Symbol.node ++ xs) = separate (cur ++ p) xs := by
  induction p generalizing cur with
  | nil => simp
  | cons a p ih => simp [separate,ih]

theorem split_join (good : Nonempty ps) : separate [] (join ps) = some ps := by
  induction ps with
  | nil => exact (good.1 rfl).elim
  | cons a ps ih =>
    have ne := good.2 a List.mem_cons_self
    rw [join,skip,List.nil_append]
    by_cases n : ps = []
    · simp [n,separate,ne]
    have r := ih ⟨n,fun p h => good.2 p (List.mem_cons_of_mem _ h)⟩
    simp [n,separate,ne,r]

theorem recover (hit : separate p xs = some ps) :
    Nonempty ps ∧ join ps = p.map Symbol.node ++ xs := by
  induction xs generalizing p ps with
  | nil =>
    rw [separate] at hit
    split at hit
    · contradiction
    next ne =>
      obtain rfl := Option.some.inj hit
      simp [Nonempty,join] at ne ⊢
      exact ne
  | cons x xs ih =>
    cases x with
    | node a =>
      rw [separate] at hit
      obtain ⟨ok,eq⟩ := ih hit
      exact ⟨ok,by simp [eq]⟩
    | boundary =>
      rw [separate] at hit
      split at hit
      · contradiction
      next ne =>
        obtain ⟨ys,h,rfl⟩ := Option.map_eq_some.mp hit
        obtain ⟨ok,eq⟩ := ih h
        have n : p ≠ [] := by simpa using ne
        refine ⟨⟨by simp,?_⟩,by simp [join,ok.1,eq]⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|mem
        · exact n
        exact ok.2 q mem

theorem well : Well (join ps) ↔ ∀ p ∈ ps, ∀ e ∈ p, Legal e := by
  induction ps with
  | nil => simp [Well,join]
  | cons p ps ih =>
    by_cases n : ps = []
    · simp [n,Well,join,Good]
    simp [Well,join,n,Good] at ih ⊢
    constructor
    · intro h
      exact ⟨fun a ha => h (.node a) (.inl ⟨a,ha,rfl⟩),ih.mp (fun b hb => h b (.inr (.inr hb)))⟩
    rintro ⟨one,rest⟩ b (⟨a,h,rfl⟩|rfl|h)
    · exact one a h
    · trivial
    exact ih.mpr rest b h

theorem read_iff :
    PathField.read bs = some (ps,tail) ↔ ValidPaths ps ∧ bs = encode ps ++ tail := by
  simp only [PathField.read,bind,Option.bind_eq_some,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨xs,t,h,z,k,rfl,rfl⟩
    obtain ⟨ok,eq,_⟩ := consumed h
    obtain ⟨shape,rev⟩ := recover k
    have e : join z = xs := rev
    rw [← e] at ok eq
    exact ⟨⟨shape,well.mp ok⟩,eq⟩
  rintro ⟨⟨non,ok⟩,rfl⟩
  have le := length (join ps)
  refine ⟨join ps,tail,encode_ok (well.mpr ok) ?_ tail,ps,split_join non,rfl,rfl⟩
  rw [List.length_append,encode]
  omega

end XRPL.PathSplit
