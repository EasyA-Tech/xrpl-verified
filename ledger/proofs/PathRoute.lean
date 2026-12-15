import PathProof
import LocalChecks

/-! Compose the PathSet projection with receipt provenance. -/
namespace XRPL.PathRoute
open PathField PathBits PathSplit PathProof
open FlowInterface (Element Packet)
open RouteSlots (Services)
open RouteFactory (Env factory)

variable {e : Element} {p : List Element} {ps raw : Paths}
  {bs tail : List Nat} {prev : Bool}

theorem zero : tag e = 0 ↔ e = ⟨none,none,none⟩ := by
  rcases e with ⟨_|a,_|(_|_),_|i⟩ <;> simp [tag,code,flags,kind]

theorem survives : tag (construct e) = 0 ↔
    (e.account = none ∨ e.account = some 0) ∧ e.asset = none ∧
    (e.issuer = none ∨ e.issuer = some 0) := by
  rw [zero,construct]
  simp only [Element.mk.injEq,trim]
  (repeat' split) <;> simp_all

theorem criterion (raw : Paths) :
    localOK (normalize raw) = true ↔
    ∀ p ∈ raw, ∀ e ∈ p, (e.account = none ∨ e.account = some 0) →
      e.asset = none → e.issuer ≠ none ∧ e.issuer ≠ some 0 := by
  simp [nonzero,normalize,survives]

theorem allowed (h : RouteBuild.legal prev e = true) : tag e ≠ 0 := by
  intro dead
  obtain rfl := zero.mp dead
  contradiction

theorem strand (pass : RouteBuild.valid prev p = true) :
    ∀ e ∈ p, tag e ≠ 0 := by
  induction p generalizing prev with
  | nil => simp
  | cons e p ih =>
    rw [RouteBuild.valid,Bool.and_eq_true] at pass
    intro a h
    rcases List.mem_cons.mp h with rfl|mem
    · exact allowed pass.1
    exact ih pass.2 _ mem

theorem admission (q : FlowInterface.Query) (make : RouteBuild.Make)
    (success : (RouteBuild.run q make).code = 0) : localOK q.paths = true := by
  have accepted := (RouteResult.success.mp success).1
  apply nonzero.mpr
  intro p hp
  have mem : p ∈ RouteResult.paths q := by cases h : q.defaultPath <;> simp [RouteResult.paths,h,hp]
  have clean := accepted (RouteBuild.one q make p) (List.mem_map_of_mem mem)
  cases eq : RouteBuild.valid false p
  · rw [RouteBuild.skipped q make p (.inr eq)] at clean
    contradiction
  exact strand eq

def set (x : Packet) (ps : Paths) := {x with paths := ps}

def run (env : Env) (w : Services) (base : Nat) (x : Packet) (bs : List Nat) :=
  do
    let (paths,rest) ← parse bs
    if !(localOK paths) then none else
    return (RouteSlots.execute env w base (set x paths),rest)

theorem executed {env : Env} {w : Services} {base : Nat} {x : Packet}
    {out : FlowInterface.Output} :
    run env w base x bs = some (out,tail) ↔
    ∃ r, ValidPaths r ∧ bs = encode r ++ tail ∧ localOK (normalize r) = true ∧
      RouteSlots.execute env w base (set x (normalize r)) = out := by
  constructor
  · intro h
    unfold run at h
    obtain ⟨⟨ys,j⟩,read,z⟩ := Option.bind_eq_some.mp h
    obtain ⟨r,ok,eq,rfl⟩ := parse_iff.mp read
    cases flag : localOK (normalize r) <;> simp [flag] at z
    exact ⟨r,ok,by rw [eq,z.2],flag,z.1⟩
  rintro ⟨r,ok,rfl,flag,rfl⟩
  simp [run,encoded ok,flag]

end XRPL.PathRoute
