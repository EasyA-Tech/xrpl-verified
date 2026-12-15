import PathSplit
import RouteCaps

/-! Account and issuer zeros can disappear during construction.
    Local canonicality excludes constructed elements with no flags. -/
namespace XRPL.PathProof
open PathField PathBits PathSplit
open FlowInterface (Element)
variable {ps raw : Paths} {e : Element} {bs tail : List Nat}

def types (ps : Paths) := ps.map (List.map tag)

def localOK (ps : Paths) := PathSet.isCanonical (types ps)

theorem parse_iff : parse bs = some (ps,tail) ↔
    ∃ r, ValidPaths r ∧ bs = encode r ++ tail ∧ normalize r = ps := by
  constructor
  · intro h
    unfold PathField.parse at h
    obtain ⟨⟨r,t⟩,a,e⟩ := Option.map_eq_some.mp h
    obtain ⟨v,b⟩ := read_iff.mp a
    obtain ⟨eq,rfl⟩ := Prod.mk.inj e
    exact ⟨r,v,b,eq⟩
  rintro ⟨r,v,b,h⟩
  unfold PathField.parse
  exact Option.map_eq_some.mpr ⟨(r,tail),read_iff.mpr ⟨v,b⟩,Prod.ext h rfl⟩

theorem normalized (hit : parse bs = some (ps,tail)) : normalize ps = ps := by
  obtain ⟨r,_,_,rfl⟩ := parse_iff.mp hit
  exact idempotent r

theorem nonzero : localOK ps = true ↔ ∀ p ∈ ps, ∀ e ∈ p, tag e ≠ 0 := by
  simp [localOK,types,PathSet.canonical_iff,PathSet.Canonical]

theorem shape (r : Paths) : PathSplit.Nonempty (normalize r) ↔ PathSplit.Nonempty r := by
  simp [normalize,PathSplit.Nonempty]

theorem preserved (ok : Valid e) : Valid (construct e) := by
  obtain ⟨a,b,c⟩ := ok
  have trimmed {x : Option Nat} (h : Small x) : Small (trim x) := by
    rw [trim];split
    · simp [Small]
    exact h
  exact ⟨trimmed a,b,trimmed c⟩

theorem canonical (hit : parse bs = some (ps,tail)) :
    localOK ps = true ↔ ValidPaths ps := by
  rw [nonzero]
  obtain ⟨r,⟨ne,small⟩,_,rfl⟩ := parse_iff.mp hit
  refine ⟨fun h => ⟨(shape r).mpr ne,?_⟩,fun h p hp e he => (h.2 p hp e he).2⟩
  intro p hp e he
  refine ⟨?_,h p hp e he⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact preserved (small a ha b hb).1

theorem roundtrip (hit : parse bs = some (ps,tail)) (good : localOK ps = true) (t : List Nat) :
    parse (encode ps ++ t) = some (ps,t) :=
  parse_iff.mpr ⟨ps,(canonical hit).mp good,rfl,normalized hit⟩

theorem encoded (v : ValidPaths raw) (t : List Nat) :
    parse (encode raw ++ t) = some (normalize raw,t) := parse_iff.mpr ⟨raw,v,rfl,rfl⟩

theorem injective {r : Paths} (p : ValidPaths ps) (q : ValidPaths r)
    (eq : encode ps = encode r) : ps = r := by
  have x : PathField.read (encode ps) = some (ps,[]) := read_iff.mpr ⟨p,by simp⟩
  have y : PathField.read (encode r) = some (r,[]) := read_iff.mpr ⟨q,by simp⟩
  rw [eq,y] at x
  exact (Prod.mk.inj (Option.some.inj x)).1.symm

theorem same_bytes (hit : parse bs = some (ps,tail)) (v : ValidPaths raw)
    (eq : bs = encode raw ++ tail) (ok : localOK ps = true) :
    encode ps = encode raw ↔ normalize raw = raw := by
  rw [eq,encoded v] at hit
  obtain rfl := (Prod.mk.inj (Option.some.inj hit)).1
  have actual : parse (encode raw ++ tail) = some (normalize raw,tail) := encoded v _
  exact ⟨fun h => injective ((canonical actual).mp ok) v h,fun h => congrArg encode h⟩

end XRPL.PathProof
