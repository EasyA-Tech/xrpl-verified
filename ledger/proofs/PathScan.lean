import PathBits

/-! A successful raw scan consumes exactly the encoded symbols and
    the terminating zero. Each symbol consumes at least one byte. -/
namespace XRPL.PathScan
open PathField PathBits
variable {xs : List Symbol} {fuel : Nat} {bs t : List Nat}

def Good : Symbol → Prop
  | .boundary => True
  | .node x => Legal x

def Well (xs : List Symbol) := ∀ x ∈ xs, Good x

theorem length (xs : List Symbol) : xs.length < (stream xs).length := by
  have le : xs.length ≤ (xs.flatMap bytes).length := by
    induction xs with
    | nil => simp
    | cons x xs ih => cases x <;> simp only [List.flatMap_cons,bytes,List.length_append,List.length_cons,List.length_nil] <;> omega
  simp only [stream,List.length_append,List.length_singleton];omega

theorem encode_ok (legal : Well xs) (room : xs.length < fuel) (t : List Nat) :
    scan fuel (stream xs ++ t) = some (xs,t) := by
  induction xs generalizing fuel with
  | nil => cases fuel with
    | zero => omega
    | succ => rfl
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have old : Well xs := fun z h => legal z (List.mem_cons_of_mem _ h)
      have go := ih old (by simp_all only [List.length_cons,Nat.succ_lt_succ_iff] : xs.length < n)
      cases x with
      | boundary => exact congrArg (Option.map (fun z => (Symbol.boundary :: z.1,z.2))) go
      | node e =>
        obtain ⟨valid,nz⟩ := (show Legal e from legal _ List.mem_cons_self)
        have low : tag e ≠ 255 := Nat.ne_of_lt (size _)
        have read : readFields (flags e) (fields e ++ (stream xs ++ t)) =
            some (e,stream xs ++ t) := decode.mpr ⟨rfl,valid,rfl⟩
        have sel : select (tag e) = some (flags e) := found.mpr ⟨rfl,nz⟩
        have eq : stream (Symbol.node e::xs) ++ t = tag e :: (fields e ++ (stream xs ++ t)) := by
          simp [stream,bytes,List.append_assoc]
        rw [eq,scan,if_neg nz,if_neg low]
        simp only [sel,read,go,bind,Option.some_bind,Option.pure_def]

theorem consumed (h : scan fuel bs = some (xs,t)) :
    Well xs ∧ bs = stream xs ++ t ∧ xs.length < fuel := by
  induction fuel generalizing bs xs with
  | zero => simp [scan] at h
  | succ n ih =>
    cases bs with
    | nil => simp [scan] at h
    | cons k bs =>
      rw [scan] at h
      split at h
      · next end' =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp [Well,end',stream]
      split at h
      · next sep =>
        obtain ⟨⟨ys,r⟩,go,eq⟩ := Option.map_eq_some.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨ok,e,le⟩ := ih go
        simp [Well,Good,sep,e,stream,le,bytes] at ok ⊢
        exact ok
      next low sep =>
        simp only [bind,Option.bind_eq_some,Prod.exists,Option.pure_def,Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨f,hit,e,tail,rd,ys,r,go,rfl,rfl⟩ := h
        obtain ⟨rfl,v,rfl⟩ := decode.mp rd
        obtain ⟨rfl,nz⟩ := found.mp hit
        obtain ⟨ok,eq,le⟩ := ih go
        refine ⟨?_,by simp [eq,stream,bytes,tag,List.append_assoc],by simp [le]⟩
        exact fun a h => (List.mem_cons.mp h).elim
          (fun h => h.symm ▸ (show Good (.node e) from ⟨v,nz⟩)) (ok a)

end XRPL.PathScan
