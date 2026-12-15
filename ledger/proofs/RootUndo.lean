import RootReplay

/-! An inverse journal for the required-fields-only account byte tree.
The stack stores old payloads as they existed immediately before each receipt.
See ../RootUndo.md for the storage and scope assumptions. -/
namespace XRPL.RootUndo
open SHAMap Settlement RootReplay
open Pipeline (Policy State CodecOK)
open Mutation (Edit)
open scoped Classical
noncomputable section

def keys (e : Policy) : Receipt → List Key
  | .paid p => [e.key p.src,e.key p.dst]
  | .charged p _ => [e.key p.src]

/-- Capture old bytes directly from the tree, in reverse write order. -/
def save (e : Policy) (t : Tree) : Receipt → Option (List Edit)
  | .paid p => do
    let a ← lookup (e.key p.src) 0 t
    let b ← lookup (e.key p.dst) 0 t
    some [.update (e.key p.dst) b,.update (e.key p.src) a]
  | .charged p _ => do
    let a ← lookup (e.key p.src) 0 t
    some [.update (e.key p.src) a]

def backup (e : Policy) (h : Hash) (height : Nat) (t : Tree)
    (carry : List Edit) : List Receipt → Option (List Edit)
  | [] => some carry
  | r :: rs => do
    let old ← save e t r
    let (v,_) ← applyOne e h height t r
    backup e h height v (old ++ carry) rs

variable {e : Policy} {h : Hash} {height : Nat} {t v : Tree} {k : Key}
  {r : Receipt} {rs watch : List Receipt} {cs : Changes} {ms : List Record.Mark}
  {code : Receipt → Nat} {s u : State} {bs : List Nat} {a b : Blob}

theorem rollback_update (ok : Mutation.canonical t) (seen : lookup k 0 t = some a)
    (step : Mutation.applyEdit t (.update k b) = some v) :
    Mutation.canonical v ∧ Mutation.applyEdit v (.update k a) = some t := by
  have after := (Mutation.edit_correct ok.1 step).2.1
  have state : v = Mutation.assign k (some b) 0 t := (Mutation.apply_iff.mp step).2
  refine ⟨by rw [state]; exact Mutation.write_canonical ok _ _,Mutation.apply_iff.mpr ⟨?_,?_⟩⟩
  · have next : lookup k 0 v = some b := after
    simp [Edit.enabled,Edit.key,next]
  · have back := Mutation.write_reversal ok k (some b)
    rw [seen,← state] at back
    exact back.symm

theorem rollback_two {x y : Key} {a b c d : Blob}
    (ok : Mutation.canonical t) (ne : x ≠ y)
    (left : lookup x 0 t = some a) (right : lookup y 0 t = some b)
    (run : Mutation.commit t [.update x c,.update y d] = some v) :
    Mutation.canonical v ∧ Mutation.commit v [.update y b,.update x a] = some t := by
  simp only [Mutation.commit,Option.bind_eq_some,Option.some.injEq] at run
  obtain ⟨w,first,z,last,rfl⟩ := run
  obtain ⟨mid,back⟩ := rollback_update ok left first
  have same : lookup y 0 w = some b :=
    ((Mutation.edit_correct ok.1 first).2.2 y (Ne.symm ne)).trans right
  obtain ⟨final,undo⟩ := rollback_update mid same last
  exact ⟨final,by simp [Mutation.commit,undo,back]⟩

theorem rollback_one (ok : Mutation.canonical t) (seen : lookup k 0 t = some a)
    (run : Mutation.commit t [.update k b] = some v) :
    Mutation.canonical v ∧ Mutation.commit v [.update k a] = some t := by
  simp only [Mutation.commit,Option.bind_eq_some,Option.some.injEq] at run
  obtain ⟨w,step,rfl⟩ := run
  obtain ⟨good,inverse⟩ := rollback_update ok seen step
  exact ⟨good,by simp [Mutation.commit,inverse]⟩

/-- The inverse updates touch precisely the previous values at the affected keys. -/
structure Saved (e : Policy) (t : Tree) (r : Receipt) (v : Tree) (old : List Edit) : Prop where
  recorded : save e t r = some old
  valid : Mutation.canonical v
  back : Mutation.commit v old = some t
  exactKeys : old.map Edit.key = (keys e r).reverse
  values : ∀ entry ∈ old, ∃ row, RootCodec.Valid row ∧
    entry = .update entry.key (RootCodec.encode row) ∧ RootView.read t entry.key = some row

theorem one (ok : Mutation.canonical t) (run : applyOne e h height t r = some (v,cs)) :
    ∃ old, Saved e t r v old := by
  cases r with
  | paid p =>
    simp only [applyOne,packet,Option.bind_eq_bind,Option.bind_eq_some] at run
    obtain ⟨x,hx,rest⟩ := run
    split at rest
    · contradiction
    obtain ⟨y,hy,last⟩ := Option.bind_eq_some.mp rest
    split at last
    · contradiction
    rename_i checks
    have apart : e.key p.src ≠ e.key p.dst := fun same => checks (Or.inr (Or.inr same))
    obtain ⟨w,done,eq⟩ := Option.bind_eq_some.mp last
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    have left := (RootView.read_iff.mp hx).2
    have right := (RootView.read_iff.mp hy).2
    obtain ⟨good,back⟩ := rollback_two ok apart left right done
    refine ⟨_,?_,good,back,rfl,?_⟩
    · simp [save,left,right]
    · intro op mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact ⟨_,(RootView.read_iff.mp hy).1,rfl,hy⟩
      · exact ⟨_,(RootView.read_iff.mp hx).1,rfl,hx⟩
  | charged p f =>
    simp only [applyOne,packet,Option.bind_eq_bind,Option.bind_eq_some] at run
    obtain ⟨x,hx,rest⟩ := run
    split at rest
    · contradiction
    obtain ⟨w,done,eq⟩ := Option.bind_eq_some.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    have left := (RootView.read_iff.mp hx).2
    obtain ⟨good,back⟩ := rollback_one ok left done
    refine ⟨_,?_,good,back,rfl,?_⟩
    · simp [save,left]
    · intro op mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,(RootView.read_iff.mp hx).1,rfl,hx⟩

theorem admitted_one (codec : CodecOK e) (width : height < 2^32)
    (mirror : RootView.Mirror e h height watch s t) (mem : r ∈ watch)
    (app : Commit e s bs r u) :
    ∃ v cs old, Result e h height watch t r u v cs ∧ Saved e t r v old := by
  obtain ⟨v,cs,result⟩ := RootReplay.step codec width mirror mem app
  obtain ⟨old,undo⟩ := one mirror.storedOk result.run
  exact ⟨v,cs,old,result,undo⟩

theorem commit_append (t : Tree) (xs ys : List Edit) :
    Mutation.commit t (xs ++ ys) =
      (Mutation.commit t xs).bind (fun v => Mutation.commit v ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons op xs ih =>
    cases h : Mutation.applyEdit t op <;> simp [Mutation.commit,h,ih]

/-- Each block of saved payloads refers to the immediately preceding
    intermediate state. Later blocks sit at the front of the stack. -/
inductive Stack (e : Policy) : Tree → List Receipt → Tree → List Edit → Prop where
  | nil (t) : Stack e t [] t []
  | cons {t r v xs rs u ys} :
      Saved e t r v xs → Stack e v rs u ys → Stack e t (r :: rs) u (ys ++ xs)

theorem unwind {old : List Edit} (stack : Stack e t rs v old) :
    Mutation.commit v old = some t ∧
    old.map Edit.key = (rs.flatMap (keys e)).reverse ∧
    old.length = (rs.map count).sum ∧
    ∀ entry ∈ old, ∃ bytes, entry = .update entry.key bytes ∧ bytes.length = 87 := by
  induction stack with
  | nil => exact ⟨rfl,rfl,rfl,by simp⟩
  | @cons t r w xs rs v ys first _ ih =>
    obtain ⟨back,order,size,prev⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · rw [commit_append,back,Option.some_bind,first.back]
    · rw [List.map_append,order,first.exactKeys,List.flatMap_cons,List.reverse_append]
    · have n := congrArg List.length first.exactKeys
      rw [List.length_map,List.length_reverse] at n
      have howMany : (keys e r).length = count r := by cases r <;> rfl
      rw [List.length_append,size,n,howMany,List.map_cons,List.sum_cons,Nat.add_comm]
    intro entry mem
    rcases List.mem_append.mp mem with later|early
    · exact prev entry later
    obtain ⟨x,_,isUpdate,_⟩ := first.values entry early
    exact ⟨_,isUpdate,RootCodec.length_encode x⟩

theorem capture (ok : Mutation.canonical t)
    (run : RootReplay.replay e h height code t rs = some (ms,v)) :
    ∃ old, Stack e t rs v old ∧
      ∀ initial, backup e h height t initial rs = some (old ++ initial) := by
  induction rs generalizing t ms with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    exact ⟨[],.nil _,fun _ => rfl⟩
  | cons r rs ih =>
    simp only [RootReplay.replay,Option.bind_eq_bind,Option.bind_eq_some] at run
    obtain ⟨⟨w,cs⟩,first,⟨ys,u⟩,last,eq⟩ := run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨xs,saved⟩ := one ok first
    obtain ⟨tail,stack,more⟩ := ih saved.valid last
    refine ⟨_,.cons saved stack,fun initial => ?_⟩
    simp [backup,first,saved.recorded,more,List.append_assoc]

theorem rollback (ok : Mutation.canonical t)
    (run : RootReplay.replay e h height code t rs = some (ms,v)) :
    ∃ old, backup e h height t [] rs = some old ∧
      Mutation.commit v old = some t ∧ old.map Edit.key = (rs.flatMap (keys e)).reverse ∧
      old.length = (rs.map count).sum := by
  obtain ⟨old,stack,recorded⟩ := capture ok run
  obtain ⟨back,keysOk,len,_⟩ := unwind stack
  exact ⟨old,by simpa using recorded [],back,keysOk,len⟩

theorem admitted_trace (codec : CodecOK e) (width : height < 2^32)
    (mirror : RootView.Mirror e h height watch s t) (sub : rs ⊆ watch)
    (chain : Chain e s rs u) (code : Receipt → Nat) :
    ∃ ms v old, Trace e h height code watch t rs u ms v ∧
      backup e h height t [] rs = some old ∧ Stack e t rs v old ∧
      Mutation.commit v old = some t := by
  obtain ⟨ms,v,tr⟩ := RootReplay.trace codec width mirror sub chain code
  obtain ⟨old,stack,recorded⟩ := capture mirror.storedOk tr.run
  exact ⟨ms,v,old,tr,by simpa using recorded [],stack,(unwind stack).1⟩

theorem root_restored {old : List Edit} (stack : Stack e t rs v old) (hash : Hash) :
    (Mutation.commit v old).map (root hash) = some (root hash t) := by
  rw [(unwind stack).1]
  rfl

/-- Cutting at any receipt boundary allows just the suffix to be undone. -/
theorem cut {old : List Edit} {front rest : List Receipt}
    (stack : Stack e t (front ++ rest) v old) :
    ∃ w xs ys, old = ys ++ xs ∧ Stack e t front w xs ∧ Stack e w rest v ys ∧
      Mutation.commit v ys = some w ∧ Mutation.commit w xs = some t := by
  induction front generalizing t old with
  | nil =>
    exact ⟨t,[],old,(List.append_nil _).symm,.nil _,stack,(unwind stack).1,rfl⟩
  | cons r front ih =>
    cases stack with
    | @cons _ _ w xs _ _ ys first tail =>
      obtain ⟨mid,left,right,rfl,pre,post,back,_⟩ := ih tail
      have initial := Stack.cons first pre
      exact ⟨mid,left ++ xs,right,List.append_assoc ..,initial,post,back,(unwind initial).1⟩


/-- The count excludes key bytes, edit tags, pointers and allocator overhead. -/
def payloadBytes : List Edit → Nat
  | [] => 0
  | op :: ops => (op.value.getD []).length + payloadBytes ops

theorem byte_count {old : List Edit} (stack : Stack e t rs v old) :
    payloadBytes old = 87 * (rs.map count).sum := by
  obtain ⟨_,_,len,saved⟩ := unwind stack
  rw [← len]
  suffices ∀ xs : List Edit, xs ⊆ old → payloadBytes xs = 87 * xs.length from
    this old (fun _ h => h)
  intro xs
  induction xs with
  | nil => simp [payloadBytes]
  | cons op ops ih =>
    intro sub
    obtain ⟨data,write,n⟩ := saved op (sub List.mem_cons_self)
    have cost : (op.value.getD []).length = 87 := by
      conv => lhs; rw [write]
      exact n
    rw [payloadBytes,cost,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),List.length_cons]
    omega

end
end XRPL.RootUndo

#print axioms XRPL.RootUndo.one
#print axioms XRPL.RootUndo.unwind
#print axioms XRPL.RootUndo.admitted_trace
#print axioms XRPL.RootUndo.cut
#print axioms XRPL.RootUndo.byte_count

