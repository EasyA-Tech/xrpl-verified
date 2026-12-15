import DirectoryExample
import DirectoryBookCheck

/-! Two authenticated snapshots. Each reader returns a singleton before
    cancellation and the empty vector afterwards, including kept roots. -/
namespace XRPL.DirectoryCycle
open DirectoryMember
open DirectoryExample
open DirectoryOverlay
open DirectoryChain (Dir)
open DirectoryBook (Table project)
open OfferDemo
open OfferTrace (coverage widths stamp first both)
open OfferBook (run step)
open OfferState (empty)
open SHAMap (Tree)
open DirectoryProof (build)

noncomputable def snapshot (es : List OfferBook.Event) (b : Table) :=
  build [slot] stamp es slots info b

noncomputable def indexes (t : Tree) (d : Dir) := DirectoryScan.scan (recover t d) 0

variable {t : Tree} {b u : Table} {d : Dir} {es : List OfferBook.Event}

set_option maxRecDepth 8192

theorem invariant (test : DistinctWords) (env : InvariantDomain.Env) (p : DirectoryChain.Page)
    (mem : d ∈ dirs) :
    InvariantBook.Good env (DirectoryBookCheck.inserted (DirectoryAddress.root d)
      (DirectoryBuild.build d p (info (d,0)))) := by
  have h := (sized (apart test).1)
  have r : (d,0) ∈ slots := List.mem_map_of_mem (f := fun x => (x,0)) mem
  have m := h.2 _ r
  have v := h.1 _ r
  cases d with
  | owner a => exact DirectoryBookCheck.owner_root v
  | book i =>
    change Matches (.book i) _ at m
    generalize info (Dir.book i,0) = w at m ⊢
    cases e : w.book with
    | none => simp [Matches,e] at m
    | some z =>
      simp only [Matches,e] at m
      rw [← m]
      exact (DirectoryBookCheck.root_check (q := z.rate) e).mpr rfl

theorem at_zero (done : OfferProof.Completed scope es b) (fit : OfferStore.Width stamp es)
    (test : DistinctWords) (mem : d ∈ dirs) (zero : (b d).pages = []) :
    indexes (snapshot es b) d = some ((b d).indexes 0) := by
  obtain ⟨sep,distinct,away⟩ := apart test
  have covered : Covered slots b d := by
    intro i h
    rw [zero] at h
    obtain rfl := h.resolve_right (List.not_mem_nil)
    exact List.mem_map_of_mem (f := fun x => (x,0)) mem
  have h := (DirectoryProof.combined done coverage fit away distinct (sized sep).1 covered 0
    (by rw [zero]; exact Nat.le_refl 0) (k := slot) rfl).2.1
  rw [DirectoryExample.read done zero] at h
  exact h

theorem before (done : OfferProof.Completed scope (OfferTrace.first t) b)
    (test : DistinctWords) (mem : d ∈ dirs) :
    indexes (snapshot (OfferTrace.first t) b) d = some [OfferIndex.number slot] := by
  have eq : project b = book.pages := by
    rw [(OfferProof.facts done).2.2.2]
    exact congrArg OfferState.State.pages (issued (t := t))
  have info := (full (apart test).1).2
  have zero : (b d).pages = [] := by
    apply small done
    intro p h
    rw [eq,info] at h
    have z : DirectoryBook.page (d.ref p) = 0 := by
      rcases h with a|a|a <;> rw [a] <;> rfl
    exact (DirectoryBook.parts d p).2.symm.trans z
  rw [at_zero done widths.1 test mem zero]
  apply congrArg some
  apply single done
  have h : OfferIndex.number slot ∈ project b (d.ref 0) := by
    rw [eq,info]
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    exact .inl rfl
  rw [project,(DirectoryBook.parts d 0).1,(DirectoryBook.parts d 0).2] at h
  exact h

theorem after (done : OfferProof.Completed scope (both t) u)
    (test : DistinctWords) (mem : d ∈ dirs) : indexes (snapshot (both t) u) d = some [] := by
  have eq : run empty (both t) = step book (.cancel (revoke t)) := by
    simp only [run,both,OfferTrace.first,List.foldl_append,List.foldl_cons,List.foldl_nil,issued]
  have absent (p : Nat) : (u d).indexes p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i h
    have hit : i ∈ project u (d.ref p) := by
      rw [project,(DirectoryBook.parts d p).1,(DirectoryBook.parts d p).2]; exact h
    rw [(OfferProof.facts done).2.2.2,eq,only done h] at hit
    exact (later (apart test).1).2 _ hit
  have zero : (u d).pages = [] := by
    apply small done
    intro p h
    rw [project,(DirectoryBook.parts d p).1,(DirectoryBook.parts d p).2,absent] at h
    contradiction
  rw [at_zero done widths.2 test mem zero,absent]

theorem cycle (test : DistinctWords) (t : Tree) :
    ∃ start finish : Tree,
      Mutation.canonical start ∧ Mutation.canonical finish ∧
      OfferStore.recover start slot = some value ∧ OfferStore.recover finish slot = none ∧
      (∀ d ∈ dirs, indexes start d = some [OfferIndex.number slot] ∧ indexes finish d = some []) ∧
      ∃ b u, OfferProof.Completed scope (OfferTrace.first t) b ∧ OfferProof.Completed scope (both t) u ∧
        start = snapshot (OfferTrace.first t) b ∧ finish = snapshot (both t) u := by
  obtain ⟨sep,_,away⟩ := apart test
  obtain ⟨b,u,x,y⟩ := OfferTrace.execution (t := t) sep
  have z : run empty (OfferTrace.first t) = book := issued
  have e : run empty (both t) = step book (.cancel (revoke t)) := by
    simp only [run,both,OfferTrace.first,List.foldl_append,List.foldl_cons,List.foldl_nil,issued]
  refine ⟨snapshot (OfferTrace.first t) b,snapshot (both t) u,canonical (OfferStore.completed x coverage widths.1).1,
    canonical (OfferStore.completed y coverage widths.2).1,?_,?_,
    fun _ h => ⟨before x test h,after y test h⟩,b,u,x,y,rfl,rfl⟩
  · rw [snapshot,DirectoryProof.order x coverage widths.1 away (show scope.keys slot from rfl),z]
    exact (full sep).1
  rw [snapshot,DirectoryProof.order y coverage widths.2 away (show scope.keys slot from rfl),e]
  exact (later sep).1

end XRPL.DirectoryCycle
