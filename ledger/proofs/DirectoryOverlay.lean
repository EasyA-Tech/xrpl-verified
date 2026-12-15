import DirectoryRange
import DirectoryBuild
import OfferStore

/-! Place directory nodes over an existing canonical tree. Each write
    overrides the specified address, including erasure for missing pages. -/
namespace XRPL.DirectoryOverlay
open DirectoryBook (Table)
open DirectoryChain (Dir Page)
open DirectoryBuild (Metadata)
open DirectoryAddress (number)
open SHAMap (Tree Blob lookup root walk verifyProofPath)

abbrev Slot := Dir × Nat
abbrev Stamp := Slot → Metadata

def address (s : Slot) := CredStore.domainKey (number s.1 s.2)
def cell (b : Table) (s : Slot) := DirectoryChain.read (b s.1) s.2
def encode (d : Dir) (m : Metadata) (p : Page) :=
  TxMap.bytes (DirectoryRecord.encode (DirectoryBuild.build d p m))
def payload (b : Table) (m : Stamp) (s : Slot) := (cell b s).map (encode s.1 (m s))

def decode (d : Dir) (bs : Blob) : Option Page := do
  let r ← DirectoryRecord.decode (bs.map Fin.val)
  if r.root = DirectoryAddress.root d then some (DirectoryRecord.page r) else none

noncomputable def recover (t : Tree) (d : Dir) (i : Nat) :=
  let k := address (d,i)
  (verifyProofPath SHAHalf.hash k (root SHAHalf.hash t)
    (walk SHAHalf.hash k 0 t).reverse).bind (decode d)

noncomputable def write (b : Table) (m : Stamp) (t : Tree) : List Slot → Tree
  | [] => t
  | s::ss => write b m (Mutation.assign (address s) (payload b m s) 0 t) ss

def Distinct (ss : List Slot) :=
  ∀ i ∈ ss, ∀ j ∈ ss, address i = address j → i = j

def Covered (ss : List Slot) (b : Table) (d : Dir) :=
  ∀ i, i = 0 ∨ i ∈ (b d).pages → (d,i) ∈ ss

def Sized (ss : List Slot) (m : Stamp) :=
  ∀ s ∈ ss, DirectoryBuild.Valid s.1 (m s)

variable {b : Table} {ss : List Slot} {s : Slot} {d : Dir} {i : Nat}
  {m : Stamp} {t : Tree} {j : SHAMap.Key}

theorem verified (t : Tree) (d : Dir) (i : Nat) :
    recover t d i = (lookup (address (d,i)) 0 t).bind (decode d) := by
  simp only [recover,SHAMap.complete]

theorem encoded {p : Page} {w : Metadata} (v : DirectoryBuild.Valid d w)
    (fits : DirectoryBuild.Fits p) : decode d (encode d w p) = some p := by
  have bytes : (encode d w p).map Fin.val =
      DirectoryRecord.encode (DirectoryBuild.build d p w) :=
    TxMap.bytes_exact (DirectoryRecord.bytes _)
  rw [decode,bytes,DirectoryRecord.decode_encode (DirectoryBuild.valid v fits)]
  simp only [Option.bind_eq_bind,Option.some_bind,DirectoryBuild.root,if_true,DirectoryBuild.page]

theorem canonical (ok : Mutation.canonical t) : Mutation.canonical (write b m t ss) := by
  induction ss generalizing t with
  | nil => exact ok
  | cons x xs ih => exact ih (Mutation.write_canonical ok _ _)

theorem outside (ok : Mutation.canonical t) (away : ∀ x ∈ ss, address x ≠ j) :
    lookup j 0 (write b m t ss) = lookup j 0 t := by
  induction ss generalizing t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.forall_mem_cons.mp away
    rw [write,ih (Mutation.write_canonical ok _ _) tail,(Mutation.write ok.1 _ _).2,if_neg no]

theorem inside (ok : Mutation.canonical t) (sep : Distinct ss) (mem : s ∈ ss) :
    lookup (address s) 0 (write b m t ss) = payload b m s := by
  induction ss generalizing t with
  | nil => contradiction
  | cons x xs ih =>
    rw [write]
    by_cases later : s ∈ xs
    · exact ih (Mutation.write_canonical ok _ _)
        (fun _ a _ c => sep _ (List.mem_cons_of_mem _ a) _ (List.mem_cons_of_mem _ c)) later
    have first := (List.mem_cons.mp mem).resolve_right later
    subst x
    have away : ∀ u ∈ xs, address u ≠ address s := by
      intro u hu eq
      have same := sep u (List.mem_cons_of_mem _ hu) s List.mem_cons_self eq
      exact later (same ▸ hu)
    rw [outside (Mutation.write_canonical ok _ _) away,(Mutation.write ok.1 _ _).2,if_pos rfl]

theorem order {xs : List Slot} (ok : Mutation.canonical t) (sep : Distinct ss)
    (same : ∀ s, s ∈ xs ↔ s ∈ ss) : write b m t ss = write b m t xs := by
  apply Mutation.canonical_unique (canonical ok) (canonical ok)
  intro k
  by_cases live : ∃ s ∈ ss, address s = k
  · obtain ⟨v,h,rfl⟩ := live
    have eq : Distinct xs := fun i a j c => sep i ((same _).mp a) j ((same _).mp c)
    rw [inside ok sep h,inside ok eq ((same _).mpr h)]
  have out : ∀ s ∈ ss, address s ≠ k := fun s g a => live ⟨s,g,a⟩
  rw [outside ok out,outside ok (fun s h => out s ((same _).mp h))]

variable {D : OfferState.Scope} {es : List OfferBook.Event}

theorem agreement (done : OfferProof.Completed D es b) (ok : Mutation.canonical t)
    (sep : Distinct ss) (width : Sized ss m) (mem : (d,i) ∈ ss) :
    recover (write b m t ss) d i = DirectoryChain.read (b d) i := by
  rw [verified,inside ok sep mem]
  unfold payload cell
  cases hit : DirectoryChain.read (b d) i with
  | none => rfl
  | some p => exact encoded (width _ mem) (DirectoryRange.fits done hit)

theorem scan (done : OfferProof.Completed D es b) (ok : Mutation.canonical t)
    (sep : Distinct ss) (width : Sized ss m) (cover : Covered ss b d) (budget : Nat) :
    DirectoryScan.scan (recover (write b m t ss) d) budget =
      if (b d).pages.length ≤ budget then some (DirectoryLinks.entries (b d)) else none :=
  DirectoryScan.exact ((OfferProof.facts done).2.2.1 d)
    (fun _ h => agreement done ok sep width (cover _ h))


end XRPL.DirectoryOverlay
