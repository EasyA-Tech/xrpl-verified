import DirectoryGrow
import DirectoryShrink

/-! Chain tables projected to concrete owner/book references. -/
namespace XRPL.DirectoryBook
open DirectoryChain
open OfferCancel (Ref Row refs)

abbrev Table := Dir → State
def emptyTable : Table := fun _ => empty
def Sound (b : Table) : Prop := ∀ d, Valid (b d)
def dir : Ref → Dir
  | .owner a _ => .owner a
  | .book d _ => .book d

def page : Ref → Nat
  | .owner _ p | .book _ p => p

def project (b : Table) : OfferPages.Pages := fun ref => (b (dir ref)).indexes (page ref)

def set (b : Table) (d : Dir) (t : State) : Table :=
  fun k => if k = d then t else b k

def detach (keepRoot : Bool) : OfferDetach.Remove Table := fun b ref i =>
  let change := remove (b (dir ref)) (page ref) i keepRoot
  (set b (dir ref) change.1,change.2)

def place (fixed : Bool) (b : Table) (i : Nat) (d : Dir) : Option (Ref × Table) :=
  match add fixed d (b d) i with
  | .ok p t => some (d.ref p,set b d t)
  | _ => none

def attach (fixed : Bool) (b : Table) (i : Nat) : List Dir → Option (List Ref × Table)
  | [] => some ([],b)
  | d :: ds => do
    let (p,mid) ← place fixed b i d
    let (ps,out) ← attach fixed mid i ds
    return (p::ps,out)

variable {b t : Table} {p q : Ref} {ps : List Ref} {ds : List Dir} {d : Dir}
  {s : State} {i : Nat} {keep fixed : Bool}

theorem start : Sound emptyTable := fun _ => initial

theorem pair (p : Ref) : (dir p).ref (page p) = p := by cases p <;> rfl

theorem parts (d : Dir) (n : Nat) : dir (d.ref n) = d ∧ page (d.ref n) = n := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem split : p = q ↔ dir p = dir q ∧ page p = page q := by
  cases p <;> cases q <;> simp [dir,page]

theorem sound (ok : Sound b) : OfferPages.Sound (project b) :=
  fun ref => (ok _).capacity (page ref)

theorem update (ok : Sound b) (valid : Valid s) : Sound (set b d s) := by
  intro k
  unfold set
  split
  · exact valid
  · exact ok k

theorem detached (ok : Sound b) : Sound (detach keep b p i).1 :=
  update ok (DirectoryShrink.valid (ok _))

theorem remove_projection (keep : Bool) (b : Table) (p : Ref) (i : Nat) :
    project (detach keep b p i).1 = (OfferPages.remove (project b) p i).1 ∧
    (detach keep b p i).2 = (OfferPages.remove (project b) p i).2 := by
  constructor
  · funext q
    by_cases h : dir q = dir p
    · simp [project,detach,set,h,DirectoryShrink.contents,OfferPages.remove,split]
    · simp [project,detach,set,h,OfferPages.remove,split]
  · apply Bool.eq_iff_iff.mpr
    simp [detach,OfferPages.remove,project,DirectoryShrink.success]

theorem place_iff : place fixed b i d = some (p,t) ↔
    ∃ n s, add fixed d (b d) i = .ok n s ∧ p = d.ref n ∧ t = set b d s := by
  cases h : add fixed d (b d) i <;> simp [place,h,and_assoc]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem placed (ok : Sound b) (h : place fixed b i d = some (p,t)) :
    Sound t ∧ dir p = d ∧ choose fixed (b d) = some (page p) ∧
    i ∉ project b p ∧ (project b p).length < 32 ∧ project t = OfferPages.add (project b) p i := by
  obtain ⟨n,s,added,rfl,rfl⟩ := place_iff.mp h
  obtain ⟨pick,fresh,_⟩ := DirectoryGrow.successful.mp added
  obtain ⟨side,id⟩ := parts d n
  have get : project b (d.ref n) = (b d).indexes n := by simp [project,side,id]
  refine ⟨update ok (DirectoryGrow.added (ok _) added),side,by rwa [id],
    by rwa [get],by rw [get];exact (DirectoryGrow.selected (ok d) pick).1,?_⟩
  funext q
  by_cases same : q = d.ref n
  · subst q
    simp [project,set,side,id,OfferPages.add,DirectoryGrow.contents added]
  · by_cases family : dir q = d
    · have other : page q ≠ n := fun eq => same (split.mpr ⟨family.trans side.symm,eq.trans id.symm⟩)
      simp [project,set,family,other,OfferPages.add,same,DirectoryGrow.contents added]
    · simp [project,set,family,OfferPages.add,same]

theorem attached (ok : Sound b) (h : attach fixed b i ds = some (ps,t)) :
    Sound t ∧ ps.map dir = ds ∧ OfferPages.Ready (project b) i ps ∧
    project t = OfferPages.insert (project b) i ps := by
  induction ds generalizing b ps with
  | nil =>
    simp [attach] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨ok,rfl,by simp [OfferPages.Ready],rfl⟩
  | cons d ds ih =>
    simp only [attach,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def] at h
    obtain ⟨⟨p,mid⟩,one,⟨qs,out⟩,tail,eq⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨good,kind,_,fresh,space,first⟩ := placed ok one
    obtain ⟨final,tags,⟨unique,ready⟩,rest⟩ := ih good tail
    have no : p ∉ qs := by
      intro mem
      apply (ready p mem).1
      rw [first,OfferPages.single]
      exact .inr ⟨rfl,rfl⟩
    refine ⟨final,by simp [kind,tags],⟨List.nodup_cons.mpr ⟨no,unique⟩,?_⟩,?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|hit
      · exact ⟨fresh,space⟩
      · have away : q ≠ p := fun eq => no (eq ▸ hit)
        simpa [first,OfferPages.add,away] using ready q hit
    · rw [rest,first,OfferPages.insert]

theorem trace (keep : Bool) (b : Table) (i : Nat) (ps : List Ref) :
    let a := OfferDetach.trace (detach keep) b i ps
    let z := OfferDetach.trace OfferPages.remove (project b) i ps
    project a.staged = z.staged ∧ a.bits = z.bits := by
  induction ps generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨proj,bit⟩ := remove_projection keep b p i
    have recursed := ih (detach keep b p i).1
    cases h : (OfferPages.remove (project b) p i).2 <;>
      simp [OfferDetach.trace,bit,h,proj] at recursed ⊢
    exact recursed

theorem trace_valid (ok : Sound b) :
    Sound (OfferDetach.trace (detach keep) b i ps).staged := by
  induction ps generalizing b with
  | nil => exact ok
  | cons p ps ih =>
    rw [OfferDetach.trace]
    dsimp only
    split
    · exact ih (detached ok)
    · exact detached ok

theorem same_result (keep : Bool) (b : Table) (r : Row) :
    OfferDetach.result (detach keep) b r = OfferDetach.result OfferPages.remove (project b) r := by
  simp only [OfferDetach.result,OfferDetach.trial,(trace keep b r.index (refs r)).2]

theorem exact_delete (ok : Sound b) (r : Row) : (OfferDetach.result (detach keep) b r).code = 0 ↔
    OfferPages.Present (project b) r.index (refs r) := by
  rw [same_result,OfferPages.exact_delete (sound ok)]

theorem removed (ok : Sound b) {r : Row}
    (pass : (OfferDetach.result (detach keep) b r).code = 0) :
    project (OfferDetach.trial (detach keep) b r).staged =
      OfferPages.delete (project b) r.index (refs r) := by
  have present := (exact_delete ok r).mp pass
  have done := OfferPages.erase_run present
  exact (trace keep b r.index (refs r)).1.trans (OfferDetach.result_success done).2


end XRPL.DirectoryBook
