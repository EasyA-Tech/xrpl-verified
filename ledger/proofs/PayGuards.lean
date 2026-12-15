import PayRows

/-! For updated ordinary roots, no new account, directory, escrow,
    line or offer is produced. An unmarked zero sequence is special. -/
namespace XRPL.PayGuards
open PayRows
open InvariantView (Context Attempt changes records)
open InvariantCleanup (Event target source)
open GuardView (amounts lines accounts)
open RootCodec (Row)
open InvariantCreation (creations created)
open InvariantPseudo (candidate valid)
open SHAMap (Key)

def Enabled (x : Context) := InvariantPseudo.enforce x.rules = true
def Sequences (x : Context) (t : Attempt) (z : Roots) :=
  Enabled x → ∀ kc ∈ events x t, (z.new kc.1).sequence ≠ 0

def root (a b : Row) : Event := ⟨change a b,lookup b⟩
def image (z : Roots) (k : Key) := (root (z.old k) (z.new k),account z k)

def obs (z : Roots) (height : Nat) (s : GuardRoute.Stage) :=
  (data z height).base.prev.extra s

variable {x : Context} {t : Attempt} {z : Roots} {height : Nat} {s : GuardRoute.Stage}

theorem rows (h : Ordinary x t z) :
    accounts x t (obs z height s) = (events x t).map (fun kc => image z kc.1) := by
  apply List.map_congr_left
  intro kc m
  change (⟨kc.2,t.lookups kc.1⟩,account z kc.1) = image z kc.1
  rw [h.edits kc m,h.facts]; rfl

theorem entry (h : Ordinary x t z) {v : Event} (mem : v ∈ records x t) :
    ∃ a b, v = root a b := by
  obtain ⟨kc,m,rfl⟩ := List.mem_map.mp mem
  exact ⟨z.old kc.1,z.new kc.1,by rw [h.edits kc m,h.facts]; rfl⟩

def Rooted {α} (rs : List (Event × α)) := ∀ v ∈ rs, ∃ a b, v.1 = root a b

theorem rooted {α} (h : Ordinary x t z) {rs : List (Event × α)}
    (eq : rs.map Prod.fst = records x t) : Rooted rs := by
  intro v m
  apply entry h
  rw [← eq]; exact List.mem_map_of_mem m

theorem escrow {vs : List InvariantAmounts.Row} (h : Rooted vs) (fix : Bool) :
    vs.foldl (InvariantEscrow.visit fix) false = false := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨a,b,e⟩ := h v List.mem_cons_self
    have done : InvariantEscrow.visit fix false v = false := by
      simp [InvariantEscrow.visit,InvariantEscrow.escrowVisit,e,source,target,root,change,InvariantCleanup.tag]
    rw [List.foldl_cons,done]
    exact ih fun w m => h w (List.mem_cons_of_mem v m)

theorem offers {vs : List InvariantAmounts.Row} (h : Rooted vs) :
    InvariantAmounts.offers vs = true := by
  apply InvariantAmounts.offers_iff.mpr
  intro v m
  obtain ⟨a,b,e⟩ := h v m
  simp [InvariantAmounts.OfferOK,e,source,target,root,change,InvariantCleanup.tag]

theorem clear {ls : List FreezeLines.Row} (h : Rooted ls) :
    FreezeLines.lines ls = [] ∧ FreezeGroups.legs ls = [] := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨a,b,e⟩ := h v List.mem_cons_self
    have tag : target v.1 = 97 := e ▸ rfl
    have g := ih fun w m => h w (List.mem_cons_of_mem v m)
    simp [FreezeLines.lines,FreezeGroups.legs,FreezeGroups.emit,tag] at g ⊢
    exact g

theorem quiet {rs : List InvariantCreation.Row} (h : Rooted rs) :
    creations rs = [] ∧ InvariantPseudo.links rs = [] ∧
    rs.filter InvariantPseudo.killed = [] := by
  induction rs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨a,b,e⟩ := h v List.mem_cons_self
    have g := ih fun w m => h w (List.mem_cons_of_mem v m)
    simp [creations,created,InvariantPseudo.links,InvariantPseudo.additions,
      InvariantPseudo.directory,InvariantPseudo.killed,e,target,source,root,change,InvariantCleanup.tag] at g ⊢
    exact g

theorem candidate_iff (z : Roots) (k : Key) :
    candidate (image z k) = true ↔ (z.new k).sequence = 0 := by
  simp [candidate,image,account,root,change,lookup,InvariantCreation.marked,
    target,InvariantCleanup.tag,InvariantCleanup.pseudo]

theorem unmarked (z : Roots) (k : Key) : InvariantPseudo.valid (image z k) = false := rfl

theorem pseudo (h : Ordinary x t z) :
    let o := obs z height s
    InvariantPseudo.check x.rules o.pseudo (accounts x t o) = true ↔ Sequences x t z := by
  have q := (quiet (rooted h (GuardView.aligned x t (obs z height s)).1)).2.1
  dsimp only
  rw [InvariantPseudo.check_iff,q]
  simp only [List.not_mem_nil,false_implies,implies_true,and_true]
  rw [rows h]
  constructor
  · intro go en kc mem zero
    have no := go en _ (List.mem_map_of_mem mem) ((candidate_iff z kc.1).mpr zero)
    rw [unmarked] at no; contradiction
  intro seq en e m cand
  obtain ⟨kc,mem,rfl⟩ := List.mem_map.mp m
  exact (seq en kc mem ((candidate_iff ..).mp cand)).elim

theorem guard_iff (h : Ordinary x t z) (small : (changes x t).length < 2^32) (rc : Int) :
    GuardView.Checks x height (obs z height s) t rc ↔ Sequences x t z := by
  let o := obs z height s
  have align := GuardView.aligned x t o
  have a := rooted h align.2.1
  obtain ⟨l,f⟩ := clear (rooted h align.2.2)
  obtain ⟨no,_,gone⟩ := quiet (rooted h align.1)
  constructor
  · intro g; exact (pseudo h (height := height) (s := s)).mp g.pseudo
  intro seq
  refine ⟨offers a,?_,?_,?_,?_,?_,(pseudo h (height := height) (s := s)).mpr seq,?_⟩
  · rw [InvariantEscrow.check,InvariantEscrow.run,escrow a]; rfl
  · rw [FreezeLines.noXRP,FreezeLines.scan,l]; rfl
  · rw [FreezeLines.noDeep,FreezeLines.scan,l]; rfl
  · rw [FreezeTransfers.check,f]; rfl
  · have n : (accounts x t o).length < 2^32 := by rw [GuardView.size]; exact small
    exact (InvariantCreation.check_iff n).mpr (.inl no)
  · simp [InvariantPseudo.deleted,gone,o]

end XRPL.PayGuards
