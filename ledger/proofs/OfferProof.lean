import OfferWitness

/-! From an empty order projection, identify the last placement of a
    surviving order and the actual directory entries referencing it. -/
namespace XRPL.OfferProof
open OfferState OfferCall OfferBook
open OfferCancel (Key Ref refs)
open DirectoryBook (Table emptyTable project dir page)
open OfferHistory (Latest)
open OfferChain (Matches)

def Completed (D : Scope) (es : List Event) (b : Table) :=
  OfferChain.Valid D empty es ∧ OfferChain.replay empty emptyTable es = some b

def Backed (ctx : Context) (xs : DelegateFlow.Batch) :=
  ∃ H stamp us, DelegateJoint.Bounded H stamp xs ∧
    DelegateJoint.replay stamp DelegateJoint.initial xs = some (ctx.view,us)

def Explained (es : List Event) (k : Key) (o : Order) (e : Create) :=
  Latest empty es k e ∧ Admitted e ∧ OfferEdit.Residual o (order e) ∧
  (∀ d, e.ctx.q.tx.delegate = some d → ∀ xs,
    (∃ H stamp us, DelegateJoint.Bounded H stamp xs ∧
      DelegateJoint.replay stamp DelegateJoint.initial xs = some (e.ctx.view,us) ∧
      H.delegates (e.x.account,d)) →
    DelegateRights.Authorization (DelegateFlow.changes xs) (e.x.account,d) 8) ∧
  (∀ id, e.x.domain = some id → ∀ xs, Backed e.ctx xs → e.facts.close < 2^32 →
    DelegateAccess.Qualified xs e.ctx.view.data e.facts.close id e.x.account)

variable {D : Scope} {es : List Event} {b : Table} {k : Key} {o : Order}
  {e : Create} {c : Cancel} {p : Ref}

theorem facts (h : Completed D es b) :
    Ready D empty es ∧ Sound D (run empty es) ∧ Matches (run empty es) b := by
  obtain ⟨ready,linked⟩ := OfferChain.history (initial D) OfferChain.first h.1 h.2
  exact ⟨ready,history (initial D) ready,linked⟩

theorem origin (h : Completed D es b) (live : (run empty es).orders k = some o) :
    ∃ e, Explained es k o e := by
  obtain ⟨src,last,same⟩ := OfferHistory.origin (facts h).1 live
  have pass : Admitted src := by
    obtain ⟨_,_,_,_,made,_⟩ := last
    exact made.2.2.1
  refine ⟨src,last,pass,same,?_,?_⟩
  · rintro d sent xs ⟨_,_,_,bd,done,cov⟩
    exact authorized pass sent bd done cov
  · rintro id dom xs ⟨_,_,_,bd,done⟩ now
    exact qualified pass dom bd done now

theorem page_iff (h : Completed D es b) (mem : D.keys k) :
    OfferIndex.number k ∈ project b p ↔
    ∃ o, (run empty es).orders k = some o ∧ p ∈ refs o.row := by
  obtain ⟨_,sound,_,same⟩ := facts h
  rw [same]
  exact (sound.2 k mem).2 p

theorem walk_iff (h : Completed D es b) (mem : D.keys k) (d : DirectoryChain.Dir) :
    OfferIndex.number k ∈ DirectoryLinks.entries (b d) ↔
    ∃ o, (run empty es).orders k = some o ∧ ∃ p ∈ refs o.row, dir p = d := by
  rw [DirectoryLinks.complete ((facts h).2.2.1 d)]
  constructor
  · rintro ⟨n,hit⟩
    have found : OfferIndex.number k ∈ project b (d.ref n) := by
      rw [project,(DirectoryBook.parts d n).1,(DirectoryBook.parts d n).2]
      exact hit
    obtain ⟨o,live,ref⟩ := (page_iff h mem).mp found
    exact ⟨o,live,d.ref n,ref,(DirectoryBook.parts d n).1⟩
  · rintro ⟨o,live,p,inRow,rfl⟩
    exact ⟨page p,(page_iff h mem).mpr ⟨o,live,inRow⟩⟩

theorem combined (h : Completed D es b) (mem : D.keys k)
    (live : (run empty es).orders k = some o) :
    Valid k o ∧ (∃ e, Explained es k o e) ∧
    (∀ p, OfferIndex.number k ∈ project b p ↔ p ∈ refs o.row) ∧
    (∀ d, OfferIndex.number k ∈ DirectoryLinks.entries (b d) ↔
      ∃ p ∈ refs o.row, dir p = d) ∧
    (∀ d page, (project b (.book d page)).Sublist
      (OfferFIFO.arrivals empty (.book d page) es)) := by
  obtain ⟨ready,sound,_,same⟩ := facts h
  refine ⟨(sound.2 k mem).1 _ live,origin h live,?_,?_,?_⟩
  · intro q
    rw [same]
    exact contents sound mem live
  · intro d
    rw [walk_iff h mem d,live]
    simp
  · intro d n
    rw [same]
    exact OfferFIFO.order (initial D) ready d n


end XRPL.OfferProof
