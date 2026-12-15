import OfferBook

/-! A live offer traces to its last placement. Without a later placement
    at the same key, a removal persists and quantities cannot increase. -/
namespace XRPL.OfferHistory
open OfferState OfferCall OfferBook
open OfferCancel (Key Ref refs)

def Quiet (s : State) (k : Key) : List Event → Prop
  | [] => True
  | a::es => (∀ e, put s a = some e → index e ≠ k) ∧ Quiet (step s a) k es

def Latest (s : State) (es : List Event) (k : Key) (e : Create) :=
  ∃ pre post, es = pre ++ Event.create e::post ∧ index e = k ∧
    Created (run s pre) e ∧ Quiet (step (run s pre) (.create e)) k post

variable {s : State} {D : Scope} {es : List Event} {k : Key} {o : Order}
  {e : Create} {c : Cancel} {a : Event}

theorem gone (ok : Sound D s) (ad : Ready D s es) (quiet : Quiet s k es)
    (abs : s.orders k = none) : (run s es).orders k = none := by
  induction es generalizing s with
  | nil => exact abs
  | cons a es ih =>
    apply ih (preserved ok ad.1) ad.2 quiet.2
    cases h : (step s a).orders k with
    | none => rfl
    | some v =>
      rcases single ok ad.1 h with ⟨new,hit,eq,_⟩ | ⟨old,found,_⟩
      · exact (quiet.1 new hit eq).elim
      rw [abs] at found
      contradiction

theorem survivor (ok : Sound D s) (ad : Ready D s es) (quiet : Quiet s k es)
    (live : (run s es).orders k = some o) :
    ∃ old, s.orders k = some old ∧ OfferEdit.Residual o old := by
  induction es generalizing s with
  | nil => exact ⟨o,live,OfferEdit.identical _⟩
  | cons a es ih =>
    obtain ⟨mid,h,res⟩ := ih (preserved ok ad.1) ad.2 quiet.2 live
    rcases single ok ad.1 h with ⟨new,hit,eq,_⟩ | ⟨old,found,toMid⟩
    · exact (quiet.1 new hit eq).elim
    exact ⟨old,found,OfferEdit.transitive res toMid⟩

theorem trace (ok : Sound D s) (ad : Ready D s es) (live : (run s es).orders k = some o) :
    (Quiet s k es ∧ ∃ old, s.orders k = some old ∧ OfferEdit.Residual o old) ∨
    (∃ e, Latest s es k e ∧ OfferEdit.Residual o (order e)) := by
  induction es generalizing s with
  | nil => exact .inl ⟨trivial,o,live,OfferEdit.identical _⟩
  | cons a es ih =>
    rcases ih (preserved ok ad.1) ad.2 live with
      ⟨quiet,mid,hit,rest⟩|⟨src,⟨pre,post,eq,who,created,calm⟩,amounts⟩
    · by_cases fresh : ∃ e, put s a = some e ∧ index e = k
      · obtain ⟨e,h,idx⟩ := fresh
        obtain ⟨rfl,made⟩ := created_iff.mp h
        have same : order e = mid := by simpa [step,h,place,idx] using hit
        exact .inr ⟨e,⟨[],es,rfl,idx,made,quiet⟩,same.symm ▸ rest⟩
      have skipped : ∀ e, put s a = some e → index e ≠ k :=
        fun v pv eq => fresh ⟨v,pv,eq⟩
      have q : Quiet s k (a::es) := ⟨skipped,quiet⟩
      exact .inl ⟨q,survivor ok ad q live⟩
    exact .inr ⟨src,⟨a::pre,post,by simp [eq],who,created,calm⟩,amounts⟩

theorem origin (ad : Ready D empty es) (live : (run empty es).orders k = some o) :
    ∃ e, Latest empty es k e ∧ OfferEdit.Residual o (order e) := by
  rcases trace (initial _) ad live with ⟨_,_,abs,_⟩|h
  · contradiction
  exact h

theorem cancel (accepted : kept c.ctx (cancelCode s c) = true) :
    step s (.cancel c) = OfferEdit.drop s (target c) := by simp [step,put,base,accepted]

theorem persists (ok : Sound D s) (ad : Ready D s (.cancel c :: es))
    (accepted : kept c.ctx (cancelCode s c) = true)
    (quiet : Quiet (step s (.cancel c)) (target c) es) :
    (run s (.cancel c :: es)).orders (target c) = none ∧
    ∀ p, OfferIndex.number (target c) ∉ (run s (.cancel c :: es)).pages p := by
  have out : (run s (.cancel c :: es)).orders (target c) = none :=
    gone (es := es) (s := step s (.cancel c)) (preserved ok ad.1) ad.2 quiet (by rw [cancel accepted]; exact OfferEdit.cleared _ _)
  exact ⟨out,fun _ => vacant (history ok ad) ad.1.1 out⟩

theorem replacement_gone (ok : Sound D s) (ad : OK D s (.create e)) (prev : replacement e = some k)
    (different : index e ≠ k) (saved : kept e.ctx (code s e) = true) :
    (step s (.create e)).orders k = none := by
  have pre : (base s (.create e)).orders k = none := by
    rw [base,if_pos saved,crossing]
    have goneNow : (cancelFirst s e).2.orders k = none := by
      rw [cancelFirst,prev]
      exact OfferEdit.cleared _ _
    split
    · exact goneNow
    · next cont =>
      obtain ⟨_,mid,_⟩ := first_ok (e := e) ok ad.1.1
      have valid := ad.1.2 saved (Bool.eq_false_iff.mpr cont)
      exact OfferEdit.missing (OfferEdit.history mid valid).2 goneNow
  cases g : put s (.create e) with
  | none => simp [step,g,pre]
  | some v =>
    have h := Event.create.inj (created_iff.mp g).1
    subst v
    simp [step,g,place,Ne.symm different,pre]


end XRPL.OfferHistory
