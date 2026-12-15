import OfferProof
import OfferRecord

/-! Sufficient numeric bounds for encoding every reachable Offer in the
    projection, including partial reductions across arbitrary histories. -/
namespace XRPL.OfferCodec
open OfferState OfferCall OfferBook
open OfferRecord (Record)

abbrev Meta := Nat × Nat
def Words (m : Meta) := m.1 < 256^4 ∧ m.2 < 256^32
def record (m : Meta) (o : Order) : Record := ⟨m.1,m.2,o⟩

def Fits (o : Order) := ∀ m, Words m → OfferRecord.Valid (record m o)
def Packed (s : State) := ∀ k o, s.orders k = some o → Fits o

def Input (e : Create) :=
  sequence e < 256^4 ∧ e.x.expiration.getD 0 < 256^4 ∧
  e.x.account < 256^20 ∧ e.x.domain.getD 0 < 256^32 ∧
  e.app.ownerPage.getD 0 < 256^8 ∧ e.app.primaryPage.getD 0 < 256^8 ∧
  (OfferBuild.hybrid e.x = true → e.app.openPage.getD 0 < 256^8) ∧
  OfferAmount.Valid e.app.flow.pays ∧ OfferAmount.Valid e.app.flow.gets ∧
  (OfferDecision.initial e.ctx.r e.x e.app).quality < 2^64

def Edit : OfferEdit.Edit → Prop
  | .remove _ => True
  | .reduce _ p g => OfferAmount.Valid p ∧ OfferAmount.Valid g

def Bounded : Event → Prop
  | .cancel _ => True
  | .create e => Input e ∧ ∀ edit ∈ e.edits, Edit edit

variable {s : State} {a : Event} {e : Create} {m : Meta} {es : List Event}
  {edits : List OfferEdit.Edit} {o : Order} {k : OfferCancel.Key}

theorem empty_ok : Packed empty := by simp [Packed,empty]

theorem created (v : Input e) : Fits (order e) := by
  intro m words
  obtain ⟨hs,exp,acct,d,po,pb,ps,p,g,hq⟩ := v
  exact OfferRecord.build_valid words.1 words.2 hs exp acct d po pb ps p g hq

theorem reduction {p g : OfferCreate.Amount} (ok : Fits o) (hp : OfferAmount.Valid p)
    (hg : OfferAmount.Valid g) : Fits {o with pays := p,gets := g} := by
  intro m w
  obtain ⟨v,_,_,id,q⟩ := ok m w
  exact ⟨v,hp,hg,id,q⟩

theorem drop (ok : Packed s) (k : OfferCancel.Key) : Packed (OfferEdit.drop s k) := by
  intro j o h
  cases g : s.orders k with
  | none => simp only [OfferEdit.drop,g] at h; exact ok j o h
  | some old =>
    by_cases same : j = k
    · simp [OfferEdit.drop,g,same,erase] at h
    exact ok j o (by simpa [OfferEdit.drop,g,erase,same] using h)

theorem reduce (ok : Packed s) {edit : OfferEdit.Edit} (v : Edit edit) :
    Packed (OfferEdit.step s edit) := by
  cases edit with
  | remove k => exact drop ok k
  | reduce k p g =>
    cases old : s.orders k with
    | none => simp only [OfferEdit.step,old]; exact ok
    | some o =>
      intro j b hit
      by_cases eq : j = k
      · simp [OfferEdit.step,OfferEdit.lower,old,eq] at hit
        subst b
        exact reduction (ok k _ old) v.1 v.2
      exact ok j _ (by simpa [OfferEdit.step,old,OfferEdit.lower,eq] using hit)

theorem flow (ok : Packed s) (v : ∀ ed ∈ edits, Edit ed) : Packed (OfferEdit.run s edits) := by
  induction edits generalizing s with
  | nil => exact ok
  | cons x xs ih => exact ih (reduce ok (v x List.mem_cons_self)) (List.forall_mem_cons.mp v).2

theorem before (ok : Packed s) (v : Bounded a) : Packed (base s a) := by
  cases a with
  | cancel c =>
    rw [base]
    split
    · exact drop ok _
    exact ok
  | create e =>
    have first : Packed (cancelFirst s e).2 := by
      unfold cancelFirst
      split
      · exact ok
      exact drop ok _
    rw [base]
    split
    · rw [crossing]
      split
      · exact first
      exact flow first v.2
    exact ok

theorem preserved (ok : Packed s) (v : Bounded a) : Packed (step s a) := by
  have pre := before ok v
  cases h : put s a with
  | none => rw [step,h]; exact pre
  | some e =>
    obtain ⟨rfl,_⟩ := created_iff.mp h
    intro k o hit
    by_cases same : k = index e
    · simp [step,h,place,same] at hit
      subst o
      exact created v.1
    exact pre k o (by simpa [step,h,place,same] using hit)

theorem history (ok : Packed s) (v : ∀ a ∈ es, Bounded a) : Packed (run s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons a es ih => exact ih (preserved ok (v a List.mem_cons_self)) (List.forall_mem_cons.mp v).2


end XRPL.OfferCodec
