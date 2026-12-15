import OfferCall

/-! Histories of successful outer commits. The projection excludes
    processing of other persistent cleanup on a fee-only retry. -/
namespace XRPL.OfferBook
open OfferState OfferCall
open OfferCancel (Key Ref refs)
open OfferEdit (Shrinks)

inductive Event where
  | cancel (c : Cancel)
  | create (e : Create)

def kept (ctx : Context) (rc : Int) := ctx.retain && !ctx.q.dry && rc == 0

noncomputable def base (s : State) : Event → State
  | .cancel c => if kept c.ctx (cancelCode s c) then OfferEdit.drop s (target c) else s
  | .create e => if kept e.ctx (code s e) then crossing s e else s

noncomputable def put (s : State) : Event → Option Create
  | .cancel _ => none
  | .create e => if kept e.ctx (code s e) && (decision s e).place then some e else none

noncomputable def step (s : State) (a : Event) :=
  match put s a with
  | none => base s a
  | some e => place (base s a) (index e) (order e)

noncomputable def run (s : State) (es : List Event) := es.foldl step s

def Scoped (D : Scope) (s : State) : Event → Prop
  | .cancel c => D.keys (target c)
  | .create e => (∀ k, replacement e = some k → D.keys k) ∧
      (kept e.ctx (code s e) = true →
        (OfferDecision.initial e.ctx.r e.x e.app).stopped = false →
          OfferEdit.Ready D (cancelFirst s e).2 e.edits)

def Open (D : Scope) (s : State) (e : Create) :=
  D.keys (index e) ∧ s.orders (index e) = none ∧
    OfferBuild.Apart e.ctx.r e.x e.app ∧ OfferBuild.Compatible e.x e.app ∧
    (∀ p ∈ refs (order e).row, (s.pages p).length < 32)

def OK (D : Scope) (s : State) (a : Event) :=
  Scoped D s a ∧ ∀ e, put s a = some e → Open D (base s a) e

def Ready (D : Scope) (s : State) : List Event → Prop
  | [] => True
  | a::xs => OK D s a ∧ Ready D (step s a) xs

def Created (s : State) (e : Create) :=
  e.ctx.retain = true ∧ e.ctx.q.dry = false ∧ Admitted e ∧
    OfferDecision.Placement e.ctx.r e.x e.app e.facts.close (cancelFirst s e).1

variable {D : Scope} {s : State} {e : Create} {a : Event} {c : Cancel}
    {es : List Event} {k : Key} {o : Order}

theorem kept_iff {ctx : Context} {rc : Int} :
    kept ctx rc = true ↔ ctx.retain = true ∧ ctx.q.dry = false ∧ rc = 0 := by
  simp [kept,and_assoc]

theorem created_iff : put s a = some e ↔ a = Event.create e ∧ Created s e := by
  cases a with
  | cancel => simp [put]
  | create b =>
    simp only [put,Bool.and_eq_true,Event.create.injEq]
    constructor
    · split
      · next h =>
        intro eq
        cases eq
        obtain ⟨ret,dry,zero⟩ := kept_iff.mp h.1
        exact ⟨rfl,ret,dry,(code_iff.mp zero).1,OfferDecision.place_iff.mp h.2⟩
      simp
    · rintro ⟨rfl,ret,dry,pass,g⟩
      have yes : decision s b = OfferDecision.placed := OfferDecision.placement g
      have zero := code_iff.mpr ⟨pass,show (decision s b).code = 0 by rw [yes]; rfl⟩
      rw [if_pos ⟨kept_iff.mpr ⟨ret,dry,zero⟩,OfferDecision.place_iff.mpr g⟩]

theorem prestate (ok : Sound D s) (scope : Scoped D s a) :
    Sound D (base s a) ∧ Shrinks (base s a) s := by
  cases a with
  | cancel c =>
    rw [base]
    split
    · exact ⟨OfferEdit.drop_ok ok scope,OfferEdit.dropped ..⟩
    exact ⟨ok,OfferEdit.refl _⟩
  | create e =>
    rw [base]
    split
    · next saved =>
      obtain ⟨_,mid,le⟩ := first_ok (e := e) ok scope.1
      rw [crossing]
      split
      · exact ⟨mid,le⟩
      · next h =>
        obtain ⟨done,sub⟩ := OfferEdit.history mid (scope.2 saved (Bool.eq_false_iff.mpr h))
        exact ⟨done,OfferEdit.trans sub le⟩
    exact ⟨ok,OfferEdit.refl _⟩

theorem preserved (ok : Sound D s) (ad : OK D s a) : Sound D (step s a) := by
  have pre := (prestate ok ad.1).1
  rw [step]
  split
  · exact pre
  · next hit =>
    obtain ⟨mem,fresh,apart,_,room⟩ := ad.2 _ hit
    obtain ⟨_,_,_,_,g⟩ := created_iff.mp hit
    exact placed pre mem fresh (OfferBuild.valid apart g) room

theorem history (ok : Sound D s) (ad : Ready D s es) : Sound D (run s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons a es ih => exact ih (preserved ok ad.1) ad.2

theorem single (ok : Sound D s) (ad : OK D s a)
    (live : (step s a).orders k = some o) :
    (∃ e, put s a = some e ∧ index e = k ∧ order e = o) ∨
      ∃ old, s.orders k = some old ∧ OfferEdit.Residual o old := by
  have shrunk := (prestate ok ad.1).2
  cases h : put s a with
  | none => rw [step,h] at live; exact .inr (shrunk.1 _ _ live)
  | some e =>
    by_cases eq : k = index e
    · subst k
      simp [step,h,place] at live
      exact .inl ⟨e,rfl,rfl,live⟩
    · simp [step,h,place,eq] at live
      exact .inr (shrunk.1 _ _ live)


end XRPL.OfferBook
