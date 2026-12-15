import DirectoryBook
import OfferHistory
import OfferFIFO

/-! Replay order changes on actual page chains. Check that allocations
    reproduce the page identifiers in a proposed placement. -/
namespace XRPL.OfferChain
open OfferState OfferCall OfferBook
open DirectoryBook (Table project attach dir)
open OfferCancel (Key refs)

def Matches (s : State) (b : Table) := DirectoryBook.Sound b ∧ project b = s.pages

def drop (s : State) (b : Table) (k : Key) :=
  match s.orders k with
  | none => b
  | some o => (OfferDetach.trial (DirectoryBook.detach false) b o.row).staged

def flow (s : State) (b : Table) : List OfferEdit.Edit → Table
  | [] => b
  | .remove k :: edits => flow (OfferEdit.drop s k) (drop s b k) edits
  | .reduce k p g :: edits => flow (OfferEdit.step s (.reduce k p g)) b edits

def prior (s : State) (b : Table) (e : Create) :=
  match replacement e with
  | none => b
  | some k => drop s b k

noncomputable def prep (s : State) (b : Table) : Event → Table
  | .cancel c => if kept c.ctx (cancelCode s c) then drop s b (target c) else b
  | .create e =>
    if kept e.ctx (code s e) then
      if (OfferDecision.initial e.ctx.r e.x e.app).stopped then prior s b e
      else flow (cancelFirst s e).2 (prior s b e) e.edits
    else b

def fixed (e : Create) :=
  Activation.enabled e.ctx.r AmendmentTable.fixDirectoryLimit.id

def allocate (b : Table) (e : Create) :=
  let ps := refs (order e).row
  (attach (fixed e) b (OfferIndex.number (index e)) (ps.map dir)).bind
    (fun z => if z.1 = ps then some z.2 else none)

noncomputable def advance (s : State) (b : Table) (a : Event) :=
  match put s a with
  | none => some (prep s b a)
  | some e => allocate (prep s b a) e

noncomputable def replay (s : State) (b : Table) : List Event → Option Table
  | [] => some b
  | a::es => (advance s b a).bind (fun t => replay (step s a) t es)

def Inputs (D : Scope) (s : State) (a : Event) :=
  Scoped D s a ∧ ∀ e, put s a = some e →
    D.keys (index e) ∧ (base s a).orders (index e) = none ∧
    OfferBuild.Apart e.ctx.r e.x e.app ∧ OfferBuild.Compatible e.x e.app

def Valid (D : Scope) (s : State) : List Event → Prop
  | [] => True
  | a::es => Inputs D s a ∧ Valid D (step s a) es

variable {s : State} {D : Scope} {b t : Table} {k : Key} {a : Event}
  {e : Create} {edits : List OfferEdit.Edit} {es : List Event}

theorem first : Matches empty DirectoryBook.emptyTable := ⟨DirectoryBook.start,rfl⟩

theorem dropped (sound : Sound D s) (mem : D.keys k) (ok : Matches s b) :
    Matches (OfferEdit.drop s k) (drop s b k) := by
  cases g : s.orders k with
  | none => simpa only [OfferEdit.drop,drop,g] using ok
  | some o =>
    have need := present sound mem g
    rw [← ok.2] at need
    have pass := (DirectoryBook.exact_delete (keep := false) ok.1 o.row).mpr need
    have eq := DirectoryBook.removed ok.1 pass
    rw [ok.2,show o.row.index = OfferIndex.number k from ((sound.2 _ mem).1 o g).2.1] at eq
    simp only [OfferEdit.drop,drop,g]
    exact ⟨DirectoryBook.trace_valid ok.1,eq⟩

theorem edits_match (sound : Sound D s) (ok : Matches s b)
    (valid : OfferEdit.Ready D s edits) :
    Matches (OfferEdit.run s edits) (flow s b edits) := by
  induction edits generalizing s b with
  | nil => exact ok
  | cons x edits ih =>
    have next := (OfferEdit.one sound valid.1).1
    cases x with
    | remove k => exact ih next (dropped sound valid.1 ok) valid.2
    | reduce k p g =>
      rw [flow]
      have same : Matches (OfferEdit.step s (.reduce k p g)) b := by
        cases hit : s.orders k <;> simp only [OfferEdit.step,hit] <;> exact ok
      exact ih next same valid.2

theorem previous (sound : Sound D s) (ok : Matches s b)
    (cover : ∀ j, replacement e = some j → D.keys j) :
    Matches (cancelFirst s e).2 (prior s b e) := by
  cases h : replacement e with
  | none => simp only [cancelFirst,prior,h]; exact ok
  | some j => simp only [cancelFirst,prior,h]; exact dropped sound (cover _ h) ok

theorem prepared (sound : Sound D s) (ok : Matches s b) (valid : Scoped D s a) :
    Matches (base s a) (prep s b a) := by
  cases a with
  | cancel c =>
    rw [base,prep]
    split
    · exact dropped sound valid ok
    exact ok
  | create e =>
    rw [base,prep]
    split
    · next yes =>
      have prev := previous (e := e) sound ok valid.1
      rw [crossing]
      split
      · exact prev
      · next h =>
        exact edits_match (first_ok (e := e) sound valid.1).2.1 prev
          (valid.2 yes (Bool.eq_false_iff.mpr h))
    exact ok

theorem allocated (ok : Matches s b) (h : allocate b e = some t) :
    Matches (place s (index e) (order e)) t ∧
    ∀ p ∈ refs (order e).row, (s.pages p).length < 32 := by
  obtain ⟨⟨ps,u⟩,ad,eq⟩ := Option.bind_eq_some.mp h
  change (if ps = refs (order e).row then some u else none) = some t at eq
  split at eq
  · next hit =>
    cases eq
    subst ps
    obtain ⟨good,_,fit,same⟩ := DirectoryBook.attached ok.1 ad
    rw [ok.2] at fit same
    exact ⟨⟨good,same⟩,fun p m => (fit.2 p m).2⟩
  contradiction

theorem link (sound : Sound D s) (ok : Matches s b)
    (valid : Inputs D s a) (done : advance s b a = some t) :
    OK D s a ∧ Matches (step s a) t := by
  have pre := prepared sound ok valid.1
  cases z : put s a with
  | none =>
    rw [advance,z] at done
    cases done
    refine ⟨⟨valid.1,?_⟩,by rw [step,z]; exact pre⟩
    intro e hit
    rw [z] at hit
    cases hit
  | some e =>
    rw [advance,z] at done
    obtain ⟨same,room⟩ := allocated pre done
    refine ⟨⟨valid.1,?_⟩,by rw [step,z]; exact same⟩
    intro c hit
    have eq := Option.some.inj (hit.symm.trans z)
    subst c
    obtain ⟨mem,fresh,apart,agree⟩ := valid.2 e z
    exact ⟨mem,fresh,apart,agree,room⟩

theorem history (sound : Sound D s) (ok : Matches s b)
    (valid : Valid D s es) (done : replay s b es = some t) :
    Ready D s es ∧ Matches (run s es) t := by
  induction es generalizing s b with
  | nil =>
    rw [replay] at done
    cases done
    exact ⟨trivial,ok⟩
  | cons a es ih =>
    obtain ⟨u,h,tail⟩ := Option.bind_eq_some.mp done
    obtain ⟨ad,linked⟩ := link sound ok valid.1 h
    obtain ⟨rest,out⟩ := ih (preserved sound ad) linked valid.2 tail
    exact ⟨⟨ad,rest⟩,out⟩


end XRPL.OfferChain
