import CredEncoding
import CredStore

/-! From bounded decoded inputs to writable payloads after any interleaving. -/
namespace XRPL.CredBounds
open CredAccess
open CredStore (Meta Slot CanWrite cell)
open CredEncoding (Fits FitsInput DomainFits)

def Words (m : Meta) := m.flags < 256^4 ∧ m.seq < 256^4 ∧ m.previous < 256^32

def Input : Event → Prop
  | .credential e => FitsInput e.x (CredDispatch.facts e.rules e.facts)
  | .domain e => ∀ x issuer, e.action = .set x issuer →
      x.account < 256^20 ∧ CredDomain.seq x (CredDomainBook.observed e).fixCleanup < 256^4 ∧
      (CredDomainBook.observed e).page.getD 0 < 256^8

def Limits (s : State) :=
  (∀ k, Fits (s.credentials.rows k)) ∧
  (∀ id r, s.domains.rows id = some r → DomainFits r)

theorem initial_limits : Limits initial := by
  constructor
  · intro k r hit; contradiction
  · intro id r hit; contradiction

theorem bound {e : CredBook.Event} (v : Input (.credential e)) : CredOrigin.Bounded e.x := by
  intro s u t op
  exact (v.2.2.2.2.2 s u _ op).2.2

theorem ready {es : List Event} (v : ∀ e ∈ es, Input e) : Ready es :=
  fun _ mem => bound (v _ (cred_mem mem))

variable {s t : State} {e : Event} {es : List Event}

theorem domain {s : CredDomainBook.State} {e : CredDomainBook.Event}
    (base : ∀ id r, s.rows id = some r → DomainFits r) (v : Input (.domain e)) :
    ∀ id r, (CredDomainBook.step s e).rows id = some r → DomainFits r := by
  intro id r hit
  by_cases same : id = CredDomainBook.target e
  · subst id
    by_cases yes : CredDomainBook.retained s e = true
    · rw [(CredDomainBook.selected yes).1] at hit
      cases kind : e.action with
      | set x issuer =>
        obtain ⟨a,n,p⟩ := v x issuer kind
        simp only [CredDomainBook.result,kind] at hit
        have valid := (CredEncoding.domain (d := ⟨0,0,0,r⟩)
          (base _) a n p (CredDomainBook.set_success yes kind) hit
          (show 0 < 256^4 by decide) (show 0 < 256^4 by decide)
          (show 0 < 256^32 by decide)).1
        obtain ⟨_,num,_,pg,_,own,sp,_⟩ := valid
        exact ⟨num,pg,own,sp⟩
      | erase index account =>
        have ok := (CredDomainBook.retained_iff.mp yes).2.2
        simp only [CredDomainBook.result,kind] at ok hit
        rw [CredDomain.removed ok] at hit
        contradiction
    · simp only [CredDomainBook.step,if_neg yes] at hit
      exact base _ _ hit
  · rw [(CredDomainBook.frame _ _ same).1] at hit
    exact base _ _ hit

theorem preserved (ok : Supported s) (lim : Limits s) (v : Input e) (done : step s e = some t) :
    Limits t := by
  cases e with
  | credential z =>
    cases h : CredBook.step s.credentials z with
    | none => simp [step,h] at done
    | some next =>
      simp [step,h] at done
      subst t
      refine ⟨?_,lim.2⟩
      intro k
      rcases CredBook.one_iff.mp h with ⟨_,rfl⟩ | ⟨out,kept,rfl⟩
      · exact lim.1 _
      by_cases same : k = CredBook.slot z
      · subst k
        simp only [CredBook.write,if_true]
        exact CredEncoding.retained_fit v (lim.1 _) (ok.1 _).1 (CredBook.submitted kept).2.2
      · simp only [CredBook.write,if_neg same]
        exact lim.1 _
  | domain z =>
    simp [step] at done
    subst t
    exact ⟨lim.1,domain lim.2 v⟩

theorem once (ok : Supported s) (v : Input e) (done : step s e = some t) : Supported t := by
  have fit : ∀ y ∈ [e], Input y := by simpa
  apply CredAccess.preserved ok (ready fit)
  simp only [run,done,Option.some_bind]

theorem history (ok : Supported s) (lim : Limits s) (v : ∀ e ∈ es, Input e)
    (done : run s es = some t) : Supported t ∧ Limits t := by
  induction es generalizing s with
  | nil =>
    rw [run] at done
    cases done
    exact ⟨ok,lim⟩
  | cons e es ih =>
    obtain ⟨next,one,tail⟩ := Option.bind_eq_some.mp done
    have head := v e List.mem_cons_self
    exact ih (once ok head one) (preserved ok lim head one)
      (fun y hy => v _ (List.mem_cons_of_mem _ hy)) tail

theorem writable {m : Meta} (ok : Supported s) (lim : Limits s) (w : Words m) (k : Slot) :
    CanWrite m s k := by
  intro val hit
  cases k with
  | inl key =>
    cases eq : s.credentials.rows key with
    | none => simp [cell,eq] at hit
    | some r =>
      rw [cell,eq] at hit
      cases hit
      obtain ⟨_,b,c,d,_,u,kind,g,h,i⟩ := lim.1 key r eq
      exact ⟨w.2.1,b,c,d,w.2.2,u,kind,g,h,i⟩
  | inr id =>
    cases eq : s.domains.rows id with
    | none => simp [cell,eq] at hit
    | some r =>
      rw [cell,eq] at hit
      cases hit
      exact CredEncoding.stored (d := CredStore.domain m r) (lim.2 _ _ eq)
        (CredDomainBook.stored ok.2 eq) w.1 w.2.1 w.2.2

theorem from_start {m : Meta} (v : ∀ e ∈ es, Input e)
    (done : run initial es = some t) (w : Words m) (k : Slot) : CanWrite m t k := by
  obtain ⟨ok,lim⟩ := history initial_ok initial_limits v done
  exact writable ok lim w k

theorem roundtrip {m : Meta} (v : ∀ e ∈ es, Input e)
    (done : run initial es = some t) (w : Words m) (k : Slot) :
    ((cell t k).map (CredStore.encode m)).bind (CredStore.decode k) = cell t k :=
  CredStore.roundtrip (CredAccess.from_start (ready v) done) (from_start v done w k)

end XRPL.CredBounds
