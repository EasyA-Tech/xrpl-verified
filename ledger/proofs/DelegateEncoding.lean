import DelegateBook
import DelegateKey

/-! Finite DelegateSet histories preserve canonical encodability at every key. -/
namespace XRPL.DelegateEncoding
open DelegateSet
open DelegateBook (Event State empty step slot result run)
open DelegateRecord (Record Valid pair)

def FitsEvent (e : Event) : Prop :=
  DelegateKey.Fits (slot e) ∧ e.facts.ownerPage.getD 0 < 256^8 ∧
  e.facts.destinationPage.getD 0 < 256^8 ∧ e.facts.sponsor.getD 0 < 256^20

def FitsRow (a : Row) : Prop :=
  DelegateKey.Fits (pair a) ∧ a.ownerPage < 256^8 ∧
  a.destinationPage.getD 0 < 256^8 ∧ a.sponsor.getD 0 < 256^20

def FitsState (s : State) := ∀ k a, s k = some a → FitsRow a

variable {s : State} {e : Event} {es : List Event} {a : Row}
    {k : Key} {flags seq id : Nat}

theorem value_fits {r : Activation.Rules} {v : Nat}
    (ok : DelegateRegistry.delegable r v = true) : v < 256^4 := by
  rcases DelegateRegistry.delegable_iff.mp ok with ⟨kind,h,rfl,_⟩ | ⟨kind,h,_⟩
  · have small := (DelegateRegistry.declarations.1 _ h).2
    omega
  · obtain ⟨p,hp,rfl,_⟩ := DelegateRegistry.target_iff.mp h
    exact (DelegateRegistry.declarations.2 _ hp).2.1

theorem effect_fits (event : FitsEvent e) (base : FitsState s)
    (hit : (result s e).row = some a) : FitsRow a := by
  have h : Effect e.x e.facts (s (slot e)) (result s e) := DelegateDispatch.dispatch_effect
  have old := base (slot e)
  generalize result s e = z at h hit
  generalize s (slot e) = prior at h old
  cases h with
  | failed => exact old _ hit
  | created p q _ pages _ =>
    cases hit
    obtain ⟨keyFits,owner,dest,sponsor⟩ := event
    rw [pages.1] at owner
    rw [pages.2] at dest
    exact ⟨keyFits,owner,dest,sponsor⟩
  | updated b _ =>
    cases hit
    exact old b rfl
  | deleted => contradiction

theorem step_fits (event : FitsEvent e) (base : FitsState s) : FitsState (step s e) := by
  intro k a h
  unfold step at h
  split at h
  · exact effect_fits event base h
  · exact base k a h

theorem history (fit : ∀ item ∈ es, FitsEvent item) (base : FitsState s) :
    FitsState (run s es) := by
  induction es generalizing s with
  | nil => exact base
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp fit
    exact ih rest (step_fits first base)

theorem valid (fit : ∀ item ∈ es, FitsEvent item) (present : run empty es k = some a)
    (fl : flags < 256^4) (prev : seq < 256^4) (hash : id < 256^32) :
    Valid ⟨flags,seq,id,a⟩ ∧ pair a = k := by
  have start : FitsState empty := by simp [FitsState,empty]
  obtain ⟨key,owner,dest,sponsor⟩ := history fit start k a present
  obtain ⟨placed,well⟩ := DelegateBook.history DelegateBook.fresh es k
  obtain ⟨_,nonempty,len,_,prior,ok⟩ := well a present
  exact ⟨⟨fl,prev,hash,owner,dest,key.1,key.2,sponsor,
    List.length_pos_iff.mpr nonempty,len,fun v h => value_fits (ok v h)⟩,placed a present⟩

theorem retained (fit : ∀ item ∈ es, FitsEvent item) (present : run empty es k = some a)
    (fl : flags < 256^4) (prev : seq < 256^4) (hash : id < 256^32) :
    let record : Record := ⟨flags,seq,id,a⟩
    DelegateKey.readInput (DelegateKey.input k) = some k ∧
    DelegateKey.decodeFor k (DelegateKey.payload record) = some record := by
  obtain ⟨v,p⟩ := valid fit present fl prev hash
  exact ⟨DelegateKey.input_ok (p ▸ DelegateKey.fits v),DelegateKey.decodeFor_iff.mpr ⟨v,p,rfl⟩⟩


end XRPL.DelegateEncoding
