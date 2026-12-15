import Pipeline
import Ancestry

/- Bind the initial payment state to a validated ledger, and derive either
   agreement of executions or a concrete state commitment exception. -/
namespace XRPL.History
open SHAMap Mutation Pipeline PaymentPacket AccountJournal Ancestry
open scoped Classical
noncomputable section

structure Represents (h : Hash) (x : Finality.Header) (s : State) : Prop where
  ok : canonical s.tree
  digest : x.state = root h s.tree
  supply : s.supply = (x.drops.val : Int)

def ExceptionOn (h : Hash) (s t : State) (k : Key) : Prop :=
  ∃ x ∈ walk h k 0 s.tree, ∃ y ∈ walk h k 0 t.tree, HashException h x y

variable {e : Policy} {s t u : State} {h : Hash}
  {bs : List Nat} {p : Packet} {ps : List Packet} {inputs : List (List Nat)}

theorem different_states {x : Finality.Header} (hs : Represents h x s)
    (ht : Represents h x t) (diff : s ≠ t) :
    ∃ k, ExceptionOn h s t k := by
  have supply := hs.supply.trans ht.supply.symm
  have trees : s.tree ≠ t.tree := by
    intro same
    apply diff
    cases s; cases t
    exact State.mk.injEq .. |>.mpr ⟨same,supply⟩
  exact distinct_states hs.ok ht.ok trees (hs.digest.symm.trans ht.digest)

theorem starting_state {x : Finality.Header} (hs : Represents h x s)
    (ht : Represents h x t) (free : ∀ k, ¬ExceptionOn h s t k) : s = t := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨k,exc⟩ := different_states hs ht diff
  exact free k exc

variable {V : Type} {f : Family V} {a c : Cert V} {i : Nat}

theorem historical_state (ev : Evidence f) (rules : Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i ≤ a.height)
    (hs : Represents f.h (a.ledger i) s) (ht : Represents f.h (c.ledger i) t)
    (free : ∀ k, ¬ExceptionOn f.h s t k) : s = t := by
  rw [(cross_height ev rules oc later).2 i pos lim] at ht
  exact starting_state hs ht free

/-- Even disagreement over rejection of the same ordered inputs would
    exhibit a hash exception along a distinguishing key in the initial states. -/
theorem disagreement (ev : Evidence f) (rules : Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i ≤ a.height)
    (hs : Represents f.h (a.ledger i) s) (ht : Represents f.h (c.ledger i) t)
    (diff : execute e s inputs ≠ execute e t inputs) :
    ∃ k, ExceptionOn f.h s t k := by
  rw [(cross_height ev rules oc later).2 i pos lim] at ht
  exact different_states hs ht (fun eq => diff (by rw [eq]))

theorem validated_trace (ev : Evidence f) (rules : Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i ≤ a.height)
    (hs : Represents f.h (a.ledger i) s) (ht : Represents f.h (c.ledger i) t)
    (free : ∀ k, ¬ExceptionOn f.h s t k) (codec : CodecOK e)
    (run : execute e s inputs = some (ps,u)) :
    execute e t inputs = some (ps,u) ∧ canonical u.tree ∧
    ps.map PaymentPacket.encode = inputs ∧
    u.supply + (ps.map Packet.fee).sum = ((c.ledger i).drops.val : Int) ∧
    (ps.map fun q => (q.src,q.seq)).Nodup ∧
    ∀ k, verifyProofPath f.h k (root f.h u.tree) (proofFor f.h u.tree k)
       = lookup k 0 u.tree := by
  obtain rfl := historical_state ev rules oc later pos lim hs ht free
  obtain ⟨ok,wire,burn,fresh,_⟩ := Pipeline.trace codec hs.ok run
  exact ⟨run,ok,wire,burn.trans ht.supply,fresh,fun k => complete ..⟩

/-- Nonempty successful traces leave the first sender with strictly higher
    sequence, even when all fees are zero, and even if that sender later
    receives payments or other keys alias its account. -/
theorem first_advanced (codec : CodecOK e) (ok : canonical s.tree)
    (run : execute e s (bs::inputs) = some (ps,u)) :
    ∃ q qs before after, ps = q :: qs ∧ bs = PaymentPacket.encode q ∧
      readAt e s (e.key q.src) = some before ∧ readAt e u (e.key q.src) = some after ∧
      before.sequence = q.seq ∧ q.seq < after.sequence := by
  obtain ⟨q,v,qs,x,y,app,tail,rfl⟩ := (execute_cons ..).mp run
  obtain ⟨cv,src,_⟩ := effects codec ok app
  obtain ⟨_,_,_,_,bound⟩ := Pipeline.trace codec cv tail
  obtain ⟨last,hf,mono,_⟩ := bound _ _ src
  obtain ⟨_,_,_,_,seq,inc,_⟩ := receipt app
  exact ⟨q,qs,x,last,rfl,app.wire,app.source,hf,seq.symm,by omega⟩

theorem trace_root_exception (codec : CodecOK e) (ok : canonical s.tree)
    (run : execute e s (bs::inputs) = some (ps,u))
    (same : root h s.tree = root h u.tree) :
    ∃ q qs, ps = q :: qs ∧ ExceptionOn h s u (e.key q.src) := by
  obtain ⟨q,qs,x,y,rfl,_,hx,hy,seq,gt⟩ := first_advanced codec ok run
  refine ⟨q,qs,rfl,binding_reduction same ?_⟩
  intro equal
  unfold readAt at hx hy
  rw [equal,hy] at hx
  obtain rfl := Option.some.inj hx
  omega

theorem cannot_restart (codec : CodecOK e) (ok : canonical s.tree)
    (run : execute e s (bs::inputs) = some (ps,u)) : step e u bs = none := by
  obtain ⟨q,v,qs,x,y,app,_,qeq⟩ := (execute_cons ..).mp run
  obtain ⟨p,tail,_,after,eq,_,_,ha,_,gt⟩ := first_advanced codec ok run
  have same : p = q := (List.cons.inj (eq.symm.trans qeq)).1
  subst q
  cases hstep : step e u bs with
  | none => rfl
  | some pair =>
    obtain ⟨r,w⟩ := pair
    obtain ⟨a',_,again⟩ := (step_iff ..).mp hstep
    have rEq := PaymentPacket.encode_injective app.valid again.valid
      (app.wire.symm.trans again.wire)
    subst r
    obtain rfl := Option.some.inj (ha.symm.trans again.source)
    have e' := (receipt again).2.2.2.2.1
    omega

end
end XRPL.History

