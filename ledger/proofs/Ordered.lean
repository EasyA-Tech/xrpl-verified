import Seal
import Indexed

/- Recover committed receipt order and balance effects from an indexed
   transaction tree. No assumption of a collision-free hash globally. -/
namespace XRPL.Ordered
open Settlement SHAMap Pipeline TxMap Seal
open scoped Classical
noncomputable section

variable {e : Policy} {s t u v : State} {r q : Receipt} {rs qs : List Receipt}
  {h : Hash} {m n : Meta} {x y : Tree}

def paid : Receipt → Bool
  | .paid _ => true
  | .charged _ _ => false

def event (r : Receipt) := (packet r, paid r)

/-- The same packet and the same branch at a common parent determine
    the actual fee and next state, even for a capped fee. -/
theorem same_commit {bs cs : List Nat} (a : Commit e s bs r u) (b : Commit e s cs q v)
    (same : event r = event q) : r = q ∧ u = v := by
  obtain ⟨p,kind⟩ := Prod.mk.inj same
  have wire := (accepted a).1.trans ((congrArg PaymentPacket.encode p).trans (accepted b).1.symm)
  subst cs
  cases a with
  | @paid pa ua x y ha =>
    cases b with
    | charged hb => contradiction
    | @paid pb ub z w hb =>
      have left : step e s bs = some (pa,u) := (step_iff ..).mpr ⟨x,y,ha⟩
      have right : step e s bs = some (pb,v) := (step_iff ..).mpr ⟨z,w,hb⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
      exact ⟨rfl,rfl⟩
  | @charged outA x ha =>
    cases b with
    | paid hb => contradiction
    | @charged outB z hb =>
      have left : FeeOnly.reset e ⟨s,s⟩ bs none = some outA :=
        FeeOnly.reset_iff.mpr ⟨x,ha,Or.inl rfl⟩
      have right : FeeOnly.reset e ⟨s,s⟩ bs none = some outB :=
        FeeOnly.reset_iff.mpr ⟨z,hb,Or.inl rfl⟩
      obtain rfl := Option.some.inj (left.symm.trans right)
      exact ⟨rfl,rfl⟩

theorem same_chain (a : Chain e s rs u) (b : Chain e s qs v)
    (same : rs.map event = qs.map event) : rs = qs ∧ u = v := by
  induction a generalizing qs v with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at same
  | cons ha _ ih =>
    cases b with
    | nil => simp at same
    | cons hb tail =>
      obtain ⟨first,rest⟩ := List.cons.inj same
      obtain ⟨rfl,rfl⟩ := same_commit ha hb first
      obtain ⟨rfl,rfl⟩ := ih tail rest
      exact ⟨rfl,rfl⟩

/-- An index and success marker tied to each committed receipt.
    The structure of the affected-node body remains external. -/
def Faithful (m : Meta) (rs : List Receipt) : Prop :=
  ∀ (i : Nat) r, rs[i]? = some r → i < 2^32 ∧
    ∃ code body, code < 256 ∧ (paid r = true ↔ code = 0) ∧ m r = Metadata.encode i code body

theorem match_at {i j : Nat} (fa : Faithful m rs) (fb : Faithful n qs)
    (li : rs[i]? = some r) (rj : qs[j]? = some q)
    (same : m r = n q) : i = j ∧ paid r = paid q := by
  obtain ⟨hi,a,x,ha,goodA,mr⟩ := fa i r li
  obtain ⟨hj,b,y,hb,goodB,nq⟩ := fb j q rj
  obtain ⟨rfl,rfl,_⟩ := Metadata.injective hi hj ha hb (mr.symm.trans (same.trans nq))
  exact ⟨rfl,Bool.eq_iff_iff.mpr (goodA.trans goodB.symm)⟩

def view (m : Meta) (r : Receipt) := (event r,m r)

theorem lookup {i : Nat} (a : Built h m rs x) (b : Built h n qs x)
    (fa : Faithful m rs) (fb : Faithful n qs) (li : rs[i]? = some r) :
    (qs.map (view n))[i]? = some (view m r) := by
  obtain ⟨q,hq,p,md⟩ := TxMap.same_map a b (List.mem_of_getElem? li)
  obtain ⟨j,rj⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨rfl,kind⟩ := match_at fa fb li rj md
  rw [List.getElem?_map,rj]
  simp [view,event,p,md,kind]

theorem same_order (a : Built h m rs x) (b : Built h n qs x)
    (fa : Faithful m rs) (fb : Faithful n qs) :
    rs.map (view m) = qs.map (view n) := by
  apply List.ext_getElem?
  intro i
  cases li : rs[i]? with
  | some r => rw [List.getElem?_map,li,lookup a b fa fb li]; rfl
  | none =>
    cases ri : qs[i]? with
    | some q =>
      have bad := lookup b a fb fa ri
      simp [li] at bad
    | none => simp [li,ri]

theorem justified {result : Receipt → Nat} {body : Meta}
    (nd : (rs.map wire).Nodup) (data : Indexed.Inputs rs result body) :
    Faithful (Indexed.metadata rs result body) rs := by
  intro i r hit
  obtain ⟨bound,allowed,_,eq,_⟩ := Indexed.indexed_entry (Indexed.distinct_packets nd) data hit
  refine ⟨bound,result r,body r,Indexed.code_byte allowed,?_,eq⟩
  cases r <;> simp [paid,Indexed.Allowed] at allowed ⊢ <;> omega

theorem equal_roots (a : Built h m rs x) (b : Built h n qs y)
    (fa : Faithful m rs) (fb : Faithful n qs)
    (same : root (txHash h) x = root (txHash h) y)
    (safe : ∀ k, ¬txRootException h x y k) :
    rs.map event = qs.map event ∧ rs.map m = qs.map n := by
  have eq : x = y := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨k,issue⟩ := different_maps a.ok b.ok diff same
    exact safe k issue
  subst y
  have law := same_order a b fa fb
  constructor
  · simpa [List.map_map,Function.comp_def,view] using congrArg (List.map Prod.fst) law
  · simpa [List.map_map,Function.comp_def,view] using congrArg (List.map Prod.snd) law

theorem committed (a : Built h m rs x) (b : Built h n qs y)
    (fa : Faithful m rs) (fb : Faithful n qs) (left : Chain e s rs u) (right : Chain e s qs v)
    (same : root (txHash h) x = root (txHash h) y)
    (safe : ∀ k, ¬txRootException h x y k) :
    rs = qs ∧ u = v ∧ rs.map m = qs.map n := by
  obtain ⟨events,meta⟩ := equal_roots a b fa fb same safe
  obtain ⟨receipts,post⟩ := same_chain left right events
  exact ⟨receipts,post,meta⟩

/-- The transaction list and all actual charges can be recovered up to
    equality by two observers using the same policy, even if their candidate
    attempts and decisions on excluded transactions differ. -/
theorem observed {V : Type} {f : Ancestry.Family V} {a c : Ancestry.Cert V} {i : Nat}
    {b d : Block} {clock tick : Timing} {xs ys : List Closure.Item}
    {edits other : List Mutation.Edit}
    (ev : Ancestry.Evidence f) (rules : Ancestry.Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i+1 ≤ a.height)
    (left : Sealed e f.h m (a.ledger i) clock s xs rs u edits b)
    (right : Sealed e f.h n (c.ledger i) tick t ys qs v other d)
    (hb : a.ledger (i+1) = b.header) (hd : c.ledger (i+1) = d.header)
    (fa : Faithful m rs) (fb : Faithful n qs)
    (start : ∀ k, ¬History.ExceptionOn f.h s t k)
    (finish : ∀ k, ¬History.ExceptionOn f.h b.state d.state k)
    (safe : ∀ k, ¬txRootException f.h b.tx d.tx k) :
    rs = qs ∧ u = v ∧ rs.map m = qs.map n ∧ b.state = d.state ∧
    b.header = d.header ∧ rs.map fee = qs.map fee := by
  obtain rfl := History.historical_state ev rules oc later pos (by omega)
    left.origin right.origin start
  have eq := (Ancestry.cross_height ev rules oc later).2 (i+1) (by omega) lim
  rw [hb,hd] at eq
  have tx : root (txHash f.h) b.tx = root (txHash f.h) d.tx := by
    rw [← left.txRoot,← right.txRoot,eq]
  obtain ⟨receipts,post,meta⟩ := committed left.transactions right.transactions fa fb
    left.effects.chain right.effects.chain tx safe
  have states := (Seal.same_header left right eq.symm finish).1
  exact ⟨receipts,post,meta,states,eq.symm,congrArg (List.map fee) receipts⟩

end
end XRPL.Ordered

