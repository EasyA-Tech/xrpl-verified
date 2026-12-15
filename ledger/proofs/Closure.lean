import History
import Routing

/- Ordered, state-dependent decisions before sealing a payment-only ledger.
   Out-of-scope dispatch fails the entire projection. An actual decision to
   exclude continues with unchanged state and leaves no receipt. -/
namespace XRPL.Closure
open SHAMap Pipeline AccountJournal Settlement Routing History
open scoped Classical
noncomputable section

structure Item where
  bytes : List Nat
  observations : Flags

def schedule (e : Policy) (s : State) : List Item → Option (List Attempt)
  | [] => some []
  | x :: xs => do
    let d ← dispatch e s x.bytes x.observations
    let job := routed x.bytes d s
    let next := ((attempt e s job).map Prod.snd).getD s
    let rest ← schedule e next xs
    some (job :: rest)

def run (e : Policy) (s : State) (items : List Item) :=
  (schedule e s items).map (settle e s)

variable {e : Policy} {s t u : State} {xs : List Item} {rs : List Receipt}

theorem schedules_bytes {jobs : List Attempt} (h : schedule e s xs = some jobs) :
    jobs.map Attempt.bytes = xs.map Item.bytes := by
  induction xs generalizing s jobs with
  | nil =>
    simp [schedule] at h
    simp [h]
  | cons x xs ih =>
    simp only [schedule,Option.bind_eq_bind,Option.bind_eq_some,Option.some.injEq] at h
    obtain ⟨d,_,ys,next,rfl⟩ := h
    rw [List.map_cons,ih next]
    rfl

theorem outside {x : Item} (missing : dispatch e s x.bytes x.observations = none) :
    run e s (x::xs) = none := by simp [run,schedule,missing]

theorem excluded {x : Item} {code : Int} {n : Nat}
    (drop : dispatch e s x.bytes x.observations = some (.exclude code n)) :
    run e s (x::xs) = run e s xs := by
  have no : attempt e s (routed x.bytes (.exclude code n) s) = none := rfl
  simp only [run,schedule,drop,Option.bind_eq_bind,Option.some_bind,no,
    Option.map_none,Option.getD_none]
  cases hs : schedule e s xs <;> simp [hs,settle,no]

theorem included {x : Item} {d : Decision} {r : Receipt}
    (dec : dispatch e s x.bytes x.observations = some d)
    (ap : attempt e s (routed x.bytes d s) = some (r,t)) :
    run e s (x::xs) = (run e t xs).map fun out => (r::out.1,out.2) := by
  simp only [run,schedule,dec,Option.bind_eq_bind,Option.some_bind,ap,
    Option.map_some,Option.getD_some]
  cases hs : schedule e t xs <;> simp [hs,settle,ap]

theorem applied_iff {x : Item} {d : Decision}
    (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (dec : dispatch e s x.bytes x.observations = some d) :
    d.applied = true ↔ ∃ r v, attempt e s (routed x.bytes d s) = some (r,v) ∧
      Commit e s x.bytes r v := by
  obtain ⟨p,a,b,h,rfl⟩ := (dispatch_iff ..).mp dec
  have law := (routed_commit codec ok h x.observations s).2.2
  simp only [runBytes,dec,Option.bind_some] at law
  rw [(contract ..).2.1]
  exact law.symm

theorem chain_of_run (hr : run e s xs = some (rs,u)) :
    Chain e s rs u ∧ (rs.map wire).Sublist (xs.map Item.bytes) := by
  obtain ⟨jobs,plan,done⟩ := Option.map_eq_some.mp hr
  obtain ⟨chain,sub⟩ := settled done
  exact ⟨chain,by rw [← schedules_bytes plan]; exact sub⟩

structure Checked (e : Policy) (s : State) (xs : List Item) (rs : List Receipt) (u : State) : Prop where
  chain : Chain e s rs u
  ok : Mutation.canonical u.tree
  included : (rs.map wire).Sublist (xs.map Item.bytes)
  distinct : (rs.map wire).Nodup
  fresh : (rs.map (token e)).Nodup
  burn : u.supply + (rs.map fee).sum = s.supply
  upper : (rs.map fee).sum ≤ (rs.map fun r => (packet r).fee).sum
  total : Roster.total e u (affected e rs) + (rs.map fee).sum = Roster.total e s (affected e rs)
  every : ∀ r ∈ rs, PaymentPacket.Valid (packet r) ∧
    e.verify (packet r).key (packet r).sig (PaymentPacket.signingBytes (packet r)) = true

theorem every_receipt (chain : Chain e s rs u) :
    ∀ r ∈ rs, PaymentPacket.Valid (packet r) ∧
    e.verify (packet r).key (packet r).sig (PaymentPacket.signingBytes (packet r)) = true := by
  induction chain with
  | nil _ => simp
  | cons one _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ⟨(accepted one).2.1,(accepted one).2.2.1⟩
    exact ih _ rest

theorem checked (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (hr : run e s xs = some (rs,u)) : Checked e s xs rs u := by
  obtain ⟨chain,sub⟩ := chain_of_run hr
  obtain ⟨cu,nd,_⟩ := sequences codec ok chain
  obtain ⟨_,le,burn,_⟩ := fees chain
  exact ⟨chain,cu,sub,unique_wire codec ok chain,nd,burn,le,
         affected_conserve codec ok chain,every_receipt chain⟩

theorem origin_advance {r : Receipt} (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (hr : run e s xs = some (r::rs,u)) :
    seqNo e s (source e r) = (packet r).seq ∧
    (packet r).seq < seqNo e u (source e r) := by
  have c := (chain_of_run hr).1
  have inc := ((sequences codec ok c).2.2 (source e r)).1
  cases c with
  | cons first _ =>
    have init := (advance codec ok first).1
    refine ⟨init,?_⟩
    rw [inc,init,List.map_cons,List.sum_cons]
    simp [consumes]
    omega

theorem change {r : Receipt} {h : Hash}
    (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (hr : run e s xs = some (r::rs,u))
    (same : root h s.tree = root h u.tree) : ExceptionOn h s u (source e r) := by
  have higher := origin_advance codec ok hr
  refine binding_reduction same ?_
  intro eq
  simp only [seqNo,readAt,eq] at higher
  omega

theorem historical_run {V : Type} {f : Ancestry.Family V} {a c : Ancestry.Cert V} {i : Nat}
    (ev : Ancestry.Evidence f) (rules : Ancestry.Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i ≤ a.height)
    (hs : Represents f.h (a.ledger i) s) (ht : Represents f.h (c.ledger i) t)
    (free : ∀ k, ¬ExceptionOn f.h s t k) (codec : CodecOK e)
    (hr : run e s xs = some (rs,u)) :
    run e t xs = some (rs,u) ∧ Checked e t xs rs u ∧
    u.supply + (rs.map fee).sum = ((c.ledger i).drops.val : Int) := by
  obtain rfl := historical_state ev rules oc later pos lim hs ht free
  have result := checked codec hs.ok hr
  exact ⟨hr,result,result.burn.trans ht.supply⟩

end
end XRPL.Closure

