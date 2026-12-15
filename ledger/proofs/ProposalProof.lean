import ProposalBalance
import ProposalJournal

/-! Combine single use, reservation lifetime, payer accounting and protection
    of the normalized transaction for any number of retained or failed attempts. -/
namespace XRPL.ProposalProof

open ProposalHelpers ProposalBook ProposalBalance ProposalPolicy ProposalTrace

variable {s : State} {c : Config} {k : Ticket} {es : List Event} {ks : List Ticket}
    {q : Row}

theorem total_split (s : State) (a : Nat) (ks : List Ticket) :
    total (payer a) s ks = total (onOwner a) s ks - total (sponsored a) s ks +
      total (sponsoring a) s ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ProposalBalance.split]
    omega

theorem reserve_sponsors (c : Config) (s : State) (a : Nat) (nd : ks.Nodup)
    (cover : ∀ e ∈ es, slot e ∈ ks) :
    journal (payer a) c s es =
      journal (onOwner a) c s es - journal (sponsored a) c s es + journal (sponsoring a) c s es := by
  have eq := total_split (run c s es) a ks
  rw [balance _ _ _ nd cover, balance _ _ _ nd cover, balance _ _ _ nd cover,
    balance _ _ _ nd cover, total_split] at eq
  omega

theorem identified (matchFound : matched c s k q es) :
    ∃ tx n pass f, ⟨.consume (.ordinary tx n) pass f,true⟩ ∈ es ∧
      proxy tx = some k ∧ binding q.tx = binding tx := by
  induction es generalizing s with
  | nil => contradiction
  | cons e es ih =>
    rcases matchFound with ⟨used,same⟩|hit
    · cases d : decision c s e with
      | none => simp [d] at used
      | some r =>
        have kept := (decision_iff.mp d).2.1
        rcases e with ⟨act,b⟩
        change b = true at kept
        subst b
        cases act with
        | create _ | cancel _ => contradiction
        | consume why pass f =>
          cases why with
          | sweep _ => contradiction
          | ordinary tx n => exact ⟨tx,n,pass,f,List.mem_cons_self,same⟩
    · obtain ⟨tx,n,b,f,mem,law⟩ := ih hit
      exact ⟨tx,n,b,f,List.mem_cons_of_mem _ mem,law⟩

def Protected (c : Config) (s : State) (es : List Event) :=
  ∀ k q, s.rows k = some q → NoRelease c s k es →
    ((run c s es).rows k = some q ∧ (run c s es).tickets k = true) ∨
    (matched c s k q es ∧ (run c s es).rows k = none ∧ (run c s es).tickets k = false ∧
      ∃ tx n pass f, ⟨.consume (.ordinary tx n) pass f,true⟩ ∈ es ∧
        proxy tx = some k ∧ binding q.tx = binding tx)

theorem combined (ok : Sound s) (c : Config) (nd : ks.Nodup)
    (cover : ∀ e ∈ es, slot e ∈ ks) :
    Sound (run c s es) ∧ (spent c s es).Nodup ∧ Protected c s es ∧
    (∀ k, k ∈ spent c s es → s.tickets k = true ∧ (run c s es).tickets k = false ∧
      (run c s es).rows k = none) ∧
    (∀ p, total p (run c s es) ks = total p s ks + journal p c s es) ∧
    (∀ a, journal (payer a) c s es = journal (onOwner a) c s es -
      journal (sponsored a) c s es + journal (sponsoring a) c s es) := by
  refine ⟨history ok c es, unique ok c es, ?_,
    fun _ m => ⟨initially_available ok m,cleared ok m⟩, fun p => balance p c s nd cover,
    fun a => reserve_sponsors c s a nd cover⟩
  intro k q g no
  rcases paired g no with ⟨row,free⟩|⟨m,used⟩
  · exact .inl ⟨row,(available c s es k).mpr ⟨(ok k q g).1,free⟩⟩
  · have endState := cleared ok used
    exact .inr ⟨m,endState.2,endState.1,identified m⟩

theorem normalized {decodeInner : List ProposalPayload.Part → List (Option Nat)}
    {reader : ProposalPayload.Reader}
    (initial : s.rows k = some q)
    (well : ProposalPayload.WellFormed decodeInner reader q.tx)
    (framed : ∀ tx n pass f, ⟨.consume (.ordinary tx n) pass f,true⟩ ∈ es →
      proxy tx = some k → ProposalPayload.WellFormed decodeInner reader tx)
    (protectedRow : NoRelease c s k es) (hit : k ∈ spent c s es) :
    ∃ tx n pass f, ⟨.consume (.ordinary tx n) pass f,true⟩ ∈ es ∧
      proxy tx = some k ∧ ProposalPayload.blob q.tx = ProposalPayload.blob tx := by
  rcases paired initial protectedRow with ⟨_,no⟩|⟨m,_⟩
  · exact (no hit).elim
  obtain ⟨tx,n,pass,f,mem,used,b⟩ := identified m
  exact ⟨tx,n,pass,f,mem,used,(ProposalPayload.blob_iff well (framed _ _ _ _ mem used)).mpr
    (decide_eq_true b)⟩

theorem preserved_until_used (initial : s.rows k = some q) (limit : NoRelease c s k es)
    (present : (run c s es).tickets k = true) : (run c s es).rows k = some q := by
  exact (paired initial limit).elim And.left
    (fun m => (((available _ _ _ _).mp present).2 m.2).elim)

theorem cannot_overwrite {u : Launch} {r : Effect}
    (initial : s.rows (ProposalCreate.key u.tx) = some q) :
    attempt c s (.create u) ≠ some r := by
  intro decision
  have vacant := (authorized decision).2.2.2.2.1
  simp [vacant] at initial

end XRPL.ProposalProof
