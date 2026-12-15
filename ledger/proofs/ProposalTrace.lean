import ProposalPolicy

/-! No ticket can be consumed twice in a segment without issuance.
    Cancellation removes a reservation without consuming the ticket. -/
namespace XRPL.ProposalTrace

open ProposalPolicy ProposalBook ProposalHelpers

def run (c : Config) (s : State) (es : List Event) := es.foldl (step c) s

def spent (c : Config) (s : State) : List Event → List Ticket
  | [] => []
  | e::es =>
    let rest := spent c (step c s e) es
    if (decision c s e).any Effect.consumed then slot e :: rest else rest

def NoRelease (c : Config) (s : State) (k : Ticket) : List Event → Prop
  | [] => True
  | e::es =>
    (slot e = k → decision c s e ≠ none → (∀ u, e.action ≠ .cancel u) ∧
      (∀ w pass f, e.action ≠ .consume (.sweep w) pass f)) ∧
    NoRelease c (step c s e) k es

variable {s : State} {c : Config} {k : Ticket} {e : Event} {q : Row}
    {es : List Event} {r : Effect}

theorem history (ok : Sound s) (c : Config) (es : List Event) : Sound (run c s es) := by
  induction es generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih (preserved ok e)

theorem remaining (c : Config) (s : State) (e : Event) (k : Ticket) :
    (step c s e).tickets k = true ↔
    s.tickets k = true ∧ ¬(k = slot e ∧ (decision c s e).any Effect.consumed = true) := by
  cases h : decision c s e with
  | none => simp [step,h]
  | some r => cases hr : r.consumed <;> simp [step,h,put,hr,and_comm]

theorem initially_available (ok : Sound s) (h : k ∈ spent c s es) : s.tickets k = true := by
  induction es generalizing s with
  | nil => simp [spent] at h
  | cons e es ih =>
    have tail : k ∈ spent c (step c s e) es → s.tickets k = true :=
      fun g => ((remaining c s e k).mp (ih (preserved ok e) g)).1
    rw [spent] at h
    split at h
    · next used =>
      rcases List.mem_cons.mp h with rfl | rest
      · cases eq : decision c s e with
        | none => simp [eq] at used
        | some r => exact (uses_retained ok eq).1
      · exact tail rest
    · exact tail h

theorem unique (ok : Sound s) (c : Config) (es : List Event) : (spent c s es).Nodup := by
  induction es generalizing s with
  | nil => simp [spent]
  | cons e es ih =>
    have tail := ih (preserved (c := c) ok e)
    rw [spent]
    split
    · next used =>
      refine List.nodup_cons.mpr ⟨?_,tail⟩
      intro hit
      exact ((remaining _ _ _ _).mp (initially_available (preserved ok e) hit)).2 ⟨rfl,used⟩
    · exact tail

theorem available (c : Config) (s : State) (es : List Event) (k : Ticket) :
    (run c s es).tickets k = true ↔ s.tickets k = true ∧ k ∉ spent c s es := by
  induction es generalizing s with
  | nil => simp [run,spent]
  | cons e es ih =>
    change (run c (step c s e) es).tickets k = true ↔ _
    rw [ih,remaining,spent]
    split <;> simp_all [and_assoc]

theorem cleared (ok : Sound s) (hit : k ∈ spent c s es) :
    (run c s es).tickets k = false ∧ (run c s es).rows k = none := by
  have bad : (run c s es).tickets k ≠ true := fun g => ((available _ _ _ _).mp g).2 hit
  refine ⟨by cases h : (run c s es).tickets k <;> simp_all,?_⟩
  cases h : (run c s es).rows k with
  | none => rfl
  | some row => exact (bad ((history ok c es) k row h).1).elim

def matchesAt (k : Ticket) (q : Row) : Event → Prop
  | ⟨.consume (.ordinary tx _) _ _,_⟩ => proxy tx = some k ∧ binding q.tx = binding tx
  | _ => False

def matched (c : Config) (s : State) (k : Ticket) (q : Row) : List Event → Prop
  | [] => False
  | e::es =>
    ((decision c s e).any Effect.consumed = true ∧ matchesAt k q e) ∨
    matched c (step c s e) k q es

theorem intact (openRow : s.rows k = some q)
    (g : ∀ u, slot e = k → decision c s e ≠ none → e.action ≠ .cancel u)
    (skip : ¬(k = slot e ∧ (decision c s e).any Effect.consumed = true)) :
    (step c s e).rows k = some q := by
  by_cases hk : k = slot e
  · subst k
    cases d : decision c s e with
    | none => simpa [step,d] using openRow
    | some v =>
      obtain ⟨_,_,a⟩ := decision_iff.mp d
      have no : v.consumed ≠ true := fun y => skip ⟨rfl,by rw [d]; exact y⟩
      rcases e with ⟨act,keep⟩
      cases act with
      | create u =>
        obtain ⟨_,_,_,_,empty,_⟩ := authorized a
        exact False.elim (by simp [slot,Action.slot,empty] at openRow)
      | cancel u => exact (g u rfl (by rw [d]; simp) rfl).elim
      | consume why pass f => exact (no (consume a).2.2.2.1).elim
  · rwa [(frame hk).2]

theorem paired (openRow : s.rows k = some q) (limit : NoRelease c s k es) :
    ((run c s es).rows k = some q ∧ k ∉ spent c s es) ∨
    (matched c s k q es ∧ k ∈ spent c s es) := by
  induction es generalizing s with
  | nil => exact .inl ⟨openRow,by simp [spent]⟩
  | cons e es ih =>
    obtain ⟨restr,tail⟩ := limit
    by_cases hit : k = slot e ∧ (decision c s e).any Effect.consumed = true
    · refine .inr ⟨.inl ⟨hit.2,?_⟩,by rw [spent,if_pos hit.2]; exact List.mem_cons.mpr (.inl hit.1)⟩
      obtain ⟨eq,used⟩ := hit
      cases d : decision c s e with
      | none => simp [d] at used
      | some v =>
        have yes : v.consumed = true := by simpa [d] using used
        have a := (decision_iff.mp d).2.2
        obtain ⟨no,ns⟩ := restr eq.symm (by rw [d]; simp)
        rcases e with ⟨act,keep⟩
        cases act with
        | create u =>
          obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := created.mp a
          contradiction
        | cancel u => exact (no u rfl).elim
        | consume why pass f =>
          cases why with
          | sweep j => exact (ns j pass f rfl).elim
          | ordinary tx n =>
            have allowedTx := (consume a).2.1
            obtain ⟨_,pr,same⟩ := allowed_iff.mp allowedTx
            rw [eq] at openRow
            exact ⟨by rw [eq]; exact pr,same q openRow⟩
    · have keep := intact openRow (fun u h d => (restr h d).1 u) hit
      rcases ih keep tail with ⟨row,away⟩|⟨m,mem⟩
      · refine .inl ⟨row,?_⟩
        rw [spent]
        split
        · next g => exact fun m => (List.mem_cons.mp m).elim (fun h => hit ⟨h,g⟩) away
        · exact away
      · refine .inr ⟨.inr m,?_⟩
        rw [spent]
        split
        · exact List.mem_cons_of_mem _ mem
        · exact mem

end XRPL.ProposalTrace
