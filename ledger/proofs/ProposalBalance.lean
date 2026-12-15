import ProposalTrace

/-! For each ticket, reconcile every proposed reserve charge and release,
    allocated to a selected owner or reserve sponsor. -/
namespace XRPL.ProposalBalance
open ProposalHelpers ProposalBook ProposalPolicy ProposalTrace

def units (p : Row → Bool) : Option Row → Int
  | none => 0
  | some q => if p q then proposalOwnerCount q.tx else 0

def effect (p : Row → Bool) (old : Option Row) (r : Effect) : Int :=
  if (r.row <|> old).any p then r.delta else 0

def line (p : Row → Bool) (c : Config) (s : State) (e : Event) : Int :=
  match decision c s e with
  | none => 0
  | some r => effect p (s.rows (slot e)) r

def journal (p : Row → Bool) (c : Config) (s : State) : List Event → Int
  | [] => 0
  | e::es => line p c s e + journal p c (step c s e) es

def total (p : Row → Bool) (s : State) (ks : List Ticket) :=
  (ks.map (fun k => units p (s.rows k))).sum

def onOwner (a : Nat) (q : Row) := q.owner == a
def sponsored (a : Nat) (q : Row) := q.owner == a && q.sponsor.isSome
def sponsoring (a : Nat) (q : Row) := q.sponsor == some a
def payer (a : Nat) (q : Row) := q.sponsor.getD q.owner == a

variable {s : State} {c : Config} {e : Event} {r : Effect} {act : Action}
    {es : List Event} {ks : List Ticket} {q : Row}

theorem split (a : Nat) (q : Option Row) :
    units (payer a) q = units (onOwner a) q - units (sponsored a) q + units (sponsoring a) q := by
  cases q with
  | none => rfl
  | some row =>
    cases h : row.sponsor with
    | none => simp [units,payer,onOwner,sponsored,sponsoring,h]
    | some b => simp [units,payer,onOwner,sponsored,sponsoring,h]

theorem one (p : Row → Bool) (g : attempt c s act = some r) :
    units p r.row = units p (s.rows act.slot) + effect p (s.rows act.slot) r := by
  cases act with
  | create u =>
    have empty := (authorized g).2.2.2.2.1
    obtain ⟨_,_,_,_,page,_,rfl⟩ := created.mp g
    cases teste : p (ProposalApply.newRow u.tx u.facts page) <;>
      simp [Action.slot,units,effect,empty,teste,ProposalApply.newRow] at *
  | cancel b =>
    obtain ⟨_,row,eq,_,rfl⟩ := cancellation g
    cases a : p row <;> simp [Action.slot,units,effect,eq,a] <;> omega
  | consume why ticket f =>
    obtain ⟨_,_,_,_,gone,delta⟩ := consume g
    cases eq : s.rows why.slot with
    | none => simp [Action.slot,units,effect,gone,eq]
    | some row => cases a : p row <;> simp [Action.slot,units,effect,gone,delta,eq,a] <;> omega

theorem exact (p : Row → Bool) (c : Config) (s : State) (e : Event) :
    units p ((step c s e).rows (slot e)) = units p (s.rows (slot e)) + line p c s e := by
  cases h : decision c s e with
  | none => simp [step,h,line]
  | some r =>
    simp only [step,put,h,line,if_true]
    exact one p (decision_iff.mp h).2.2

theorem away (p : Row → Bool) (c : Config) (s : State) (h : slot e ∉ ks) :
    total p (step c s e) ks = total p s ks := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro k mem
  have ne : k ≠ slot e := by intro eq; exact h (eq ▸ mem)
  rw [(frame ne).2]

theorem sum_step (p : Row → Bool) (c : Config) (s : State) (nd : ks.Nodup) (m : slot e ∈ ks) :
    total p (step c s e) ks = total p s ks + line p c s e := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨abs,unique⟩ := List.nodup_cons.mp nd
    have plus (v : State) : total p v (k::ks) = units p (v.rows k) + total p v ks := by
      simp [total]
    rw [plus,plus]
    rcases List.mem_cons.mp m with eq | tail
    · subst k
      rw [away p c s abs, exact]
      omega
    · have ne : k ≠ slot e := by intro eq; exact abs (eq.symm ▸ tail)
      rw [(frame ne).2,ih unique tail,Int.add_assoc]

theorem balance (p : Row → Bool) (c : Config) (s : State) (nd : ks.Nodup)
    (cover : ∀ e ∈ es, slot e ∈ ks) :
    total p (run c s es) ks = total p s ks + journal p c s es := by
  induction es generalizing s with
  | nil => simp [run,journal]
  | cons e es ih =>
    change total p (run c (step c s e) es) ks = _
    rw [ih _ (fun x m => cover x (List.mem_cons_of_mem _ m)),
      sum_step p c s nd (cover e (by simp)),journal,Int.add_assoc]

end XRPL.ProposalBalance
