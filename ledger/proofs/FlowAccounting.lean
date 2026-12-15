import FlowOutcome

/-! Totals, receipts and ordered cleanup at every completed pass. -/
namespace XRPL.FlowAccounting
open FlowEngine FlowHistory
open FlowRound (Config Context)
open StepTotal (fits)
open BookStep (Amounts)

def tally (fs : List Fill) : Amounts :=
  ⟨(fs.map (fun f => f.quote.amount.pay)).sum,(fs.map (fun f => f.quote.amount.get)).sum⟩

def entered (cfg : Config) (m : Observe) (slots : List Nat) (f : Fill) :=
  f.request.index ∈ slots ∧ f.quote.success = true ∧ 0 < f.quote.amount.get ∧
  f.quote = (m f.request.serial f.request.view).quote f.request ∧
  ∀ n, cfg.terms.limit = some n → f.quote.quality ≤ n ∨ f.quote.near = true

structure Ledger (cfg : Config) (m : Observe) (slots : List Nat) (s : State) : Prop where
  totals : s.totals = tally s.saved
  order : s.saved.Pairwise (fun x y => x.request.serial > y.request.serial)
  serial : ∀ f ∈ s.saved, f.request.serial ≤ s.passes
  fills : ∀ f ∈ s.saved, entered cfg m slots f
  length : s.saved.length ≤ s.passes
  output : fits s.totals.get
  input : cfg.terms.maximum.isSome → fits s.totals.pay
  count : s.considered < 2^32
  clean : s.ledger.permanent.Pairwise (· < ·)
  subset : s.next ⊆ slots

variable {cfg : Config} {m : Observe} {ops : FlowCleanup.Query} {base : Nat}
  {s z : State} {slots : List Nat} {c : Context} {f : Fill}

theorem empty (cfg : Config) (m : Observe) (slots : List Nat) (b : Nat) :
    Ledger cfg m slots (initial b slots) := by
  constructor <;> simp [initial,tally,fits]

theorem plus (s : State) (x : Option Fill) (eq : s.totals = tally s.saved) :
    total s x = tally (x.toList ++ s.saved) := by
  cases x <;> simp [total,eq,tally,StepTotal.plus,Nat.add_comm]

theorem receipt (inc : s.next ⊆ slots) (hit : selected (prepare cfg m s) = some f) :
    entered cfg m slots f ∧ f.request.serial = s.passes + 1 := by
  let a := prepare cfg m s
  obtain ⟨i,best,rfl⟩ := Option.map_eq_some.mp hit
  obtain ⟨mem,yes,pos,price,_⟩ := FlowPriority.selected (c:=a) best
  have active : i ∈ a.active := (FlowPriority.attempted (c:=a)).subset mem
  have slot : i ∈ s.next := StrandSelect.subset (q:=a.market.quality) (l:=cfg.terms.limit) active
  refine ⟨⟨inc slot,yes,pos,rfl,?_⟩,rfl⟩
  intro n lim
  exact (FlowRound.price_iff (c:=a) lim |>.mp price).imp_right And.right

theorem fits_update (old : Ledger cfg m slots s)
    (ok : overflow s (prepare cfg m s) = false) :
    let a := total s (selected (prepare cfg m s))
    fits a.get ∧ (cfg.terms.maximum.isSome → fits a.pay) := by
  let c := prepare cfg m s
  change overflow s c = false at ok
  change fits (total s (selected c)).get ∧ (c.cfg.terms.maximum.isSome → fits (total s (selected c)).pay)
  unfold overflow at ok
  cases h : selected c with
  | none => exact ⟨old.output,old.input⟩
  | some f =>
    simp [h] at ok
    exact ok

theorem booked (old : Ledger cfg m slots s) (h : Step cfg m ops s z) : Ledger cfg m slots z := by
  have sub := (saved_step h).2.2.1
  obtain ⟨_,safe,rfl⟩ := h
  have ok := fits_update old safe
  let c := prepare cfg m s
  let x := selected c
  refine ⟨plus s x old.totals,?_,?_,?_,?_,ok.1,ok.2,
    Nat.mod_lt _ (by decide : 0 < 2^32),?_,List.Subset.trans sub old.subset⟩
  · change (x.toList ++ s.saved).Pairwise _
    cases hit : x with
    | none => exact old.order
    | some a =>
      have eq := (receipt old.subset hit).2
      exact List.pairwise_cons.mpr ⟨fun b hb => Nat.lt_of_le_of_lt (old.serial b hb)
        (by show s.passes < a.request.serial;omega),old.order⟩
  · intro b hb
    change b ∈ x.toList ++ s.saved at hb
    rcases List.mem_append.mp hb with e|e
    · exact Nat.le_of_eq (receipt old.subset (Option.mem_toList.mp e)).2
    exact Nat.le.step (old.serial b e)
  · intro b hb
    change b ∈ x.toList ++ s.saved at hb
    rcases List.mem_append.mp hb with e|e
    · exact (receipt old.subset (Option.mem_toList.mp e)).1
    exact old.fills b e
  · change (x.toList ++ s.saved).length ≤ s.passes + 1
    have le := old.length
    cases x <;> simp <;> omega
  · simp only [update]
    exact FlowCleanup.clean_sorted

theorem accounts (cfg : Config) (m : Observe) (ops : FlowCleanup.Query) (base : Nat) (slots : List Nat) :
    Ledger cfg m slots (execute cfg m ops base slots).state :=
  invariant (history cfg m ops 999 (initial base slots)).1 (empty ..) (fun _ _ => booked)

end XRPL.FlowAccounting
