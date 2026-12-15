import InvariantLoan

/-! One retained loan across paired ValidLoan and immutable-field checks.
    Each step names the transaction type and result. -/
namespace XRPL.LoanHistory
open InvariantLoan
open LoanSchedule
open Activation (Rules)
open FieldPolicy (active v11 defaulted Stable)
open AmountWalk (Tree)
open SHAMap (Key)

/-- A hit in the same keyed observations used for the two checks. -/
def Accepted (r : Rules) (tx : Nat) (rc : Int) (x : Row) : Prop :=
  Retained x ∧ ∃ rows, x ∈ rows ∧ check r tx rc rows = true ∧
    FieldPolicy.check r (rows.map shared) = true

def Edit (r : Rules) (k : Key) (a b : Tree) (tx : Nat) (rc : Int) : Prop :=
  ∃ x, Accepted r tx rc x ∧ prior x = true ∧ x.1 = k ∧ before x = a ∧ after x = b

inductive History (r : Rules) (k : Key) : Tree → Tree → List (Nat × Int) → Prop where
  | nil (a) : History r k a a []
  | cons {a b c tx rc rest} (step : Edit r k a b tx rc) (tail : History r k b c rest) :
      History r k a c ((tx,rc) :: rest)

variable {r : Rules} {k : Key} {a b c : Tree} {tx : Nat} {rc : Int} {x : Row}
  {log : List (Nat × Int)}

theorem accepted_entry (h : Accepted r tx rc x) : EntryOK r tx rc x := by
  obtain ⟨live,_,mem,ok,_⟩ := h
  exact examined_entry ok mem live

theorem included (h : Retained x) (seen : prior x = true) :
    FieldPolicy.includeRow (shared x) = true := by
  obtain ⟨keep,_⟩ := h
  unfold prior at seen
  unfold deleted at keep
  cases pre : x.2.1.edit.before <;> simp [FieldPolicy.includeRow,shared,keep,pre] at seen ⊢

theorem immutable (onRule : active r = true) (h : Accepted r tx rc x) (seen : prior x = true) :
    Stable r 137 (before x) (after x) := by
  obtain ⟨live,rows,mem,_,fields⟩ := h
  have stable := FieldPolicy.check_iff.mp fields onRule _ (List.mem_map_of_mem mem)
    (included live seen)
  have tag : FieldPolicy.tag (shared x) = 137 := live.2
  rw [tag] at stable
  exact stable

theorem frozen (onRule : active r = true) (h : Edit r k a b tx rc) : Stable r 137 a b := by
  obtain ⟨_,ok,seen,_,rfl,rfl⟩ := h
  exact immutable onRule ok seen

theorem carried (onRule : active r = true) (h : History r k a b log) : Stable r 137 a b := by
  induction h with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => ⟨rfl,id⟩⟩
  | cons step _ ih => exact FieldPolicy.stable_trans (frozen onRule step) ih

theorem constant_fields (h : Stable r 137 a b) :
    start a = start b ∧ interval a = interval b ∧ scale a = scale b ∧
      index a FixedTable.sfLoanBrokerID = index b FixedTable.sfLoanBrokerID := by
  have loan : ∀ j ∈ FixedTable.loan, j ∈ FieldPolicy.required r 137 := by
    intro j mem
    simp [FieldPolicy.required,mem]
  have st := h.1 _ (loan FixedTable.sfStartDate (by decide))
  have sp := h.1 _ (loan FixedTable.sfPaymentInterval (by decide))
  have sc := h.1 _ (loan FixedTable.sfLoanScale (by decide))
  have br := h.1 _ (loan FixedTable.sfLoanBrokerID (by decide))
  simp only [start,interval,scale,uint,index,st,sp,sc,br,and_self]

theorem overpayment_unchanged (onRule : active r = true) (h : Edit r k a b tx rc) :
    overpayment a = overpayment b := by
  cases flag : v11 r with
  | true =>
    have eq := ((frozen onRule h).2 rfl flag).1
    exact congrArg (· != 0) eq
  | false =>
    obtain ⟨_,ok,seen,_,rfl,rfl⟩ := h
    exact (accepted_entry ok).legacy flag seen

theorem always_overpayment (onRule : active r = true) (h : History r k a b log) :
    overpayment a = overpayment b := by
  induction h with
  | nil => rfl
  | cons step _ ih => exact (overpayment_unchanged onRule step).trans ih

theorem default_stays (onRule : active r = true) (modern : v11 r = true)
    (h : History r k a b log) (was : defaulted a = true) : defaulted b = true :=
  ((carried onRule h).2 rfl modern).2 was

theorem default_actor (modern : v11 r = true) (h : Edit r k a b tx rc)
    (change : defaulted a ≠ defaulted b) : tx = 82 := by
  obtain ⟨_,ok,seen,_,rfl,rfl⟩ := h
  exact ((accepted_entry ok).strict modern).rules.defaultChange seen change

theorem impaired_actor (modern : v11 r = true) (h : Edit r k a b tx rc)
    (change : impaired a ≠ impaired b) : tx = 82 ∨ tx = 84 := by
  obtain ⟨_,ok,seen,_,rfl,rfl⟩ := h
  exact ((accepted_entry ok).strict modern).rules.impairment seen change

theorem default_setter (modern : v11 r = true) (h : History r k a b log)
    (change : defaulted a ≠ defaulted b) : ∃ code, (82,code) ∈ log := by
  induction h with
  | nil => exact False.elim (change rfl)
  | @cons a b c tx rc rest step _ ih =>
    by_cases eq : defaulted a = defaulted b
    · obtain ⟨result,mem⟩ := ih (fun endEq => change (eq.trans endEq))
      exact ⟨result,List.mem_cons_of_mem _ mem⟩
    · exact ⟨rc,List.mem_cons.mpr (.inl (by rw [default_actor modern step eq]))⟩

theorem history_impairment (modern : v11 r = true) (h : History r k a b log)
    (change : impaired a ≠ impaired b) : ∃ pair ∈ log, pair.1 = 82 ∨ pair.1 = 84 := by
  induction h with
  | nil => exact False.elim (change rfl)
  | @cons a b c tx rc rest step _ ih =>
    by_cases eq : impaired a = impaired b
    · obtain ⟨p,mem,w⟩ := ih (fun endEq => change (eq.trans endEq))
      exact ⟨p,List.mem_cons_of_mem _ mem,w⟩
    · exact ⟨(tx,rc),by simp,impaired_actor modern step eq⟩

theorem payment_step (modern : v11 r = true) (h : Edit r k a b 84 0) :
    (remaining b).toNat ≤ (remaining a).toNat ∧
      (remaining b ≠ 0 → (remaining b).toNat < (remaining a).toNat ∧
        Progress (due a) (due b) (interval b)) := by
  obtain ⟨x,⟨live,_,mem,ok,_⟩,_,_,rfl,rfl⟩ := h
  by_cases z : remaining (after x) = 0
  · simp [z]
  have p := fewer ok modern mem live z
  exact ⟨Nat.le_of_lt p.fewer,fun _ => ⟨p.fewer,p.schedule⟩⟩

def Pays (log : List (Nat × Int)) := ∀ z ∈ log, z = (84,0)

theorem remaining_mono (modern : v11 r = true) (h : History r k a b log) (pays : Pays log) :
    (remaining b).toNat ≤ (remaining a).toNat := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons a b c tx rc rest step _ ih =>
    have eq := pays (tx,rc) (by simp)
    cases eq
    exact Nat.le_trans (ih (fun _ m => pays _ (List.mem_cons_of_mem _ m)))
      (payment_step modern step).1

theorem count_bound (modern : v11 r = true) (h : History r k a b log) (pays : Pays log)
    (openEnd : remaining b ≠ 0) :
    (remaining b).toNat + log.length ≤ (remaining a).toNat := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons a b c tx rc rest step tail ih =>
    have eq := pays (tx,rc) (by simp)
    cases eq
    have restPay : Pays rest := fun _ m => pays _ (List.mem_cons_of_mem _ m)
    have endLe := remaining_mono modern tail restPay
    have pos : 0 < (remaining c).toNat := Nat.pos_of_ne_zero fun e =>
      openEnd (BitVec.eq_of_toNat_eq e)
    have nonzero : remaining b ≠ 0 := by
      intro stop; rw [stop] at endLe; exact Nat.not_le_of_lt pos endLe
    have less := ((payment_step modern step).2 nonzero).1
    have hTail := ih restPay openEnd
    rw [List.length_cons]
    omega

theorem due_multiple (onRule : active r = true) (modern : v11 r = true)
    (h : History r k a b log) (pays : Pays log) (openEnd : remaining b ≠ 0) :
    ∃ n, log.length ≤ n ∧
      (due b).toNat = (due a).toNat + (interval a).toNat * n := by
  induction h with
  | nil => exact ⟨0,Nat.le_refl _,by simp⟩
  | @cons a b c tx rc rest step tail ih =>
    have eq := pays (tx,rc) (by simp)
    cases eq
    have restPay : Pays rest := fun _ m => pays _ (List.mem_cons_of_mem _ m)
    have endLe := remaining_mono modern tail restPay
    have pos : 0 < (remaining c).toNat := Nat.pos_of_ne_zero fun e =>
      openEnd (BitVec.eq_of_toNat_eq e)
    have nonzero : remaining b ≠ 0 := by
      intro stop; rw [stop] at endLe; exact Nat.not_le_of_lt pos endLe
    obtain ⟨_,m,hm,advance⟩ := ((payment_step modern step).2 nonzero).2
    obtain ⟨n,hn,total⟩ := ih restPay openEnd
    have period := (constant_fields (frozen onRule step)).2.1
    refine ⟨m+n,by rw [List.length_cons]; omega,?_⟩
    rw [period,total,advance,Nat.mul_add,Nat.add_assoc]

theorem remaining_budget (onRule : active r = true) (modern : v11 r = true)
    (h : History r k a b log) (pays : Pays log) (openEnd : remaining b ≠ 0) :
    log.length < (remaining a).toNat ∧
      (due a).toNat + (interval a).toNat * log.length < 2^32 := by
  have bound := count_bound modern h pays openEnd
  have pos : 0 < (remaining b).toNat := Nat.pos_of_ne_zero fun e =>
    openEnd (BitVec.eq_of_toNat_eq e)
  obtain ⟨n,hn,eq⟩ := due_multiple onRule modern h pays openEnd
  have le := Nat.mul_le_mul_left (interval a).toNat hn
  have := (due b).isLt
  omega

theorem maturity_bound (onRule : active r = true) (modern : v11 r = true)
    (h : History r k a b log) (pays : Pays log) : maturity b ≤ maturity a := by
  obtain ⟨s,p,_⟩ := constant_fields (carried onRule h)
  exact maturity_mono s p (remaining_mono modern h pays)

theorem maturity_strict (onRule : active r = true) (modern : v11 r = true)
    (h : Edit r k a b 84 0) (openEnd : remaining b ≠ 0) : maturity b < maturity a := by
  obtain ⟨s,p,_⟩ := constant_fields (frozen onRule h)
  obtain ⟨lt,advance⟩ := (payment_step modern h).2 openEnd
  unfold maturity
  rw [s,p]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt advance.1) _

theorem paid_stays_zero (modern : v11 r = true) (h : History r k a b log)
    (pays : Pays log) (clear : remaining a = 0) : remaining b = 0 := by
  have le := remaining_mono modern h pays
  rw [clear] at le
  exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero le)

/-- The creation-time bound propagates through successful LoanPay edits
    for this same key, measured against the original redemption date. -/
theorem preserve_window {v : Vault} (onRule : active r = true) (modern : v11 r = true)
    (opened : Accepted r tx 0 x) (fresh : prior x = false)
    (ref : Resolved x v) (kind : closed v.tree = true)
    (h : History r x.1 (after x) b log) (pays : Pays log) :
    maturity b + 60 ≤ (redemption v.tree).toNat := by
  have initial := (accepted_entry opened).window fresh rfl v ref kind
  have mono := maturity_bound onRule modern h pays
  omega

end XRPL.LoanHistory
