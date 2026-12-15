import Std

/-! XRPL 3.5.0 invariant dispatch. The observers describe one invocation on one
    tentative view, result and fee. Each subsequent invocation has fresh observers. -/
namespace XRPL.InvariantDispatch

inductive Scope where
  | full | protocolOnly
  deriving DecidableEq, Repr

inductive Check where
  | transaction
  | TransactionFeeCheck
  | AccountRootsNotDeleted
  | AccountRootsDeletedClean
  | LedgerEntryTypesMatch
  | XRPBalanceChecks
  | XRPNotCreated
  | NoXRPTrustLines
  | NoDeepFreezeTrustLinesWithoutFreeze
  | TransfersNotFrozen
  | NoBadOffers
  | NoZeroEscrow
  | ValidNewAccountRoot
  | ValidNFTokenPage
  | NFTokenCountTracking
  | ValidClawback
  | ValidMPTIssuance
  | ValidPermissionedDomain
  | ValidPermissionedDEX
  | ValidBookDirectory
  | ValidAMM
  | NoModifiedUnmodifiableFields
  | ValidPseudoAccounts
  | ValidLoanBroker
  | ValidLoan
  | ValidVault
  | ValidConfidentialMPToken
  | ValidMPTBalanceChanges
  | ValidAmounts
  | ValidMPTTransfer
  | ObjectHasPseudoAccount
  | ValidTransactionProposal
  | SponsorshipOwnerCountsMatch
  | SponsorshipAccountCountMatchesField
  deriving DecidableEq, Repr

/-- InvariantChecks in InvariantCheck.h, in declared tuple order. -/
def protocol : List Check :=
  [.TransactionFeeCheck,
   .AccountRootsNotDeleted,
   .AccountRootsDeletedClean,
   .LedgerEntryTypesMatch,
   .XRPBalanceChecks,
   .XRPNotCreated,
   .NoXRPTrustLines,
   .NoDeepFreezeTrustLinesWithoutFreeze,
   .TransfersNotFrozen,
   .NoBadOffers,
   .NoZeroEscrow,
   .ValidNewAccountRoot,
   .ValidNFTokenPage,
   .NFTokenCountTracking,
   .ValidClawback,
   .ValidMPTIssuance,
   .ValidPermissionedDomain,
   .ValidPermissionedDEX,
   .ValidBookDirectory,
   .ValidAMM,
   .NoModifiedUnmodifiableFields,
   .ValidPseudoAccounts,
   .ValidLoanBroker,
   .ValidLoan,
   .ValidVault,
   .ValidConfidentialMPToken,
   .ValidMPTBalanceChanges,
   .ValidAmounts,
   .ValidMPTTransfer,
   .ObjectHasPseudoAccount,
   .ValidTransactionProposal,
   .SponsorshipOwnerCountsMatch,
   .SponsorshipAccountCountMatchesField]

def order : Scope → List Check
  | .full => .transaction :: protocol
  | .protocolOnly => protocol

/-- Each entry index denotes a position in the modified-entry walk.
    A false visit means an exception. A false finalizer is an ordinary failure. -/
structure Pass where
  entries : Nat
  beginOK : Bool := true
  read : Nat → Bool := fun _ => true
  visit : Nat → Check → Bool := fun _ _ => true
  endOK : Bool := true
  finalize : Check → Option Bool := fun _ => some true

inductive Event where
  | setup
  | read (i : Nat)
  | visit (i : Nat) (k : Check)
  | endVisit
  | finalize (k : Check)
  deriving DecidableEq, Repr

def group (scope : Scope) (i : Nat) : List Event :=
  .read i :: (order scope).map (.visit i)

def plan (scope : Scope) (n : Nat) : List Event :=
  .setup :: ((List.range n).flatMap (group scope) ++
    .endVisit :: (order scope).map .finalize)

def normal (b : Bool) : Option Bool := if b then some true else none

def observe (p : Pass) : Event → Option Bool
  | .setup => normal p.beginOK
  | .read i => normal (p.read i)
  | .visit i k => normal (p.visit i k)
  | .endVisit => normal p.endOK
  | .finalize k => p.finalize k

/-- Record the reached calls, including the first one throwing std::exception.
    A false finalizer does not suppress later callbacks. -/
def calls (p : Pass) : List Event → List Event
  | [] => []
  | e :: es => e :: (if (observe p e).isSome then calls p es else [])

/-- None denotes a caught exception. A normal false is combined only after
    the remaining callbacks have returned. -/
def execute (p : Pass) : List Event → Option Bool
  | [] => some true
  | e :: es =>
    match observe p e with
    | none => none
    | some b => (execute p es).map (fun rest => b && rest)

def verdict (scope : Scope) (p : Pass) : Option Bool :=
  execute p (plan scope p.entries)

def failCode (result : Int) : Int :=
  if result = 147 ∨ result = -182 then -182 else 147

def check (scope : Scope) (result : Int) (p : Pass) : Int :=
  if verdict scope p = some true then result else failCode result

def Correct (scope : Scope) (p : Pass) : Prop :=
  p.beginOK = true ∧ p.endOK = true ∧
  (∀ i < p.entries, p.read i = true ∧ ∀ k ∈ order scope, p.visit i k = true) ∧
  ∀ k ∈ order scope, p.finalize k = some true

def Allowed (result : Int) : Prop := result = 0 ∨ 100 ≤ result

variable {scope : Scope} {p : Pass} {result : Int} {k : Check}

theorem count : protocol.length = 33 ∧ (order .full).length = 34 := by decide

set_option maxHeartbeats 800000 in
theorem unique : protocol.Nodup ∧ (order .full).Nodup := by decide

theorem protocol_iff (k : Check) : k ∈ protocol ↔ k ≠ .transaction := by
  cases k <;> decide

theorem selected (scope : Scope) (k : Check) :
    k ∈ order scope ↔ k ≠ .transaction ∨ scope = .full := by
  cases scope
  · simp only [order,List.mem_cons,protocol_iff]
    by_cases h : k = .transaction <;> simp [h]
  · simp [order,protocol_iff]

theorem nodup (scope : Scope) : (order scope).Nodup := by
  cases scope
  · exact unique.2
  · exact unique.1

theorem visit_at (scope : Scope) (n i : Nat) (k : Check) :
    .visit i k ∈ plan scope n ↔ i < n ∧ k ∈ order scope := by
  simp [plan,group,List.mem_flatMap]

theorem final_at (scope : Scope) (n : Nat) (k : Check) :
    .finalize k ∈ plan scope n ↔ k ∈ order scope := by
  simp [plan,group,List.mem_flatMap]

theorem planned_length (scope : Scope) (n : Nat) :
    (plan scope n).length = (n + 1) * ((order scope).length + 1) + 1 := by
  have h : ∀ is : List Nat, (is.flatMap (group scope)).length =
      is.length * ((order scope).length + 1) := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [group,Nat.add_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  simp [plan,h,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem normal_iff (b : Bool) : normal b = some true ↔ b = true := by
  cases b <;> decide

theorem execute_true (p : Pass) (es : List Event) :
    execute p es = some true ↔ ∀ e ∈ es, observe p e = some true := by
  induction es with
  | nil => simp [execute]
  | cons e es ih =>
    rw [List.forall_mem_cons,← ih]
    cases h : observe p e with
    | none => simp [execute,h]
    | some b => cases b <;> cases g : execute p es <;> simp [execute,h,g]

theorem correct_iff (scope : Scope) (p : Pass) :
    verdict scope p = some true ↔ Correct scope p := by
  simp only [verdict,execute_true,plan,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_flatMap,List.forall_mem_map,group,observe,normal_iff,Correct,List.mem_range]
  constructor
  · rintro ⟨a,b,d,e⟩
    exact ⟨a,d,b,e⟩
  · rintro ⟨a,d,b,e⟩
    exact ⟨a,b,d,e⟩

theorem unchanged (scope : Scope) (result : Int) (p : Pass) :
    check scope result p = result ↔ Correct scope p ∨ result = -182 := by
  unfold check failCode
  rw [← correct_iff]
  split
  · exact iff_of_true rfl (Or.inl ‹_›)
  · rename_i h
    simp only [h,false_or]
    split <;> omega

theorem check_iff (valid : result ≠ -182) :
    check scope result p = result ↔ Correct scope p := by
  simp [unchanged,valid]

theorem required (valid : result ≠ -182) (h : check scope result p = result)
    (member : k ∈ order scope) : p.finalize k = some true :=
  ((check_iff valid).mp h).2.2.2 k member

theorem mandatory (valid : result ≠ -182) (h : check scope result p = result) :
    p.finalize .TransactionFeeCheck = some true ∧ p.finalize .XRPBalanceChecks = some true ∧
    p.finalize .XRPNotCreated = some true :=
  ⟨required valid h ((selected ..).mpr (.inl (by decide))),
   required valid h ((selected ..).mpr (.inl (by decide))),
   required valid h ((selected ..).mpr (.inl (by decide)))⟩

theorem mandatory_clean (valid : result ≠ -182) (h : check scope result p = result) :
    p.finalize .AccountRootsDeletedClean = some true :=
  required valid h ((selected ..).mpr (.inl (by decide)))

theorem visited (valid : result ≠ -182) (h : check scope result p = result)
    (i : Nat) (hi : i < p.entries) (member : k ∈ order scope) : p.visit i k = true :=
  (((check_iff valid).mp h).2.2.1 i hi).2 k member

theorem full_custom (valid : result ≠ -182) (h : check .full result p = result) :
    p.finalize .transaction = some true ∧ ∀ i < p.entries, p.visit i .transaction = true :=
  ⟨required valid h (by simp [order]),fun i hi => visited valid h i hi (by simp [order])⟩

theorem allowed_ne (input : Allowed result) : result ≠ -182 := by
  unfold Allowed at input
  omega

theorem legal_iff (input : Allowed result) : check scope result p = result ↔ Correct scope p :=
  check_iff (allowed_ne input)

theorem throws (p : Pass) (es : List Event) :
    execute p es = none ↔ ∃ e ∈ es, observe p e = none := by
  induction es with
  | nil => simp [execute]
  | cons e es ih =>
    cases h : observe p e <;> simp [execute,h,List.exists_mem_cons,ih]

theorem false_iff (p : Pass) (es : List Event) :
    execute p es = some false ↔
      (∀ e ∈ es, (observe p e).isSome = true) ∧ ∃ e ∈ es, observe p e = some false := by
  induction es with
  | nil => simp [execute]
  | cons e es ih =>
    have normalTail : (execute p es).isSome = true ↔
        ∀ f ∈ es, (observe p f).isSome = true := by
      simp [Option.isSome_iff_ne_none,throws]
    rw [List.forall_mem_cons,← normalTail]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [← normalTail] at ih
    cases h : observe p e with
    | none => simp [execute,h]
    | some b =>
      cases b <;> cases t : execute p es <;> simp [execute,h,t] at ih ⊢ <;> simp_all

theorem complete {es : List Event} (completed : (execute p es).isSome = true) :
    calls p es = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : observe p e <;> simp [execute,h,calls] at completed ⊢
    exact ih completed

theorem abort {before after : List Event} {atCall : Event}
    (prior : (execute p before).isSome = true) (stop : observe p atCall = none) :
    calls p (before ++ atCall :: after) = before ++ [atCall] ∧
      execute p (before ++ atCall :: after) = none := by
  induction before with
  | nil => simp [calls,execute,stop]
  | cons e es ih =>
    cases h : observe p e <;> simp [execute,h] at prior
    obtain ⟨a,b⟩ := ih prior
    simp [calls,execute,h,a,b]

theorem non_short_circuit (scope : Scope) (p : Pass)
    (failed : verdict scope p = some false) :
    calls p (plan scope p.entries) = plan scope p.entries ∧
    ∃ k ∈ order scope, p.finalize k = some false := by
  refine ⟨complete (show (verdict scope p).isSome = true by simp [failed]),?_⟩
  obtain ⟨_,e,member,bad⟩ := (false_iff ..).mp failed
  cases e with
  | finalize k => exact ⟨k,(final_at ..).mp member,bad⟩
  | _ => simp [observe,normal] at bad <;> split at bad <;> contradiction

theorem all_calls (valid : result ≠ -182) (ok : check scope result p = result) :
    calls p (plan scope p.entries) = plan scope p.entries := by
  have good := (correct_iff ..).mpr ((check_iff valid).mp ok)
  exact complete (show (verdict scope p).isSome = true by simp [good])

theorem failure_code (bad : ¬ Correct scope p) :
    check scope result p = failCode result :=
  if_neg (fun eq => bad ((correct_iff ..).mp eq))

theorem on_throw {e : Event} (member : e ∈ plan scope p.entries)
    (thrown : observe p e = none) :
    verdict scope p = none ∧ check scope result p = failCode result := by
  have err : verdict scope p = none := (throws ..).mpr ⟨e,member,thrown⟩
  exact ⟨err,by simp [check,err]⟩

theorem soft_iff (input : Allowed result) :
    check scope result p = 147 ↔
      (Correct scope p ∧ result = 147) ∨ (¬ Correct scope p ∧ result ≠ 147) := by
  have ne := allowed_ne input
  by_cases good : Correct scope p
  · simp [(legal_iff input).mpr good,good]
  rw [failure_code good,failCode]
  split <;> simp [good] <;> omega

theorem hard_iff (input : Allowed result) :
    check scope result p = -182 ↔ ¬ Correct scope p ∧ result = 147 := by
  have ne := allowed_ne input
  by_cases good : Correct scope p
  · simp [(legal_iff input).mpr good,good,ne]
  rw [failure_code good,failCode]
  split <;> simp [good] <;> omega

theorem zero_iff (scope : Scope) (result : Int) (p : Pass) :
    check scope result p = 0 ↔ result = 0 ∧ Correct scope p := by
  rw [← correct_iff]
  unfold check failCode
  split
  · rename_i ok
    simp [ok]
  · rename_i bad
    split <;> simp [bad]

def isVisit (k : Check) : Event → Option Nat
  | .visit i who => if who = k then some i else none
  | _ => none

def isFinal : Event → Option Check
  | .finalize who => some who
  | _ => none

theorem group_visit (scope : Scope) (k : Check) (i : Nat) :
    (group scope i).filterMap (isVisit k) =
      if k ∈ order scope then [i] else [] := by
  have once {ks : List Check} (nd : ks.Nodup) :
      (ks.map (Event.visit i)).filterMap (isVisit k) = if k ∈ ks then [i] else [] := by
    induction ks with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      by_cases eq : x = k
      · subst x
        simp [List.filterMap_cons,isVisit,ih tail,absent]
      · simp [List.filterMap_cons,isVisit,ih tail,eq,Ne.symm eq]
  simp only [group,List.filterMap_cons,isVisit]
  exact once (nodup scope)

theorem visits (scope : Scope) (k : Check) (n : Nat) :
    (plan scope n).filterMap (isVisit k) =
      if k ∈ order scope then List.range n else [] := by
  have steps (xs : List Nat) :
      (xs.flatMap (group scope)).filterMap (isVisit k) =
        if k ∈ order scope then xs else [] := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,group_visit,ih]
      split <;> simp
  have endPart (ks : List Check) :
      (ks.map Event.finalize).filterMap (isVisit k) = [] := by
    induction ks with
    | nil => rfl
    | cons x xs ih => simp [List.filterMap_cons,isVisit,ih]
  simp only [plan,List.filterMap_cons,isVisit,List.filterMap_append,steps,endPart,
    List.append_nil]

theorem finals (scope : Scope) (n : Nat) :
    (plan scope n).filterMap isFinal = order scope := by
  have ignore (ks : List Check) (i : Nat) :
      (ks.map (Event.visit i)).filterMap isFinal = [] := by
    induction ks with
    | nil => rfl
    | cons x xs ih => simp [List.filterMap_cons,isFinal,ih]
  have steps (xs : List Nat) :
      (xs.flatMap (group scope)).filterMap isFinal = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih]
      simp [group,List.filterMap_cons,isFinal,ignore]
  have exactly (ks : List Check) : (ks.map Event.finalize).filterMap isFinal = ks := by
    induction ks with
    | nil => rfl
    | cons x xs ih => simp [List.filterMap_cons,isFinal,ih]
  simp [plan,List.filterMap_cons,isFinal,List.filterMap_append,steps,exactly]

theorem coverage (done : (verdict scope p).isSome = true) :
    let reached := calls p (plan scope p.entries)
    reached.filterMap isFinal = order scope ∧
      ∀ k, reached.filterMap (isVisit k) = if k ∈ order scope then List.range p.entries else [] := by
  rw [complete (show (execute p (plan scope p.entries)).isSome = true from done)]
  exact ⟨finals ..,fun k => visits scope k _⟩

theorem full_iff (p : Pass) :
    Correct .full p ↔ Correct .protocolOnly p ∧
    (∀ i < p.entries, p.visit i .transaction = true) ∧ p.finalize .transaction = some true := by
  simp only [Correct,order,List.forall_mem_cons]
  constructor
  · rintro ⟨a,b,h,f,fs⟩
    exact ⟨⟨a,b,fun i hi => ⟨(h i hi).1,(h i hi).2.2⟩,fs⟩,
      fun i hi => (h i hi).2.1,f⟩
  · rintro ⟨⟨a,b,h,fs⟩,u,f⟩
    exact ⟨a,b,fun i hi => ⟨(h i hi).1,u i hi,(h i hi).2⟩,f,fs⟩

/-- Input items are in ApplyStateTable's map iteration order. -/
inductive Action where
  | cache | erase | insert | modify
  deriving DecidableEq, Repr

structure Item (K A : Type) where
  key : K
  action : Action
  value : A

structure Delta (A : Type) where
  isDelete : Bool
  before : Option A
  after : A

variable {K A : Type}

def emit (base : K → Option A) (x : Item K A) : Option (Delta A) :=
  match x.action with
  | .cache => none
  | .insert => some ⟨false,none,x.value⟩
  | .modify => some ⟨false,base x.key,x.value⟩
  | .erase => some ⟨true,base x.key,x.value⟩

def inputs (scope : Scope) (p : Pass) (k : Check) (items : List A) : List A :=
  ((calls p (plan scope p.entries)).filterMap (isVisit k)).filterMap fun i => items[i]?

theorem index_list (xs : List A) :
    ((List.range xs.length).filterMap fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons]
    simp only [List.getElem?_cons_zero,List.filterMap_map,Function.comp_def,
      List.getElem?_cons_succ,ih]

theorem same_entries (done : (verdict scope p).isSome = true)
    (selectedK : k ∈ order scope) (xs : List A) (counted : p.entries = xs.length) :
    inputs scope p k xs = xs := by
  rw [inputs,(coverage done).2 k,if_pos selectedK,counted,index_list]

theorem exact_visit (valid : result ≠ -182) (ok : check scope result p = result)
    (selectedK : k ∈ order scope) (base : K → Option A) (xs : List (Item K A))
    (counted : p.entries = (xs.filterMap (emit base)).length) :
    inputs scope p k (xs.filterMap (emit base)) = xs.filterMap (emit base) ∧
      p.finalize k = some true := by
  have pass := (correct_iff ..).mpr ((check_iff valid).mp ok)
  exact ⟨same_entries (by simp [pass]) selectedK _ counted,required valid ok selectedK⟩

theorem tx_skipped (p : Pass) :
    Event.finalize .transaction ∉ plan .protocolOnly p.entries ∧
    ∀ i, Event.visit i .transaction ∉ plan .protocolOnly p.entries := by
  simp [final_at,visit_at,selected]

theorem same_protocol {a b : Pass} (start : a.beginOK = b.beginOK) (endV : a.endOK = b.endOK)
    (len : a.entries = b.entries) (read : ∀ i < a.entries, a.read i = b.read i)
    (vis : ∀ i < a.entries, ∀ k ≠ Check.transaction, a.visit i k = b.visit i k)
    (fin : ∀ k ≠ Check.transaction, a.finalize k = b.finalize k) :
    Correct .protocolOnly a ↔ Correct .protocolOnly b := by
  simp only [Correct,order,protocol_iff,← len,start,endV]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => ?_)
    (forall_congr' fun k => imp_congr_right fun hk => ?_)
  · rw [read i hi]
    exact and_congr Iff.rfl (forall_congr' fun k => imp_congr_right fun hk => by rw [vis i hi k hk])
  · rw [fin k hk]

def standard (n : Nat) : Pass := {entries := n}

theorem passes (scope : Scope) (n : Nat) (result : Int) :
    check scope result (standard n) = result := by
  apply (unchanged ..).mpr
  left
  simp [Correct,standard]

def txFalse (n : Nat) : Pass :=
  {entries := n,finalize := fun k => if k = .transaction then some false else some true}

theorem custom_reject (n : Nat) (result : Int) :
    check .full result (txFalse n) = failCode result ∧
    check .protocolOnly result (txFalse n) = result := by
  constructor
  · apply failure_code
    intro ok
    have h := ((full_iff ..).mp ok).2.2
    simp [txFalse] at h
  apply (unchanged ..).mpr
  left
  simp [Correct,txFalse,selected]

/-- Ordinary empty custom visitor and unconditional true finalizer. -/
def TrivialCustom (p : Pass) :=
  (∀ i < p.entries, p.visit i .transaction = true) ∧ p.finalize .transaction = some true

theorem no_op_custom (quiet : TrivialCustom p) (r : Int) :
    check .full r p = check .protocolOnly r p := by
  by_cases protocolOK : Correct .protocolOnly p
  · have full := (full_iff ..).mpr ⟨protocolOK,quiet⟩
    rw [(unchanged ..).mpr (.inl full),(unchanged ..).mpr (.inl protocolOK)]
  have no : ¬ Correct .full p := fun h => protocolOK (((full_iff ..).mp h).1)
  rw [failure_code no,failure_code protocolOK]

theorem unselected {s : Scope} {n : Nat} {e : Event} (p : Pass)
    (absent : e ∉ plan s n) : e ∉ calls p (plan s n) := by
  have sub (es : List Event) : (calls p es).Sublist es := by
    induction es with
    | nil => exact .slnil
    | cons x xs ih =>
      rw [calls]
      apply List.Sublist.cons₂
      split
      · exact ih
      · exact List.nil_sublist _
  exact fun seen => absent ((sub _).subset seen)

theorem tx_never_called (p : Pass) (n : Nat) :
    Event.finalize .transaction ∉ calls p (plan .protocolOnly n) ∧
    ∀ i, Event.visit i .transaction ∉ calls p (plan .protocolOnly n) := by
  exact ⟨unselected p (by simp [final_at,selected]),
    fun _ => unselected p (by simp [visit_at,selected])⟩

theorem constructor_exception (n : Nat) (scope : Scope) (r : Int) :
    let p : Pass := {entries := n,beginOK := false}
    calls p (plan scope n) = [.setup] ∧ check scope r p = failCode r := by
  simp [plan,calls,observe,normal,check,verdict,execute]

theorem no_rows (scope : Scope) (p : Pass) (empty : p.entries = 0) :
    Correct scope p ↔ p.beginOK = true ∧ p.endOK = true ∧
      ∀ k ∈ order scope, p.finalize k = some true := by
  simp [Correct,empty]

end XRPL.InvariantDispatch
