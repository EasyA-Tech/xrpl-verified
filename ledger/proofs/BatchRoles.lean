import BatchAdmission

/-! Batch account coverage, signature check order, and the optional
    open-ledger sequence preview of atomic batches. -/
namespace XRPL.BatchRoles
open BatchAdmission BatchExecution
open CommonStages (ite_eq_iff)

def add (a : Nat) : List Nat → List Nat
  | [] => [a]
  | y :: ys =>
    if a < y then a::y::ys else if a = y then y::ys else y::add a ys

def canonical : List Nat → List Nat
  | [] => []
  | x::xs => add x (canonical xs)

def roles (i : Item) :=
  [CommonStages.initiator i.tx.src i.tx.delegate] ++ i.counterparty.toList ++
    (if i.tx.sponsorSig.isSome then i.tx.sponsor.toList else [])

def required (owner : Nat) (xs : List Item) :=
  canonical ((xs.flatMap roles).filter (· != owner))

structure Signature where
  account : Nat
  sig : CommonFlight.Sig
  signResult : Int

def keyTest (e : Env) (s : Signature) :=
  CommonFlight.keys (Activation.enabled e.rules AmendmentTable.fixCleanup3_5_0.id) true
    FlightKey.weak s.sig

def checkNext (e : Env) (owner last : Nat) : List Nat → List Signature → Int
  | [], [] => 0
  | _::_, [] => -272
  | needed, signer::rest =>
    if signer.account = owner ∨ signer.account ≤ last then -272
    else if keyTest e signer ≠ 0 then keyTest e signer
    else match needed with
      | [] => -272
      | x::xs => if x ≠ signer.account then -272 else checkNext e owner signer.account xs rest

def post (e : Env) (owner : Nat) (items : List Item) (ss : List Signature) :=
  if e.proposal then 0 else checkNext e owner 0 (required owner items) ss

def checkSign (ordinary : Int) (ss : List Signature) :=
  CommonFlight.first (ordinary :: ss.map Signature.signResult)

variable {a b owner last : Nat} {l r : List Nat} {items : List Item}
  {requiredIDs : List Nat} {e : Env} {ss : List Signature}

theorem add_mem : a ∈ add b l ↔ a = b ∨ a ∈ l := by
  induction l with
  | nil => simp [add]
  | cons x xs ih =>
    by_cases low : b < x
    · simp [add,low]
    by_cases same : b = x
    · simp [add,low,same]
    simp [add,low,same,ih,or_assoc,or_left_comm]

theorem add_sorted (ord : l.Pairwise (· < ·)) : (add b l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [add]
  | cons x xs ih =>
    have h := List.pairwise_cons.mp ord
    rw [add]
    split
    · rename_i low
      refine List.pairwise_cons.mpr ⟨?_,ord⟩
      exact List.forall_mem_cons.mpr ⟨low,fun a ha => Nat.lt_trans low (h.1 a ha)⟩
    split
    · exact ord
    refine List.pairwise_cons.mpr ⟨?_,ih h.2⟩
    intro a mem
    rcases add_mem.mp mem with rfl|hit
    · omega
    exact h.1 _ hit

theorem order (l : List Nat) : (canonical l).Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact add_sorted ih

theorem membership : a ∈ canonical l ↔ a ∈ l := by
  induction l with
  | nil => simp [canonical]
  | cons x xs ih => simp [canonical,add_mem,ih]

theorem required_iff : a ∈ required owner items ↔ (∃ i ∈ items, a ∈ roles i) ∧ a ≠ owner := by
  simp [required,membership,List.mem_flatMap]

theorem sorted (owner : Nat) (items : List Item) :
    (required owner items).Pairwise (· < ·) ∧ (required owner items).Nodup := by
  have lt : (required owner items).Pairwise (· < ·) := order _
  exact ⟨lt,lt.imp fun le => Nat.ne_of_lt le⟩

def Proper (e : Env) (owner last : Nat) (xs : List Signature) :=
  (xs.map Signature.account).Pairwise (· < ·) ∧
  ∀ s ∈ xs, s.account ≠ owner ∧ last < s.account ∧ keyTest e s = 0

theorem proper_cons {s : Signature} : Proper e owner last (s::ss) ↔
    s.account ≠ owner ∧ last < s.account ∧ keyTest e s = 0 ∧ Proper e owner s.account ss := by
  simp only [Proper,List.map_cons,List.pairwise_cons,List.forall_mem_cons,List.forall_mem_map]
  constructor
  · rintro ⟨⟨gt,pw⟩,⟨ne,h,k⟩,tail⟩
    exact ⟨ne,h,k,pw,fun z mem => ⟨(tail z mem).1,gt z mem,(tail z mem).2.2⟩⟩
  rintro ⟨ne,h,k,pw,all⟩
  exact ⟨⟨fun z mem => (all z mem).2.1,pw⟩,⟨ne,h,k⟩,
    fun z mem => ⟨(all z mem).1,Nat.lt_trans h (all z mem).2.1,(all z mem).2.2⟩⟩

theorem match_iff : checkNext e owner last requiredIDs ss = 0 ↔
    Proper e owner last ss ∧ requiredIDs = ss.map Signature.account := by
  induction ss generalizing last requiredIDs with
  | nil => cases requiredIDs <;> simp [checkNext,Proper]
  | cons s ss ih =>
    rw [proper_cons]
    cases requiredIDs with
    | nil => simp [checkNext,ite_eq_iff]
    | cons a l =>
      by_cases sig : keyTest e s = 0
      · simp [checkNext,sig,ite_eq_iff,ih,and_assoc,and_left_comm,and_comm]
      simp [checkNext,sig,ite_eq_iff]

theorem coverage (ordinary : e.proposal = false) :
    post e owner items ss = 0 ↔ Proper e owner 0 ss ∧
      required owner items = ss.map Signature.account := by
  simp [post,ordinary,match_iff]

theorem all_roles (ordinary : e.proposal = false) (success : post e owner items ss = 0) :
    (∃ s ∈ ss, s.account = a) ↔ (∃ i ∈ items, a ∈ roles i) ∧ a ≠ owner := by
  rw [← List.mem_map,← (coverage ordinary |>.mp success).2,required_iff]

theorem authorized (ordinary : Int) (ss : List Signature) :
    checkSign ordinary ss = 0 ↔ ordinary = 0 ∧ ∀ s ∈ ss, s.signResult = 0 := by
  simp [checkSign,CommonFlight.first_iff]

def seqCheck (outer : Nat × Nat) (i : Item) (observe : Item → Int) : Int :=
  if proxy i = outer then if i.ticket.isSome then -180 else -190 else observe i

def preview (outer : Nat × Nat) (observe : Item → Int) : List Item → Int
  | [] => 0
  | i :: is =>
    let r := seqCheck outer i observe
    if -199 ≤ r ∧ r < -99 then r else preview outer observe is

def checkSeq (base : Int) (cleanup opened : Bool) (m : Mode) (outer : Nat × Nat)
    (observe : Item → Int) (xs : List Item) :=
  if base ≠ 0 then base
  else if cleanup && opened && decide (m = .atomic) then preview outer observe xs else 0

theorem preview_iff (outer : Nat × Nat) (observe : Item → Int) :
    preview outer observe items = 0 ↔
    ∀ i ∈ items, proxy i ≠ outer ∧ (observe i < -199 ∨ -99 ≤ observe i) := by
  induction items with
  | nil => simp [preview]
  | cons i items ih =>
    rw [preview,List.forall_mem_cons]
    by_cases eq : proxy i = outer
    · cases h : i.ticket.isSome <;> simp [seqCheck,eq,h]
    by_cases h : -199 ≤ observe i ∧ observe i < -99
    · have nz : observe i ≠ 0 := by omega
      have out : ¬(observe i < -199 ∨ -99 ≤ observe i) := by omega
      simp [seqCheck,eq,h,nz,out]
    have out : observe i < -199 ∨ -99 ≤ observe i := by omega
    simp [seqCheck,eq,h,out,ih]

theorem sequence_iff (base : Int) (cleanup opened : Bool) (m : Mode) (outer : Nat × Nat)
    (observe : Item → Int) (xs : List Item) :
    checkSeq base cleanup opened m outer observe xs = 0 ↔ base = 0 ∧
    (cleanup = true → opened = true → m = .atomic →
      ∀ i ∈ xs, proxy i ≠ outer ∧ (observe i < -199 ∨ -99 ≤ observe i)) := by
  cases cleanup <;> cases opened <;> cases m <;>
    simp [checkSeq,ite_eq_iff,preview_iff] <;> omega

end XRPL.BatchRoles
