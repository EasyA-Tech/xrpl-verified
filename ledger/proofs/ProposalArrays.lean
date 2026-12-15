import Std

/-! Signer-array projections visited by ValidTransactionProposal.
    AccountID comparisons use unsigned, big-endian numerical order. -/
namespace XRPL.ProposalArrays

abbrev Account := BitVec 160
abbrev signer : Nat := 917520
abbrev batchSigner : Nat := 917539
abbrev multiLimit : Nat := 32
abbrev batchLimit : Nat := 8 * 3

structure Element where
  name : Nat
  account : Option Account
  deriving Repr, DecidableEq

structure Signature where
  signers : Option (List Element) := none
  deriving Repr, DecidableEq

structure Batch where
  entry : Element
  nested : Signature := {}
  deriving Repr, DecidableEq

structure Proposed where
  direct : Signature := {}
  counterparty : Option Signature := none
  sponsor : Option Signature := none
  batch : Option (List Batch) := none
  deriving Repr, DecidableEq

def loop (name : Nat) (prior : Option Account) : List Element → Bool
  | [] => true
  | x :: xs =>
    if x.name != name || x.account.isNone then false
    else
      let account := x.account.getD 0
      if prior.any (fun p => decide (account.toNat ≤ p.toNat)) then false
      else loop name (some account) xs

def valid (name limit : Nat) (xs : List Element) : Bool :=
  if xs.length > limit then false else loop name none xs

def nested (s : Signature) : Bool := s.signers.all (valid signer multiLimit)

def arrays (p : Proposed) : Bool :=
  nested p.direct && p.counterparty.all nested && p.sponsor.all nested &&
  p.batch.all fun bs => valid batchSigner batchLimit (bs.map Batch.entry) &&
    bs.all (fun e => nested e.nested)

def ids (xs : List Element) := xs.map (fun x => (x.account.getD 0).toNat)

def Named (name : Nat) (xs : List Element) : Prop :=
  ∀ x ∈ xs, x.name = name ∧ x.account.isSome = true

def Above (prior : Option Account) (xs : List Element) : Prop :=
  ∀ p ∈ prior, ∀ n ∈ ids xs, p.toNat < n

def Canonical (name limit : Nat) (xs : List Element) : Prop :=
  xs.length ≤ limit ∧ Named name xs ∧ (ids xs).Pairwise (· < ·)

def Nested (s : Signature) : Prop := ∀ xs ∈ s.signers, Canonical signer multiLimit xs

def Good (p : Proposed) : Prop :=
  Nested p.direct ∧
  (∀ s ∈ p.counterparty, Nested s) ∧
  (∀ s ∈ p.sponsor, Nested s) ∧
  (∀ bs ∈ p.batch, Canonical batchSigner batchLimit (bs.map Batch.entry) ∧
    ∀ e ∈ bs, Nested e.nested)

variable {xs : List Element} {name limit : Nat} {p : Proposed}

theorem above_cons (prior : Option Account) (x : Element) (xs : List Element)
    (tail : Above (some (x.account.getD 0)) xs) :
    Above prior (x::xs) ↔ prior.any (fun p => decide ((x.account.getD 0).toNat ≤ p.toNat)) = false := by
  cases prior with
  | none => simp [Above]
  | some a =>
    simp only [Above,Option.mem_def,Option.some.injEq,forall_eq',ids,List.map_cons,
      List.forall_mem_cons,Option.any_some,decide_eq_false_iff_not,Nat.not_le]
    exact ⟨fun h => h.1,fun h => ⟨h,fun n mem => Nat.lt_trans h (tail _ rfl n mem)⟩⟩

theorem loop_iff (name : Nat) (prior : Option Account) (xs : List Element) :
    loop name prior xs = true ↔ Named name xs ∧ (ids xs).Pairwise (· < ·) ∧ Above prior xs := by
  induction xs generalizing prior with
  | nil => simp [loop,Named,ids,Above]
  | cons x xs ih =>
    have order : (ids (x::xs)).Pairwise (· < ·) ↔
        Above (some (x.account.getD 0)) xs ∧ (ids xs).Pairwise (· < ·) := by
      simp [ids,Above]
    have fields : Named name (x::xs) ↔ x.name = name ∧ x.account.isSome = true ∧ Named name xs := by
      simp [Named,and_assoc]
    have guarded (c b : Bool) : (if c then false else b) = true ↔ c = false ∧ b = true := by
      cases c <;> simp
    rw [loop,order,fields]
    have present : x.account.isNone = false ↔ x.account.isSome = true := by cases x.account <;> simp
    simp only [guarded,Bool.or_eq_false_iff,bne_eq_false_iff_eq,present,ih]
    constructor
    · rintro ⟨⟨hn,ha⟩,low,named,ordered,tail⟩
      exact ⟨⟨hn,ha,named⟩,⟨tail,ordered⟩,(above_cons _ _ _ tail).mpr low⟩
    · rintro ⟨⟨eq,has,named⟩,⟨tail,ordered⟩,high⟩
      exact ⟨⟨eq,has⟩,(above_cons _ _ _ tail).mp high,named,ordered,tail⟩

theorem valid_iff : valid name limit xs = true ↔ Canonical name limit xs := by
  simp [valid,Canonical,loop_iff,Above]

theorem unique (pass : Canonical name limit xs) : (ids xs).Nodup :=
  pass.2.2.imp Nat.ne_of_lt

theorem sorted (pass : Canonical name limit xs) {i j : Nat}
    (hi : i < (ids xs).length) (hj : j < (ids xs).length) (lt : i < j) :
    (ids xs)[i] < (ids xs)[j] :=
  List.pairwise_iff_getElem.mp pass.2.2 i j hi hj lt

theorem nested_iff (s : Signature) : nested s = true ↔ Nested s := by
  cases h : s.signers <;> simp [nested,Nested,h,valid_iff]

theorem arrays_iff : arrays p = true ↔ Good p := by
  cases hc : p.counterparty <;> cases hs : p.sponsor <;> cases hb : p.batch <;>
    simp [arrays,Good,hc,hs,hb,nested_iff,valid_iff,and_assoc]

theorem batch_shape (ok : Good p) {bs : List Batch} (present : p.batch = some bs) :
    bs.length ≤ 24 ∧ (ids (bs.map Batch.entry)).Nodup ∧
    ∀ e ∈ bs, e.entry.name = batchSigner ∧ e.entry.account.isSome = true ∧
      ∀ nested ∈ e.nested.signers,
        nested.length ≤ 32 ∧ (ids nested).Pairwise (· < ·) ∧ (ids nested).Nodup := by
  obtain ⟨shape,each⟩ := ok.2.2.2 bs present
  refine ⟨by simpa [batchLimit] using shape.1,unique shape,?_⟩
  intro e h
  have label := shape.2.1 e.entry (List.mem_map_of_mem h)
  refine ⟨label.1,label.2,?_⟩
  intro nested mem
  have good := each e h _ mem
  exact ⟨good.1,good.2.2,unique good⟩

def size (sig : Signature) := (sig.signers.getD []).length

def slots (p : Proposed) :=
  size p.direct + size (p.counterparty.getD {}) + size (p.sponsor.getD {}) +
    ((p.batch.getD []).map fun b => size b.nested).sum

theorem size_le (sig : Signature) (ok : Nested sig) : size sig ≤ multiLimit := by
  cases h : sig.signers with
  | none => simp [size,h]
  | some xs => simpa [size,h] using (ok xs h).1

theorem optional_le (s : Option Signature) (ok : ∀ v ∈ s, Nested v) :
    size (s.getD {}) ≤ multiLimit := by
  cases s with
  | none => decide
  | some s => exact size_le s (ok s rfl)

theorem batch_le (bs : List Batch) (ok : ∀ v ∈ bs, Nested v.nested) :
    (bs.map (fun e => size e.nested)).sum ≤ bs.length * multiLimit := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have one := size_le _ (ok b List.mem_cons_self)
    have tail := ih (fun e h => ok e (List.mem_cons_of_mem b h))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem capacity (ok : Good p) : slots p ≤ 864 := by
  have d := size_le _ ok.1
  have c := optional_le _ ok.2.1
  have s := optional_le _ ok.2.2.1
  have b : ((p.batch.getD []).map fun b => size b.nested).sum ≤ batchLimit * multiLimit := by
    cases h : p.batch with
    | none => decide
    | some bs =>
      have good := ok.2.2.2 bs h
      have width : bs.length ≤ batchLimit := by simpa using good.1.1
      exact Nat.le_trans (batch_le bs good.2) (Nat.mul_le_mul_right _ width)
  unfold slots
  unfold multiLimit at *
  unfold batchLimit at b
  omega

def entry (n : Nat) : Element := ⟨signer,some (BitVec.ofNat 160 n)⟩

theorem examples :
    arrays {} = true ∧ valid signer multiLimit [entry 1,entry 4] = true ∧
    valid signer multiLimit [entry 1,entry 1] = false ∧
    valid signer multiLimit [entry 4,entry 1] = false ∧
    valid signer multiLimit [⟨signer,none⟩] = false ∧
    valid batchSigner batchLimit [entry 1] = false ∧
    arrays {batch := some [⟨⟨batchSigner,some 2⟩,⟨some [entry 1,entry 1]⟩⟩]} = false := by decide

end XRPL.ProposalArrays
