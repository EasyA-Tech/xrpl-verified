import RootCodec
import Settlement

/-! Required AccountRoot fields before and after a direct native payment
or an ordinary fee claim. See ../RootEffects.md. -/
namespace XRPL.RootEffects
open SHAMap RootCodec
open PaymentPacket (Packet)

def clearPassword (flags : Nat) := flags &&& 0xfffeffff

def Compatible (a : Row) (id : Digest) (ledger : Nat) : Prop :=
  a.previousID = id → a.previousLedger = ledger

def thread (a : Row) (id : Digest) (ledger : Nat) : Row :=
  {a with previousID := id, previousLedger := ledger}

def debit (a : Row) (p : Packet) (f : Int) : Row :=
  {a with balance := a.balance - f, sequence := p.seq + 1}

def credit (b : Row) (p : Packet) : Row :=
  {b with balance := b.balance + p.amount, flags := clearPassword b.flags}

def send (a : Row) (p : Packet) : Row :=
  {debit a p p.fee with balance := a.balance - p.fee - p.amount}

def sent (a : Row) (p : Packet) (id : Digest) (ledger : Nat) : Row :=
  thread (send a p) id ledger

def received (b : Row) (p : Packet) (id : Digest) (ledger : Nat) : Row :=
  thread (credit b p) id ledger

def charged (a : Row) (p : Packet) (f : Int) (id : Digest) (ledger : Nat) : Row :=
  thread (debit a p f) id ledger

local instance digestDecEq : DecidableEq Digest := fun d e =>
  decidable_of_iff (List.ofFn d = List.ofFn e)
    ⟨fun h => SHAMap.ofFn_unique h,fun h => congrArg List.ofFn h⟩

/-- A previous reference is emitted only when threading changed the ID
    and the old ID was nonzero. -/
def change (k : Key) (a next : Row) : Footprint.Change :=
  ⟨digestWord k,if a.previousID = next.previousID then none else prior a,
    values a,values next⟩

def sortedPair (c d : Footprint.Change) : List Footprint.Change :=
  if c.key.toList < d.key.toList then [c,d] else [d,c]

def paymentChanges (src dst : Key) (a b : Row) (p : Packet) (id : Digest) (ledger : Nat) :=
  sortedPair (change src a (sent a p id ledger)) (change dst b (received b p id ledger))

def resetChanges (src : Key) (a : Row) (p : Packet) (f : Int) (id : Digest) (ledger : Nat) :=
  [change src a (charged a p f id ledger)]

variable {a b : Row} {p : Packet} {id : Digest} {ledger : Nat} {f : Int}

theorem clear_bits (flags i : Nat) (hi : i < 32) :
    (clearPassword flags).testBit i = if i = 16 then false else flags.testBit i := by
  have mask : (0xfffeffff : Nat) = (2^32-1) ^^^ 2^16 := by decide
  rw [clearPassword,Nat.testBit_and,mask,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
  by_cases h : i = 16
  · subst i
    simp
  simp [hi,h,Ne.symm h]

theorem cleared (flags : Nat) : (clearPassword flags / 65536 % 2 == 1) = false := by
  have bit := clear_bits flags 16 (by decide)
  rw [Nat.testBit_to_div_mod,if_pos rfl] at bit
  exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true
    (bit.symm.trans (decide_eq_true (eq_of_beq h))))

theorem project_sent (fit : p.seq+1 < 2^32) :
    project (sent a p id ledger) = Pipeline.srcAfter (project a) p := by
  simp only [Pipeline.srcAfter,Nat.mod_eq_of_lt fit]
  rfl

theorem project_received (b : Row) (p : Packet) (id : Digest) (ledger : Nat) :
    project (received b p id ledger) = Pipeline.dstAfter (project b) p := by
  simp [project,received,credit,thread,Pipeline.dstAfter,cleared]

theorem project_charged (fit : p.seq+1 < 2^32) :
    project (charged a p f id ledger) = FeeOnly.debited (project a) p f := by
  simp only [FeeOnly.debited,Nat.mod_eq_of_lt fit]
  rfl

theorem sent_valid (va : Valid a) (now : ledger < 2^32) (fit : p.seq + 1 < 2^32)
    (lo : 0 ≤ p.amount + p.fee) (hi : p.amount + p.fee ≤ a.balance) :
    Valid (sent a p id ledger) := by
  have bound := va.balance
  refine ⟨va.address,va.flags,fit,va.owners,?_,now⟩
  simp only [sent,thread,send]
  omega

theorem received_valid (vb : Valid b) (now : ledger < 2^32)
    (lo : 0 ≤ p.amount) (hi : b.balance + p.amount ≤ Accounting.cap) :
    Valid (received b p id ledger) := by
  have bound := vb.balance
  refine ⟨vb.address,Nat.lt_of_le_of_lt Nat.and_le_left vb.flags,vb.sequence,vb.owners,?_,now⟩
  exact ⟨Int.add_nonneg bound.1 lo,hi⟩

theorem charged_valid (va : Valid a) (now : ledger < 2^32) (fit : p.seq + 1 < 2^32)
    (lo : 0 ≤ f) (hi : f ≤ a.balance) : Valid (charged a p f id ledger) := by
  have bound := va.balance
  refine ⟨va.address,va.flags,fit,va.owners,?_,now⟩
  simp only [charged,thread,debit]
  omega


theorem sent_ordinary (src : Key) (a : Row) (p : Packet) (id : Digest) (ledger : Nat) :
    Footprint.Ordinary (change src a (sent a p id ledger)) :=
  ⟨rfl,rfl,Or.inl rfl⟩

theorem received_ordinary (dst : Key) (b : Row) (p : Packet) (id : Digest) (ledger : Nat) :
    Footprint.Ordinary (change dst b (received b p id ledger)) :=
  ⟨rfl,rfl,Or.inr rfl⟩

theorem charged_ordinary (src : Key) (a : Row) (p : Packet) (f : Int)
    (id : Digest) (ledger : Nat) :
    Footprint.Ordinary (change src a (charged a p f id ledger)) :=
  ⟨rfl,rfl,Or.inl rfl⟩

theorem payment_ordinary (src dst : Key) (a b : Row) (p : Packet) (id : Digest)
    (ledger : Nat) :
    (paymentChanges src dst a b p id ledger).length = 2 ∧
    ∀ c ∈ paymentChanges src dst a b p id ledger, Footprint.Ordinary c := by
  unfold paymentChanges sortedPair
  split <;> simp [sent_ordinary,received_ordinary]

theorem reset_ordinary (src : Key) (a : Row) (p : Packet) (f : Int)
    (id : Digest) (ledger : Nat) :
    (resetChanges src a p f id ledger).length = 1 ∧
    ∀ c ∈ resetChanges src a p f id ledger, Footprint.Ordinary c := by
  simp [resetChanges,charged_ordinary]

theorem payment_size (i code : Nat) (src dst : Key) (a b : Row) (p : Packet)
    (id : Digest) (ledger : Nat) :
    (Footprint.raw i code (paymentChanges src dst a b p id ledger)).length ≤ 291 := by
  obtain ⟨len,all⟩ := payment_ordinary src dst a b p id ledger
  exact (Footprint.payment_bounds i code (Nat.le_of_eq len)).2 all

theorem reset_size (i code : Nat) (src : Key) (a : Row) (p : Packet) (f : Int)
    (id : Digest) (ledger : Nat) :
    (Footprint.raw i code (resetChanges src a p f id ledger)).length ≤ 151 := by
  obtain ⟨len,all⟩ := reset_ordinary src a p f id ledger
  exact (Footprint.reset_bounds i code (Nat.le_of_eq len)).2 all

theorem lex_compare {x y : Blob} (ne : x ≠ y) : x < y ∨ y < x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => contradiction
    | cons => exact Or.inl List.Lex.nil
  | cons a x ih =>
    cases y with
    | nil => exact Or.inr List.Lex.nil
    | cons b y =>
      by_cases lt : a < b
      · exact Or.inl (List.Lex.rel lt)
      by_cases gt : b < a
      · exact Or.inr (List.Lex.rel gt)
      have eq : a = b := by omega
      subst b
      have tails : x ≠ y := fun h => ne (by rw [h])
      exact (ih tails).imp List.Lex.cons List.Lex.cons

def Sorted (cs : List Footprint.Change) : Prop :=
  cs.Pairwise (fun c d => c.key.toList < d.key.toList)

theorem sorted_pair {c d : Footprint.Change} (apart : c.key.toList ≠ d.key.toList) :
    Sorted (sortedPair c d) := by
  unfold sortedPair Sorted
  split
  · rename_i lt
    simp
    simpa using lt
  · rename_i ge
    have lt := (lex_compare apart).resolve_left ge
    simp
    simpa using lt

theorem payment_sorted {src dst : Key} (apart : src ≠ dst) (a b : Row) (p : Packet)
    (id : Digest) (ledger : Nat) : Sorted (paymentChanges src dst a b p id ledger) := by
  apply sorted_pair
  intro eq
  apply apart
  apply SHAMap.ofFn_unique
  simpa [change,digestWord] using eq

theorem reset_sorted (src : Key) (a : Row) (p : Packet) (f : Int) (id : Digest)
    (ledger : Nat) : Sorted (resetChanges src a p f id ledger) := by
  simp [Sorted,resetChanges]

/-- The early return keeps the current row. The debug assertion on that
    branch is isolated as Compatible. -/
def applyThread (a : Row) (id : Digest) (ledger : Nat) : Row × Option Footprint.Thread :=
  if a.previousID = id then (a,none) else (thread a id ledger,prior a)

theorem thread_exact (k : Key) (safe : Compatible a id ledger) :
    applyThread a id ledger = (thread a id ledger,(change k a (thread a id ledger)).prior) := by
  unfold applyThread
  by_cases h : a.previousID = id
  · have same : thread a id ledger = a := by
      unfold thread
      rw [← safe h,← h]
    rw [if_pos h,same]
    simp [change]
  simp [h,change,thread]

theorem no_reference (k : Key) (a next : Row) :
    (change k a next).prior = none ↔
      a.previousID = next.previousID ∨ a.previousID = zeroDigest := by
  unfold change
  simp only
  split
  · rename_i eq
    simp [eq]
  · rename_i ne
    simp [ne,prior_none_iff]

theorem previous_pair (k : Key) (a next : Row)
    (newID : a.previousID ≠ next.previousID) (old : a.previousID ≠ zeroDigest) :
    (change k a next).prior = some ⟨word 4 a.previousLedger,digestWord a.previousID⟩ := by
  simp [change,newID,prior_some old]

theorem payment_threading (src dst : Key) (p : Packet)
    (safeA : Compatible a id ledger) (safeB : Compatible b id ledger) :
    applyThread (send a p) id ledger =
      (sent a p id ledger,(change src a (sent a p id ledger)).prior) ∧
    applyThread (credit b p) id ledger =
      (received b p id ledger,(change dst b (received b p id ledger)).prior) :=
  ⟨thread_exact (a := send a p) src safeA,thread_exact (a := credit b p) dst safeB⟩

theorem reset_threading (src : Key) (p : Packet) (f : Int) (safe : Compatible a id ledger) :
    applyThread (debit a p f) id ledger =
      (charged a p f id ledger,(change src a (charged a p f id ledger)).prior) :=
  thread_exact (a := debit a p f) src safe

/-- Both rows already differ before the threading call. In particular,
    an unchanged password flag cannot hide the destination credit. -/
theorem payment_modified (seq : p.seq = a.sequence) (pos : 0 < p.amount) (b : Row) :
    send a p ≠ a ∧ credit b p ≠ b := by
  constructor
  · intro eq
    have same := congrArg Row.sequence eq
    change p.seq + 1 = a.sequence at same
    omega
  · intro eq
    have same := congrArg Row.balance eq
    change b.balance + p.amount = b.balance at same
    omega

theorem reset_modified (seq : p.seq = a.sequence) (f : Int) : debit a p f ≠ a := by
  intro eq
  have same := congrArg Row.sequence eq
  change p.seq + 1 = a.sequence at same
  omega

theorem payment_fields (a b : Row) (p : Packet) (id : Digest) (ledger : Nat) :
    let x := sent a p id ledger
    let y := received b p id ledger
    x.address = a.address ∧ x.flags = a.flags ∧ x.owners = a.owners ∧
    x.balance = a.balance - p.fee - p.amount ∧ x.sequence = p.seq + 1 ∧
    y.address = b.address ∧ y.flags = clearPassword b.flags ∧ y.owners = b.owners ∧
    y.balance = b.balance + p.amount ∧ y.sequence = b.sequence ∧
    x.previousID = id ∧ y.previousID = id ∧
    x.previousLedger = ledger ∧ y.previousLedger = ledger := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reset_fields (a : Row) (p : Packet) (f : Int) (id : Digest) (ledger : Nat) :
    let x := charged a p f id ledger
    x.address = a.address ∧ x.flags = a.flags ∧ x.owners = a.owners ∧
    x.balance = a.balance - f ∧ x.sequence = p.seq + 1 ∧
    x.previousID = id ∧ x.previousLedger = ledger := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


variable {e : Pipeline.Policy} {s u : Pipeline.State} {bs : List Nat} {out : FeeOnly.Result}

theorem payment_valid (ap : Pipeline.Applied e s bs p u (project a) (project b))
    (va : Valid a) (vb : Valid b) (now : ledger < 2^32) :
    Valid (sent a p id ledger) ∧ Valid (received b p id ledger) := by
  obtain ⟨_,_,_,_,fit,_,_,_,funds,_,sum,cap⟩ := ap.checks
  have pos : 0 < p.amount := ap.valid.amount.1
  have paid : 0 ≤ p.fee := ap.valid.fee.1
  simp only [project] at funds sum
  exact ⟨sent_valid va now fit (by omega) (by omega),received_valid vb now (by omega) (by omega)⟩

theorem reset_valid (claim : FeeOnly.Claim e s bs out (project a))
    (va : Valid a) (now : ledger < 2^32) :
    Valid (charged a out.packet out.fee id ledger) := by
  obtain ⟨_,lo,_,bal,_⟩ := FeeOnly.limits claim
  simp only [FeeOnly.debited,project] at bal
  exact charged_valid va now claim.ready.checks.fits lo (by omega)

theorem payment_projection (codec : Pipeline.CodecOK e) (ok : Mutation.canonical s.tree)
    (ap : Pipeline.Applied e s bs p u (project a) (project b))
    (va : Valid a) (vb : Valid b) (now : ledger < 2^32) (h : Hash) :
    let tx := TxMap.txID h (.paid p)
    let x := sent a p tx ledger
    let y := received b p tx ledger
    (RootCodec.decode (RootCodec.encode x)).map project = Pipeline.readAt e u (e.key p.src) ∧
    (RootCodec.decode (RootCodec.encode y)).map project = Pipeline.readAt e u (e.key p.dst) := by
  dsimp only
  obtain ⟨_,src,dst,_⟩ := Pipeline.effects codec ok ap
  obtain ⟨vx,vy⟩ := payment_valid (id := TxMap.txID h (.paid p)) ap va vb now
  obtain ⟨_,_,_,_,fit,_⟩ := ap.checks
  simp [src,dst,decode_encode vx,decode_encode vy,project_sent fit,project_received]

theorem reset_projection (codec : Pipeline.CodecOK e) (ok : Mutation.canonical s.tree)
    (claim : FeeOnly.Claim e s bs out (project a))
    (va : Valid a) (now : ledger < 2^32) (h : Hash) :
    let tx := TxMap.txID h (.charged out.packet out.fee)
    let x := charged a out.packet out.fee tx ledger
    (RootCodec.decode (RootCodec.encode x)).map project =
      Pipeline.readAt e out.post (e.key out.packet.src) := by
  dsimp only
  have source := (FeeOnly.source_only codec ok claim).2.1
  simp [source,decode_encode (reset_valid claim va now),project_charged claim.ready.checks.fits]

/-- Clearing an already unset bit leaves the entire 32-bit flag word intact. -/
theorem flag_unchanged (valid : Valid b) :
    b.flags = clearPassword b.flags ↔ (project b).passwordSpent = false := by
  have password : (project b).passwordSpent = b.flags.testBit 16 := by
    rw [Nat.testBit_to_div_mod]
    change (b.flags / 65536 % 2 == 1) = decide (b.flags / 65536 % 2 = 1)
    apply Bool.eq_iff_iff.mpr
    simp
  rw [password]
  constructor
  · intro eq
    conv => lhs; rw [eq,clear_bits _ _ (by decide)]
    rfl
  intro off
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lo : i < 32
  · rw [clear_bits _ _ lo]
    split
    · subst i
      exact off
    · rfl
  have hi (n : Nat) (bound : n < 2^32) : n.testBit i = false := by
    have reduced := Nat.testBit_mod_two_pow n 32 i
    rw [Nat.mod_eq_of_lt bound] at reduced
    simpa [lo] using reduced
  exact (hi _ valid.flags).trans
    (hi _ (Nat.lt_of_le_of_lt Nat.and_le_left valid.flags)).symm

def linkBytes (a : Row) (id : Digest) : Nat :=
  if a.previousID = id ∨ a.previousID = zeroDigest then 0 else 38

theorem link_length (k : Key) (a next : Row) :
    (if (change k a next).prior.isSome then 38 else 0) = linkBytes a next.previousID := by
  unfold linkBytes
  have law := no_reference k a next
  cases h : (change k a next).prior <;> simp [← law,h]

theorem seq_different {a next : Row} (va : Valid a) (vx : Valid next)
    (inc : next.sequence = a.sequence + 1) :
    (values a).seq ≠ (values next).seq := by
  intro same
  simp only [values] at same
  have eq := word_injective (n := 4) va.sequence vx.sequence same
  omega

theorem sent_size (k : Key) (va : Valid a) (vx : Valid (sent a p id ledger))
    (seq : p.seq = a.sequence) (spend : 0 < p.amount + p.fee) :
    (Footprint.modified (change k a (sent a p id ledger))).length = 102 + linkBytes a id := by
  have seqChange := seq_different va vx (congrArg Nat.succ seq)
  have balance : a.balance ≠ (sent a p id ledger).balance := by
    simp only [sent,thread,send]
    omega
  have dropChange := mt (drops_iff va vx).mp balance
  rw [Footprint.modified_size,link_length,Footprint.changed_size]
  simp only [change,seqChange,dropChange,if_neg]
  simp [values,sent,thread,send,debit]
  omega

theorem received_size (k : Key) (vb : Valid b) (vy : Valid (received b p id ledger))
    (pos : 0 < p.amount) :
    (Footprint.modified (change k b (received b p id ledger))).length =
      97 + linkBytes b id + (if (project b).passwordSpent then 5 else 0) := by
  have balance : b.balance ≠ (received b p id ledger).balance := by
    simp only [received,thread,credit]
    omega
  have dropChange := mt (drops_iff vb vy).mp balance
  have flags : (values b).flags = (values (received b p id ledger)).flags ↔
      (project b).passwordSpent = false := by
    rw [← flag_unchanged vb]
    simp only [values]
    exact ⟨word_injective (n := 4) vb.flags vy.flags,congrArg (word 4)⟩
  rw [Footprint.modified_size,link_length,Footprint.changed_size]
  simp only [change,dropChange,if_neg,flags]
  cases (project b).passwordSpent <;>
    simp [values,received,thread,credit] <;> omega

theorem charged_size (k : Key) (va : Valid a) (vx : Valid (charged a p f id ledger))
    (seq : p.seq = a.sequence) :
    (Footprint.modified (change k a (charged a p f id ledger))).length =
      93 + linkBytes a id + (if f = 0 then 0 else 9) := by
  have seqChange := seq_different va vx (congrArg Nat.succ seq)
  have dropChange : (values a).drops = (values (charged a p f id ledger)).drops ↔ f = 0 := by
    rw [drops_iff va vx]
    simp [charged,thread,debit]
    omega
  rw [Footprint.modified_size,link_length,Footprint.changed_size]
  simp only [change,seqChange,dropChange]
  by_cases h : f = 0 <;> simp [values,charged,thread,debit,h] <;> omega

theorem sorted_size (i code : Nat) (c d : Footprint.Change) :
    (Footprint.raw i code (sortedPair c d)).length =
      (Footprint.modified c).length + (Footprint.modified d).length + 11 := by
  rw [Footprint.raw,Metadata.length_encode]
  unfold sortedPair
  split <;> simp [Footprint.nodes,Nat.add_comm]

theorem exact_payment (i code : Nat) (src dst : Key)
    (ap : Pipeline.Applied e s bs p u (project a) (project b))
    (va : Valid a) (vb : Valid b) (now : ledger < 2^32) (id : Digest) :
    (Footprint.raw i code (paymentChanges src dst a b p id ledger)).length =
      210 + linkBytes a id + linkBytes b id + (if (project b).passwordSpent then 5 else 0) := by
  obtain ⟨vx,vy⟩ := payment_valid (id := id) ap va vb now
  have pos : 0 < p.amount := ap.valid.amount.1
  have fee : 0 ≤ p.fee := ap.valid.fee.1
  have seq : p.seq = a.sequence := ap.checks.2.2.2.1
  rw [paymentChanges,sorted_size,sent_size src va vx seq (by omega),received_size dst vb vy pos]
  omega

theorem exact_reset (i code : Nat) (src : Key)
    (claim : FeeOnly.Claim e s bs out (project a))
    (va : Valid a) (now : ledger < 2^32) (id : Digest) :
    (Footprint.raw i code (resetChanges src a out.packet out.fee id ledger)).length =
      104 + linkBytes a id + (if out.fee = 0 then 0 else 9) := by
  have vx := reset_valid (id := id) claim va now
  rw [Footprint.raw,Metadata.length_encode]
  simp only [resetChanges,Footprint.nodes,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,charged_size src va vx claim.ready.checks.seqEq]
  omega

end XRPL.RootEffects

#print axioms XRPL.RootEffects.payment_valid
#print axioms XRPL.RootEffects.reset_valid
#print axioms XRPL.RootEffects.payment_threading
#print axioms XRPL.RootEffects.reset_threading
#print axioms XRPL.RootEffects.payment_projection
#print axioms XRPL.RootEffects.reset_projection
#print axioms XRPL.RootEffects.payment_sorted
#print axioms XRPL.RootEffects.exact_payment
#print axioms XRPL.RootEffects.exact_reset
