import PaySequence

/-! A finite traversal of the supplied account tree. A payload outside
    the required-field AccountRoot decoder contributes no sequence. -/
namespace XRPL.PositiveScan
open SHAMap (Key Blob Tree lookup selectBranch)
open Mutation (Region layout canonical)
open PaySequence (Positive)
open RootCodec (decode)
open SHAHalf (hash)
open LedgerPayment (Config auth)

def zeros : Tree → List Key
  | .empty => []
  | .leaf data k => if (decode data).any (fun r => r.sequence == 0) then [k] else []
  | .inner c => (List.ofFn (fun i => zeros (c i))).flatten

def check (t : Tree) : Bool := (zeros t).isEmpty

variable {t : Tree} {k : Key} {P : Region} {d : Nat}

theorem branch {c : SHAMap.Branch → Tree} :
    k ∈ zeros (.inner c) ↔ ∃ i, k ∈ zeros (c i) := by
  rw [zeros,List.mem_flatten]
  constructor
  · rintro ⟨sub,mem,hit⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨i,hit⟩
  · rintro ⟨i,hit⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hit⟩

theorem leaf {payload : Blob} {q : Key} :
    k ∈ zeros (.leaf payload q) ↔ q = k ∧
      ∃ r, decode payload = some r ∧ r.sequence = 0 := by
  cases h : decode payload with
  | none => simp [zeros,h]
  | some r =>
    by_cases yes : r.sequence = 0 <;> simp [zeros,h,yes]
    exact eq_comm

theorem locate (ok : layout P d t) :
    k ∈ zeros t ↔ ∃ payload r, lookup k d t = some payload ∧
      decode payload = some r ∧ r.sequence = 0 := by
  induction t generalizing d P with
  | empty => simp [zeros,lookup]
  | leaf data q =>
    rw [leaf,lookup]
    by_cases same : q = k <;> simp [same]
  | inner c ih =>
    rw [layout] at ok
    rw [branch]
    constructor
    · rintro ⟨i,hit⟩
      obtain ⟨payload,r,found,more⟩ := (ih i (ok.2 i)).mp hit
      exact ⟨payload,r,Mutation.lift_child ok found,more⟩
    · rintro ⟨payload,r,found,more⟩
      rw [lookup,if_pos ok.1] at found
      exact ⟨selectBranch k d,(ih _ (ok.2 _)).mpr ⟨payload,r,found,more⟩⟩

theorem found (can : canonical t) (k : Key) :
    k ∈ zeros t ↔ PaySequence.seq t k = some 0 := by
  rw [locate can.1.1,PaySequence.seq_iff]
  simp only [RootView.read,Option.bind_eq_some]
  constructor
  · rintro ⟨payload,r,raw,dec,n⟩
    exact ⟨r,⟨payload,raw,dec⟩,n⟩
  rintro ⟨r,⟨payload,raw,dec⟩,n⟩
  exact ⟨payload,r,raw,dec,n⟩

theorem check_iff (can : canonical t) : check t = true ↔ Positive t := by
  simp [check,List.eq_nil_iff_forall_not_mem,PaySequence.positive_iff,found can]

theorem witness (can : canonical t) (bad : check t = false) :
    ∃ k ∈ zeros t, ∃ r, RootCodec.Valid r ∧ r.sequence = 0 ∧
      lookup k 0 t = some (RootCodec.encode r) ∧
      RootView.check hash k (SHAMap.root hash t) (AccountJournal.proofFor hash t k) = some r := by
  have notEmpty : zeros t ≠ [] := fun eq => by simp [check,eq] at bad
  obtain ⟨key,mem⟩ := List.exists_mem_of_ne_nil _ notEmpty
  obtain ⟨r,hit,n⟩ := PaySequence.seq_iff.mp ((found can key).mp mem)
  obtain ⟨valid,raw⟩ := RootView.read_iff.mp hit
  exact ⟨key,mem,r,valid,n,raw,(RootView.opening ..).trans hit⟩

/-- A retained payment can remove the source from this list if its
    initial sequence was zero. No other key changes zero membership. -/
theorem remaining {e : StoredPayment.Crypto} {f : StoredPolicy.Fees}
    {par : Finality.Header} {clock : Seal.Timing} {bs : List Nat}
    {p : PaymentPacket.Packet} {x y : RootCodec.Row} {rules : Activation.Rules}
    {old hist : Option SkipEntry.Row} {b : Seal.Block} {ms : List Record.Mark}
    (h : PayBlock.Result rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist) (k : Key) :
    k ∈ zeros b.state.tree ↔ k ∈ zeros t ∧ k ≠ e.index p.src := by
  obtain ⟨_,closed⟩ := h.closed
  rw [found h.header.reproduced.ok,found closed.start.storedOk,
    PaySequence.sequence h loaded]
  by_cases same : k = e.index p.src
  · rw [if_pos ((TreeUpdate.sameKey_iff ..).mpr same)]
    simp [same]
  rw [if_neg (mt (TreeUpdate.sameKey_iff ..).mp same)]
  simp [same]

variable {cfg : Config} {par : Finality.Header} {clock : Seal.Timing}
  {bs : List Nat} {ms : List Record.Mark} {b : Seal.Block}

theorem reduced (can : canonical t)
    (apart : HistoryPayment.Apart hash (auth cfg).index par.seq.val)
    (ok : check t = true) :
    PayLedger.build cfg par clock t bs = HistoryPayment.build cfg par clock t bs := by
  apply Classical.byContradiction
  intro different
  obtain ⟨_,_,_,_,_,_,_,ready,_,zero⟩ := (PayLedger.differs_iff can apart).mp different
  exact (check_iff can).mp ok _ _ ready.packet.dst zero

theorem preserved (can : canonical t)
    (apart : HistoryPayment.Apart hash (auth cfg).index par.seq.val)
    (ok : check t = true) (hit : PayLedger.build cfg par clock t bs = some (ms,b)) :
    check b.state.tree = true ∧
    ∃ p nodes, PaymentPacket.decode bs = some p ∧ ms = [⟨.paid p,0,nodes⟩] := by
  obtain ⟨old,hist,f,p,x,y,loaded,_,step,_⟩ := (PayBlock.build_iff can apart).mp hit
  have pos := (check_iff can).mp ok
  exact ⟨(check_iff step.header.reproduced.ok).mpr (PaySequence.preserve step loaded pos),
    p,_,(PaymentPacket.decode_iff ..).mpr ⟨step.admission.valid,step.admission.wire⟩,
    (PaySequence.mark step pos).1⟩

theorem example_pair :
    check (RootExample.stored PipelineWitness.index PaymentPacket.fixture
      RootExample.demoSource RootExample.demoDest) = true :=
  (check_iff PaySequence.example_pair.1).mpr PaySequence.example_pair.2.1

end XRPL.PositiveScan
