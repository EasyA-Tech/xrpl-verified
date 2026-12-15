import PayDispatch
import PayOrdering

/-! Project the keyed state-table callbacks into the actual two- or
    one-object metadata model. Check no-op suppression before threading. -/
namespace XRPL.PayFootprint
open SHAMap (Key Digest)
open PayInput (Case Ready context)
open PayStage (images trial)
open GuardRoute (Stage)
open PayMetadata (tooLarge affected)
open RootEffects (paymentChanges resetChanges)

def emits (c : Case) (s : Stage) (k : Key) : Bool :=
  RootCodec.encode ((images c s).old k) != RootCodec.encode ((images c s).new k)

def entries (c : Case) (s : Stage) (id : Digest) :=
  PayMetadata.modifications (context c) (trial c s) (images c s) id c.height (emits c s)

def expected (c : Case) (s : Stage) (id : Digest) :=
  if s = .original then paymentChanges c.src c.dst c.a c.b c.p id c.height
  else resetChanges c.src c.a c.p c.p.fee id c.height

variable {c : Case} {s : Stage}

theorem changed (h : Ready c) (kc : Key × Accounting.Change)
    (hit : kc ∈ PayRows.events (context c) (trial c s)) :
    emits c s kc.1 = true := by
  obtain ⟨_,old,new⟩ := PayStage.snapshots h s kc hit
  rw [emits,bne_iff_ne]
  intro same
  have eq := RootCodec.injective old new same
  rcases (PayStage.ordered h kc).mp hit with rfl | ⟨rfl,rfl⟩
  · rw [(PayStage.origin c s).1] at eq
    have q := congrArg RootCodec.Row.sequence eq
    cases s <;>
      simp [images,PayStage.self,RootEffects.send,RootEffects.debit,h.before] at q
  · have q := congrArg RootCodec.Row.balance eq
    simp [PayStage.destination,images,PayStage.other h,RootEffects.credit] at q
    have := h.amount
    omega

theorem listed (h : Ready c) (s : Stage) (id : Digest) :
    entries c s id = (PayStage.trace c s).map
      (fun kc => RootEffects.change kc.1 ((images c s).old kc.1)
        (RootEffects.thread ((images c s).new kc.1) id c.height)) := by
  rw [entries,PayMetadata.modifications,List.filter_eq_self.mpr (changed h),PayStage.visited h]

theorem exact_entries (h : Ready c) (s : Stage) (id : Digest) :
    entries c s id = expected c s id := by
  rw [listed h]
  cases s with
  | original =>
    rw [expected,if_pos rfl,paymentChanges,PayOrdering.pair c.src c.dst _ _ rfl rfl]
    simp only [PayStage.trace,PayOps.payEvents,PayOps.ordered]
    split <;> simp only [List.map_cons,List.map_nil,images,PayStage.self,
      PayStage.other h] <;> rfl
  | _ =>
    simp [PayStage.trace,PayOps.resetEvents,expected,resetChanges,PayStage.self,images]
    rfl

theorem count (h : Ready c) (s : Stage) (id : Digest) :
    affected (trial c s) = (entries c s id).length ∧
    (entries c s id).length = if s = .original then 2 else 1 := by
  have n := PayStage.count h s
  rw [InvariantView.changes,StateTable.visit_size] at n
  rw [exact_entries h]
  have len : (expected c s id).length = if s = .original then 2 else 1 := by
    unfold expected
    split
    · exact (RootEffects.payment_ordinary ..).1
    · exact (RootEffects.reset_ordinary ..).1
  exact ⟨n.trans len.symm,len⟩

theorem small (h : Ready c) (s : Stage) :
    affected (trial c s) ≤ 5200 := by
  obtain ⟨eq,sz⟩ := count h s SHAMap.zeroDigest
  rw [eq,sz]
  split <;> decide

theorem flags (h : Ready c) (s : Stage) (id : Digest) (i code : Nat) :
    tooLarge i code (entries c s id) = false := by
  rw [exact_entries h,expected]
  have ok := PayMetadata.flags i code c.src c.dst c.a c.b c.p c.p.fee id c.height
  split
  · exact ok.1
  · exact ok.2

theorem thread_valid {a : RootCodec.Row} (h : Ready c) (v : RootCodec.Valid a) (id : Digest) :
    RootCodec.Valid (RootEffects.thread a id c.height) :=
  ⟨v.address,v.flags,v.sequence,v.owners,v.balance,h.width⟩

/-- A prior transaction contributes 38 bytes exactly when a new,
    nonzero predecessor is recorded on this modification. -/
def bytes (c : Case) (s : Stage) (id : Digest) : Nat :=
  if s = .original then 210 + RootEffects.linkBytes c.a id + RootEffects.linkBytes c.b id +
      (if (RootCodec.project c.b).passwordSpent then 5 else 0)
  else 104 + RootEffects.linkBytes c.a id + (if c.p.fee = 0 then 0 else 9)

theorem exact_length (h : Ready c) (s : Stage) (id : Digest) (i code : Nat) :
    (Footprint.raw i code (entries c s id)).length = bytes c s id := by
  obtain ⟨a,b,r⟩ := PayInput.writes h
  have spend : 0 < c.p.amount + c.p.fee := by have := h.amount; have := h.cost; omega
  have src := RootEffects.sent_size c.src h.oldA (thread_valid h a id) h.before.symm spend
  have dst := RootEffects.received_size c.dst h.oldB (thread_valid h b id) h.amount
  have fee := RootEffects.charged_size c.src h.oldA (thread_valid h r id) h.before.symm
  rw [exact_entries h,expected,bytes]
  split
  · rw [paymentChanges,RootEffects.sorted_size,src,dst]
    omega
  · rw [resetChanges,Footprint.raw,Metadata.length_encode]
    simp only [Footprint.nodes,List.map_cons,List.map_nil,List.flatten_cons,
      List.flatten_nil,List.append_nil,fee]
    omega

theorem upper (h : Ready c) (s : Stage) (id : Digest) (i code : Nat) :
    (Footprint.raw i code (entries c s id)).length ≤ if s = .original then 291 else 151 := by
  rw [exact_entries h,expected]
  split
  · exact RootEffects.payment_size ..
  · exact RootEffects.reset_size ..

section Dispatch
open PayDispatch (observed data stage plan profile retained code request)

def body (c : Case) (id : Digest) (i : Nat) :=
  Footprint.raw i (code c).toNat (entries c (stage c) id)

theorem first (h : Ready c) (id : Digest) (i : Nat) (dry : Bool) :
    PayMetadata.candidate (context c) (data c) (observed c id i dry) = retained c := by
  rw [PayDispatch.measured h]
  exact PayDispatch.first h dry

theorem first_bytes (h : Ready c) (id : Digest) (i : Nat) (dry : Bool) :
    let prior := PayMetadata.candidate (context c) (data c) (observed c id i dry)
    PayMetadata.encoded (profile c id i) prior.code prior.fee = body c id i := by
  dsimp only
  rw [first h,body,exact_entries h]
  simp only [PayMetadata.encoded,PayMetadata.changes,profile,retained,code,stage,expected]
  by_cases blocked : PayDispatch.blocked c = true
  · simp only [if_pos blocked]; rfl
  · simp only [if_neg blocked]

theorem second_bytes (h : Ready c) (id : Digest) (i : Nat) (dry : Bool) :
    let g := PayMetadata.config (context c) (data c) (observed c id i dry)
    PayMetadata.encoded (profile c id i) 145 g.metadataReset.fee =
      Footprint.raw i 145 (entries c .large id) := by
  dsimp only
  rw [PayDispatch.measured h,exact_entries h]
  have f : (PayMetadata.config (context c) (data c) (request c dry)).metadataReset.fee =
      c.p.fee := by
    change (ResetSafety.reset (PayInput.payer c)
      (InvariantFallback.checked (plan c dry).entry (PayDispatch.config c dry)).fee).fee = _
    rw [PayDispatch.first h]
    change (ResetSafety.reset (PayInput.payer c) c.p.fee).fee = _
    rw [PayInput.reset h]
  rw [f]
  rfl

theorem linked (h : Ready c) (id : Digest) (i : Nat) (dry : Bool) :
    let m := observed c id i dry
    m.affected = affected (trial c .original) ∧
    m.firstLarge = decide (918744 < (body c id i).length) ∧
    m.secondLarge = tooLarge i 145 (entries c .large id) ∧
    m.affected ≤ 5200 ∧ m.firstLarge = false ∧ m.secondLarge = false := by
  have eq := PayMetadata.first_measure (context c) (data c)
    {request c dry with affected := (InvariantView.changes (context c) (trial c .original)).length}
    (profile c id i)
  change (observed c id i dry).firstLarge = decide (918744 <
    (PayMetadata.encoded (profile c id i)
      (PayMetadata.candidate (context c) (data c) (observed c id i dry)).code
      (PayMetadata.candidate (context c) (data c) (observed c id i dry)).fee).length) ∧
    (observed c id i dry).secondLarge = decide (918744 <
    (PayMetadata.encoded (profile c id i) 145
      (PayMetadata.config (context c) (data c) (observed c id i dry)).metadataReset.fee).length) at eq
  rw [first_bytes h,second_bytes h] at eq
  refine ⟨?_,eq.1,eq.2,?_⟩
  · change (InvariantView.changes (context c) (trial c .original)).length = _
    exact StateTable.visit_size ..
  rw [PayDispatch.measured h]
  exact ⟨by change 2 ≤ 5200; decide,rfl,rfl⟩

theorem stored (h : Ready c) (id : Digest) {i : Nat} (fit : i < 2^32) :
    Metadata.decode (body c id i) =
      some (i,(code c).toNat,Footprint.nodes (entries c (stage c) id)) ∧
    (body c id i).length = bytes c (stage c) id ∧
    (body c id i).length ≤ 291 ∧
    ((code c) = 0 ∨ (100 < code c ∧ code c ≤ 255)) := by
  have range : code c = 0 ∨ (100 < code c ∧ code c ≤ 255) := by
    unfold code
    split <;> omega
  have cap := upper h (stage c) id i (code c).toNat
  exact ⟨Metadata.roundtrip _ _ _ fit (by omega),exact_length h _ _ _ _,
    Nat.le_trans cap (by split <;> decide),range⟩

end Dispatch

theorem compatible (h : Ready c) (id : Digest)
    (a : RootEffects.Compatible c.a id c.height)
    (b : RootEffects.Compatible c.b id c.height)
    (kc : Key × Accounting.Change)
    (hit : kc ∈ PayRows.events (context c) (trial c s)) :
    let old := (images c s).old kc.1
    let next := (images c s).new kc.1
    let threaded := RootEffects.thread next id c.height
    RootEffects.applyThread next id c.height =
      (threaded,(RootEffects.change kc.1 old threaded).prior) := by
  obtain ⟨src,dst⟩ := RootEffects.payment_threading c.src c.dst c.p a b
  have fee := RootEffects.reset_threading c.src c.p c.p.fee a
  rcases (PayStage.ordered h kc).mp hit with rfl | ⟨rfl,rfl⟩
  · dsimp only
    rw [(PayStage.origin c s).1]
    cases s <;> simp only [images,PayStage.self]
    · exact src
    · exact fee
    · exact fee
  simp only [images,PayStage.destination,PayStage.other h]
  exact dst

end XRPL.PayFootprint
