import PayBlock
import RootTotals

/-! Sequence numbers of every supported AccountRoot in the stored tree.
    A missing or differently encoded key stays distinct from sequence zero. -/
namespace XRPL.PaySequence
open SHAMap (Key Tree Digest lookup)
open RootCodec (Row)
open RootView (read)
open TreeUpdate (sameKey sameKey_iff)
open PaymentPacket (Packet)
open StoredPayment (Crypto)
open PaySchedule (input)
open PayDispatch (blocked)
open PayBlock (Result)
open SHAHalf (hash)

def Positive (t : Tree) : Prop := ∀ k x, read t k = some x → x.sequence ≠ 0

noncomputable def seq (t : Tree) (k : Key) : Option Nat := (read t k).map RootCodec.Row.sequence

/-- Maintenance is invisible to the decoder on each key it writes. -/
def Neutral (t u : Tree) (edits : List Mutation.Edit) : Prop :=
  ∀ ed ∈ edits, read u ed.key = read t ed.key

variable {e : Crypto} {f : StoredPolicy.Fees} {par : Finality.Header}
  {t u : Tree} {bs : List Nat} {p : Packet} {x y : Row} {clock : Seal.Timing}
  {rules : Activation.Rules} {ms : List Record.Mark} {b : Seal.Block}
  {edits : List Mutation.Edit} {old hist : Option SkipEntry.Row} {k : Key}

theorem seq_iff {n : Nat} :
    seq t k = some n ↔ ∃ r, read t k = some r ∧ r.sequence = n := Option.map_eq_some

theorem encoded {n : Nat} :
    seq t k = some n ↔ ∃ r, RootCodec.Valid r ∧
      lookup k 0 t = some (RootCodec.encode r) ∧ r.sequence = n := by
  simp only [seq_iff,RootView.read_iff,and_assoc]

theorem positive_iff : Positive t ↔ ∀ k, seq t k ≠ some 0 := by
  constructor
  · intro yes key hit
    obtain ⟨a,got,zero⟩ := seq_iff.mp hit
    exact yes key a got zero
  · intro yes key a got zero
    exact yes key (seq_iff.mpr ⟨a,got,zero⟩)

theorem bounded {n : Nat} (hit : seq t k = some n) : n < 2^32 := by
  obtain ⟨a,got,rfl⟩ := seq_iff.mp hit
  exact (RootView.read_iff.mp got).1.sequence

theorem read_account {d : Digest} (proof : PayEvidence.Account t d k x) :
    read t k = some x := RootView.read_iff.mpr ⟨proof.aligned.valid,proof.raw⟩

theorem sender_sequence (c : PayInput.Case) :
    (PayEvidence.resultA c).sequence = c.p.seq + 1 := by
  unfold PayEvidence.resultA PayEffects.sender
  split <;> rfl

theorem recipient_sequence (c : PayInput.Case) :
    (PayEvidence.resultB c).sequence = c.b.sequence := by
  unfold PayEvidence.resultB PayEffects.recipient
  split <;> rfl

theorem source (h : Result rules e f par clock t bs p x y edits ms b) :
    seq t (e.index p.src) = some p.seq ∧
    seq b.state.tree (e.index p.src) = some (p.seq+1) ∧ p.seq+1 < 2^32 :=
  ⟨seq_iff.mpr ⟨x,h.admission.src,h.protocol.ready.before⟩,
   seq_iff.mpr ⟨_,read_account h.rows.posted,sender_sequence _⟩,h.protocol.ready.next⟩

theorem destination (h : Result rules e f par clock t bs p x y edits ms b) :
    seq t (e.index p.dst) = some y.sequence ∧
    seq b.state.tree (e.index p.dst) = some y.sequence :=
  ⟨seq_iff.mpr ⟨y,h.admission.dst,rfl⟩,
    seq_iff.mpr ⟨_,read_account h.rows.received,recipient_sequence _⟩⟩

theorem word (h : Result rules e f par clock t bs p x y edits ms b) :
    let next := (BitVec.ofNat 32 p.seq + 1).toNat
    next = p.seq+1 ∧ next ≠ 0 ∧ seq b.state.tree (e.index p.src) = some next := by
  obtain ⟨_,out,room⟩ := source h
  dsimp only
  rw [PayRead.sequence,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show p.seq < 2^32 by omega),Nat.mod_eq_of_lt room]
  exact ⟨rfl,by omega,out⟩

theorem unblocked (h : Result rules e f par clock t bs p x y edits ms b) (pos : Positive t) :
    blocked (input rules e par t p x y) = false := by
  have dest := pos _ _ h.admission.dst
  rw [Bool.eq_false_iff,Ne,PayDispatch.failed_iff]
  exact fun bad => dest bad.2

theorem paid (h : Result rules e f par clock t bs p x y edits ms b) (pos : Positive t) :
    let c := input rules e par t p x y
    PayDispatch.code c = 0 ∧ PayDispatch.stage c = .original ∧
    PayExecute.receipt c = .paid p ∧
    InvariantDispatch.Correct .full (PayDispatch.test c .original) := by
  have ok := unblocked h pos
  refine ⟨?_,?_,?_,h.protocol.original.mpr ok⟩
  · simp [PayDispatch.code,ok]
  · simp [PayDispatch.stage,ok]
  · dsimp only
    rw [PayExecute.receipt,if_neg (by simp [ok])]
    rfl

theorem no_account {a : Option SkipEntry.Row}
    (eq : lookup k 0 t = a.map SkipEntry.encode) : read t k = none := by
  cases a <;> simp [RootView.read,eq,PayMaintenance.disjoint]

theorem skip
    (h : Result rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist)
    {ed : Mutation.Edit} (mem : ed ∈ SkipClose.plan hash par old hist) :
    read t ed.key = none ∧ read b.state.tree ed.key = none := by
  have seen := HistoryPayment.present loaded
  obtain ⟨⟨_,pre⟩,⟨post,next⟩⟩ := PayMaintenance.known mem seen
  obtain ⟨_,closed⟩ := h.closed
  have after := (SkipClose.inclusion closed seen mem).1
  exact ⟨no_account pre,no_account (a := some post) (after.trans next)⟩

theorem neutral
    (h : Result rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist) :
    Neutral t b.state.tree (SkipClose.plan hash par old hist) := by
  intro ed mem
  obtain ⟨pre,post⟩ := skip h loaded mem
  exact post.trans pre.symm

theorem untouched (h : Result rules e f par clock t bs p x y edits ms b)
    (safe : Neutral t b.state.tree edits)
    (src : k ≠ e.index p.src) (dst : k ≠ e.index p.dst) :
    read b.state.tree k = read t k := by
  by_cases hit : ∃ ed ∈ edits, ed.key = k
  · obtain ⟨ed,mem,rfl⟩ := hit
    exact safe ed mem
  have same := h.rows.frame k src (fun _ => dst) (fun ed mem eq => hit ⟨ed,mem,eq⟩)
  rw [RootView.read,RootView.read,same]

theorem every (h : Result rules e f par clock t bs p x y edits ms b)
    (safe : Neutral t b.state.tree edits) (k : Key) :
    seq b.state.tree k = if sameKey k (e.index p.src) then some (p.seq+1) else seq t k := by
  by_cases src : k = e.index p.src
  · rw [if_pos ((sameKey_iff ..).mpr src),src]
    exact (source h).2.1
  rw [if_neg (mt (sameKey_iff ..).mp src)]
  by_cases dst : k = e.index p.dst
  · rw [dst]
    exact (destination h).2.trans (destination h).1.symm
  rw [seq,seq,untouched h safe src dst]

theorem sequence
    (h : Result rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist) (k : Key) :
    seq b.state.tree k = if sameKey k (e.index p.src) then some (p.seq+1) else seq t k :=
  every h (neutral h loaded) k

theorem plain (h : Result rules e f par clock t bs p x y [] ms b) (k : Key) :
    seq b.state.tree k = if sameKey k (e.index p.src) then some (p.seq+1) else seq t k :=
  every h (by simp [Neutral]) k

theorem preserve_iff (h : Result rules e f par clock t bs p x y edits ms b)
    (safe : Neutral t b.state.tree edits) :
    Positive b.state.tree ↔ ∀ k, k ≠ e.index p.src → seq t k ≠ some 0 := by
  rw [positive_iff]
  constructor
  · intro yes j other
    have after := yes j
    rw [every h safe,if_neg (mt (sameKey_iff ..).mp other)] at after
    exact after
  intro yes j
  rw [every h safe]
  split
  · simp
  · exact yes j (mt (sameKey_iff ..).mpr (by assumption))

theorem preserve
    (h : Result rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist)
    (pos : Positive t) : Positive b.state.tree :=
  (preserve_iff h (neutral h loaded)).mpr fun k _ => positive_iff.mp pos k

theorem plain_positive (h : Result rules e f par clock t bs p x y [] ms b)
    (pos : Positive t) : Positive b.state.tree :=
  (preserve_iff h (by simp [Neutral])).mpr fun k _ => positive_iff.mp pos k

/-- The optional value preserves absence, while the previous numeric
    counter projection reads absence as zero. -/
theorem numeric (t : Tree) (k : Key) : RootTotals.counter t k = (seq t k).getD 0 := by
  rw [RootTotals.counter,RootTotals.decoded,seq]

theorem absent (h : Result rules e f par clock t bs p x y edits ms b)
    (safe : Neutral t b.state.tree edits) (k : Key) :
    seq b.state.tree k = none ↔ seq t k = none := by
  rw [every h safe]
  split
  · rename_i eq
    rw [(sameKey_iff ..).mp eq,(source h).1]
    simp
  rfl

theorem posted (h : Result rules e f par clock t bs p x y edits ms b)
    (safe : Neutral t b.state.tree edits) {n : Nat} (pre : seq t k = some n) :
    seq b.state.tree k = some (n + (sameKey k (e.index p.src)).toNat) ∧
    n + (sameKey k (e.index p.src)).toNat < 2^32 := by
  suffices post : seq b.state.tree k = some (n + (sameKey k (e.index p.src)).toNat) from
    ⟨post,bounded post⟩
  rw [every h safe]
  cases eq : sameKey k (e.index p.src)
  · exact pre
  · have matchSeq := pre
    rw [(sameKey_iff ..).mp eq,(source h).1] at matchSeq
    rw [← Option.some.inj matchSeq]
    rfl

theorem counter (h : Result rules e f par clock t bs p x y edits ms b)
    (safe : Neutral t b.state.tree edits) (k : Key) :
    RootTotals.counter b.state.tree k =
      RootTotals.counter t k + (sameKey k (e.index p.src)).toNat := by
  rw [numeric,numeric,every h safe]
  cases eq : sameKey k (e.index p.src)
  · rfl
  · have prev : seq t k = some p.seq := by
      rw [(sameKey_iff ..).mp eq]
      exact (source h).1
    rw [prev]
    rfl

theorem monotone
    (h : Result rules e f par clock t bs p x y (SkipClose.plan hash par old hist) ms b)
    (loaded : HistoryPayment.Loaded hash t par.seq.val old hist) (k : Key) :
    RootTotals.counter t k ≤ RootTotals.counter b.state.tree k := by
  rw [counter h (neutral h loaded)]
  exact Nat.le_add_right ..

theorem high (h : Result rules e f par clock t bs p x y edits ms b) :
    RootTotals.counter t (e.index p.src) = p.seq ∧
    p.seq < RootTotals.counter b.state.tree (e.index p.src) ∧
    RootTotals.counter b.state.tree (e.index p.src) < 2^32 := by
  rw [numeric,numeric,(source h).1,(source h).2.1]
  exact ⟨rfl,Nat.lt_succ_self _,(source h).2.2⟩

theorem advanced (h : Result rules e f par clock t bs p x y edits ms b)
    {e' : Crypto} {f' : StoredPolicy.Fees} {par' : Finality.Header} {bs' : List Nat}
    {p' : Packet} {x' y' : Row}
    (post : StoredPayment.Accepted e' f' par' b.state.tree bs' p' x' y')
    (same : e'.index p'.src = e.index p.src) : p'.seq = p.seq+1 := by
  have readNext : seq b.state.tree (e'.index p'.src) = some p'.seq :=
    seq_iff.mpr ⟨_,post.src,post.admitted.2.2.2.1.symm⟩
  rw [same,(source h).2.1] at readNext
  exact (Option.some.inj readNext).symm

theorem no_replay (h : Result rules e f par clock t bs p x y edits ms b)
    (f' : StoredPolicy.Fees) (par' : Finality.Header) :
    StoredPayment.check e f' par' b.state.tree bs = none := by
  cases eq : StoredPayment.check e f' par' b.state.tree bs with
  | none => rfl
  | some data =>
    obtain ⟨q,a,d⟩ := data
    have post := StoredPayment.check_iff.mp eq
    have same : p = q := (PaymentPacket.encode_injective h.admission.valid post.valid)
      (h.admission.wire.symm.trans post.wire)
    subst q
    have late := advanced h post rfl
    omega

theorem mark (h : Result rules e f par clock t bs p x y edits ms b) (pos : Positive t) :
    let c := input rules e par t p x y
    ms = [⟨.paid p,0,Footprint.nodes (PayResult.changes c)⟩] ∧
    Metadata.decode (PayFootprint.body c (PayExecute.id c) 0) =
      some (0,0,Footprint.nodes (PayResult.changes c)) := by
  obtain ⟨code,_,receipt,_⟩ := paid h pos
  have only := h.transaction.only
  have label := h.transaction.decoded
  rw [PayResult.mark,code,receipt] at only
  rw [code] at label
  exact ⟨only,label⟩

theorem pair {a d : Key} (ne : a ≠ d) (old : RootCodec.Valid x) (dest : RootCodec.Valid y)
    (left : x.sequence ≠ 0) (right : y.sequence ≠ 0) :
    let s := TreeUpdate.pair a (RootCodec.encode x) d (RootCodec.encode y)
    Mutation.canonical s ∧ Positive s ∧
    read s a = some x ∧ read s d = some y := by
  let s := TreeUpdate.pair a (RootCodec.encode x) d (RootCodec.encode y)
  obtain ⟨valid,src,dst⟩ := TreeUpdate.pair_rows ne old dest
  rw [StoredPayment.row] at src dst
  refine ⟨valid,?_,src,dst⟩
  intro k r hit
  by_cases ha : k = a
  · rw [ha,src] at hit
    exact (Option.some.inj hit) ▸ left
  by_cases hd : k = d
  · rw [hd,dst] at hit
    exact (Option.some.inj hit) ▸ right
  have writes := (TreeUpdate.pair_eq ne (RootCodec.encode x) (RootCodec.encode y)).symm
  have no : lookup k 0 s = lookup k 0 .empty := by
    refine Mutation.untouched Mutation.empty_canonical.1 writes ?_
    intro ed mem
    simp at mem
    rcases mem with rfl | rfl
    · exact Ne.symm ha
    exact Ne.symm hd
  change read s k = some r at hit
  rw [RootView.read,no] at hit
  contradiction

theorem example_pair :
    let p := PaymentPacket.fixture
    let k := PipelineWitness.index
    let s := RootExample.stored k p RootExample.demoSource RootExample.demoDest
    Mutation.canonical s ∧ Positive s ∧
    seq s (k p.src) = some 1 ∧ seq s (k p.dst) = some 3 := by
  have h := RootExample.demo_profile
  obtain ⟨can,pos,one,three⟩ := pair h.apart h.source h.dest
    (by decide) (by decide)
  exact ⟨can,pos,seq_iff.mpr ⟨_,one,rfl⟩,seq_iff.mpr ⟨_,three,rfl⟩⟩

end XRPL.PaySequence
