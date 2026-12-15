import Roster
import FeeOnly

/-! Interleaved closed-ledger effects of three externally selected outcomes.
    The selection of a branch is outside this model. See ../Settlement.md. -/
namespace XRPL.Settlement
open SHAMap AccountJournal PaymentPacket Pipeline
open scoped Classical
noncomputable section

inductive Route where
  | payment
  | reset (tentative : State) (prior : Option Int)
  | discard

structure Attempt where
  bytes : List Nat
  route : Route

inductive Receipt where
  | paid (p : Packet)
  | charged (p : Packet) (actual : Int)

def packet : Receipt → Packet
  | .paid p | .charged p _ => p

def fee : Receipt → Int
  | .paid p => p.fee
  | .charged _ f => f

/-- Accounting projection only. A reset contributes a single affected key,
    zero transferred drops and the actual charge. Only packet is serialized. -/
def posting : Receipt → Packet
  | .paid p => p
  | .charged p f => {p with dst := p.src, amount := 0, fee := f}

def attempt (e : Policy) (s : State) (x : Attempt) : Option (Receipt × State) :=
  match x.route with
  | .payment => (step e s x.bytes).map fun (p,u) => (.paid p,u)
  | .reset t f =>
    (FeeOnly.reset e ⟨s,t⟩ x.bytes f).map fun r => (.charged r.packet r.fee,r.post)
  | .discard => none

def settle (e : Policy) (s : State) : List Attempt → List Receipt × State
  | [] => ([],s)
  | x :: xs =>
    match attempt e s x with
    | none => settle e s xs
    | some (r,v) =>
      let (rs,u) := settle e v xs
      (r::rs,u)

/-- Only actual commits enter the history. -/
inductive Commit (e : Policy) (s : State) (bs : List Nat) : Receipt → State → Prop where
  | paid {p u a b} : Applied e s bs p u a b → Commit e s bs (.paid p) u
  | charged {r a} : FeeOnly.Claim e s bs r a → Commit e s bs (.charged r.packet r.fee) r.post

inductive Chain (e : Policy) : State → List Receipt → State → Prop where
  | nil (s : State) : Chain e s [] s
  | cons {s bs r v rs u} : Commit e s bs r v → Chain e v rs u → Chain e s (r::rs) u

variable {e : Policy} {s u : State} {bs : List Nat} {r : Receipt}
  {rs : List Receipt} {x : Attempt} {xs : List Attempt} {ks : List Key}

theorem no_commit (noneApplied : attempt e s x = none) (xs : List Attempt) :
    settle e s (x::xs) = settle e s xs := by
  simp [settle,noneApplied]

theorem commit_of_attempt (h : attempt e s x = some (r,u)) : Commit e s x.bytes r u := by
  unfold attempt at h
  split at h
  · obtain ⟨⟨p,v⟩,run,eq⟩ := Option.map_eq_some.mp h
    obtain ⟨a,b,ap⟩ := (step_iff ..).mp run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact .paid ap
  · obtain ⟨out,run,eq⟩ := Option.map_eq_some.mp h
    obtain ⟨a,ap,_⟩ := FeeOnly.reset_iff.mp run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact .charged ap
  · contradiction

theorem accepted (h : Commit e s bs r u) :
    bs = PaymentPacket.encode (packet r) ∧ Valid (packet r) ∧
    e.verify (packet r).key (packet r).sig (signingBytes (packet r)) = true ∧
    Authorization.single (packet r).src (e.signer (packet r).key)
      (e.root s.tree (packet r).src) = true := by
  cases h with
  | paid ap => exact ⟨ap.wire,ap.valid,ap.checks.2.1,ap.checks.2.2.1⟩
  | charged ap => exact ⟨ap.ready.wire,ap.ready.valid,ap.ready.checks.signature,
      ap.ready.checks.authorized⟩

theorem settled (run : settle e s xs = (rs,u)) :
    Chain e s rs u ∧
    (rs.map fun c => PaymentPacket.encode (packet c)).Sublist (xs.map Attempt.bytes) := by
  induction xs generalizing s rs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
    exact ⟨.nil _,.slnil⟩
  | cons x xs ih =>
    cases first : attempt e s x with
    | none =>
      rw [no_commit first] at run
      have tail := ih run
      exact ⟨tail.1,.cons _ tail.2⟩
    | some pair =>
      obtain ⟨r,v⟩ := pair
      have h := commit_of_attempt first
      obtain ⟨⟨qs,w⟩,last⟩ : ∃ y, y = settle e v xs := ⟨_,rfl⟩
      simp only [settle,first,← last,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨chain,sub⟩ := ih last.symm
      refine ⟨.cons h chain,?_⟩
      simp only [List.map_cons,(accepted h).1]
      exact .cons₂ _ sub

theorem canonical (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Commit e s bs r u) : Mutation.canonical u.tree := by
  cases h with
  | paid ap => exact (effects codec ok ap).1
  | charged ap => exact (FeeOnly.source_only codec ok ap).1

theorem terms (h : Commit e s bs r u) :
    0 ≤ fee r ∧ fee r ≤ (packet r).fee ∧ u.supply + fee r = s.supply ∧ 0 ≤ u.supply := by
  cases h with
  | paid ap =>
    exact ⟨ap.valid.fee.1,Int.le_refl _,by simp only [fee,ap.burn,Int.sub_add_cancel],
      (balances ap []).2.2.1⟩
  | charged ap =>
    obtain ⟨_,lo,hi,_,_,bound,_,burn⟩ := FeeOnly.limits ap
    exact ⟨lo,hi,burn,bound⟩

theorem movement (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Commit e s bs r u) (k : Key) :
    Roster.balance e u k = Roster.balance e s k + Roster.delta e (posting r) k ∧
    (0 ≤ Roster.balance e s k → 0 ≤ Roster.balance e u k) ∧
    (readAt e u k = none ↔ readAt e s k = none) := by
  cases h with
  | @paid p u a b ap =>
    have run := (step_iff e s bs p u).mpr ⟨a,b,ap⟩
    exact ⟨Roster.step_balance codec ok run k,Roster.step_nonnegative codec ok run k,
      Roster.step_domain codec ok run k⟩
  | @charged out a ap =>
    obtain ⟨_,after,other⟩ := FeeOnly.source_only codec ok ap
    by_cases hk : k = e.key out.packet.src
    · have enough := (FeeOnly.limits ap).2.2.2.1
      simp [hk,Roster.balance,ap.ready.source,after,posting,Roster.delta]
      simp only [FeeOnly.debited] at enough ⊢
      omega
    · simp [Roster.balance,(other k hk).2,posting,Roster.delta,hk]

def seqNo (e : Policy) (s : State) (k : Key) : Nat :=
  ((readAt e s k).map Account.sequence).getD 0

def source (e : Policy) (r : Receipt) : Key := e.key (packet r).src

def consumes (e : Policy) (k : Key) (r : Receipt) : Nat :=
  if k = source e r then 1 else 0

theorem advance (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Commit e s bs r u) :
    seqNo e s (source e r) = (packet r).seq ∧
    ∀ k, seqNo e u k = seqNo e s k + consumes e k r := by
  cases h with
  | @paid p u a b ap =>
    obtain ⟨_,src,dst,other,_⟩ := effects codec ok ap
    obtain ⟨_,_,_,_,matchSeq,inc,_⟩ := receipt ap
    constructor
    · simp [source,packet,seqNo,ap.source,matchSeq]
    intro k
    by_cases hs : k = e.key p.src
    · simp [source,packet,seqNo,consumes,hs,ap.source,src,inc]
    by_cases hd : k = e.key p.dst
    · subst k
      simp [source,packet,seqNo,consumes,hs,ap.dest,dst,dstAfter]
    simp [source,packet,seqNo,consumes,hs,readAt,other k hs hd]
  | @charged out a ap =>
    obtain ⟨_,src,other⟩ := FeeOnly.source_only codec ok ap
    constructor
    · simp [source,packet,seqNo,ap.ready.source,ap.ready.checks.seqEq]
    intro k
    by_cases hs : k = e.key out.packet.src
    · simp [source,packet,seqNo,consumes,hs,ap.ready.source,src,(FeeOnly.sequence ap).1]
    simp [source,packet,seqNo,consumes,hs,(other k hs).2]


theorem fees (chain : Chain e s rs u) :
    0 ≤ (rs.map fee).sum ∧
    (rs.map fee).sum ≤ (rs.map fun c => (packet c).fee).sum ∧
    u.supply + (rs.map fee).sum = s.supply ∧
    (0 ≤ s.supply → 0 ≤ u.supply) := by
  induction chain with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨lo,hi,burn,pos⟩ := terms h
    simp only [List.map_cons,List.sum_cons]
    omega

theorem balances_along (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (k : Key) :
    Roster.balance e u k = Roster.balance e s k +
      (rs.map fun c => Roster.delta e (posting c) k).sum ∧
    (0 ≤ Roster.balance e s k → 0 ≤ Roster.balance e u k) ∧
    (readAt e u k = none ↔ readAt e s k = none) := by
  induction chain with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨m,pos,dom⟩ := movement codec ok h k
    obtain ⟨tail,lo,dom'⟩ := ih (canonical codec ok h)
    refine ⟨?_,fun b => lo (pos b),dom'.trans dom⟩
    simp only [List.map_cons,List.sum_cons]
    omega

def token (e : Policy) (r : Receipt) := (source e r, (packet r).seq)

theorem sequences (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) :
    Mutation.canonical u.tree ∧ (rs.map (token e)).Nodup ∧
    ∀ k, seqNo e u k = seqNo e s k + (rs.map (consumes e k)).sum ∧
      ∀ q ∈ rs, source e q = k → seqNo e s k ≤ (packet q).seq := by
  induction chain with
  | nil => simp [ok]
  | @cons s bs r v rs u h _ ih =>
    obtain ⟨cu,nd,tail⟩ := ih (canonical codec ok h)
    obtain ⟨start,inc⟩ := advance codec ok h
    refine ⟨cu,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
    · intro mem
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
      obtain ⟨same,seq⟩ := Prod.mk.inj eq
      have low := (tail _).2 q hq same
      rw [inc,start] at low
      change (packet q).seq = (packet r).seq at seq
      rw [seq] at low
      simp [consumes] at low
      exact Nat.not_succ_le_self _ low
    intro k
    refine ⟨?_,?_⟩
    · rw [(tail k).1,inc,List.map_cons,List.sum_cons,Nat.add_assoc]
    intro q hq eq
    rcases List.mem_cons.mp hq with rfl | mem
    · rw [← eq,start]
      exact Nat.le_refl _
    · have low := (tail k).2 q mem eq
      rw [inc] at low
      omega

theorem subtotal (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (h : Commit e s bs r u) (unique : ks.Nodup) :
    Roster.total e u ks = Roster.total e s ks + Roster.net e ks (posting r) := by
  induction ks with
  | nil => simp [Roster.total,Roster.net]
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have rest := ih tail
    rw [Roster.net_cons fresh]
    simp only [Roster.total,List.map_cons,List.sum_cons] at rest ⊢
    rw [(movement codec ok h k).1,rest]
    omega

theorem conserve (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (unique : ks.Nodup)
    (all : ∀ c ∈ rs, Roster.covers e ks (posting c)) :
    Roster.total e u ks + (rs.map fee).sum = Roster.total e s ks := by
  induction chain with
  | nil => simp
  | @cons s bs r v rs u h _ ih =>
    have rest := ih (canonical codec ok h) (fun c hc => all c (List.mem_cons_of_mem _ hc))
    have both := all r List.mem_cons_self
    have first := subtotal codec ok h unique
    have actual : (posting r).fee = fee r := by cases r <;> rfl
    simp only [Roster.net,if_pos both.1,if_pos both.2,actual] at first
    simp only [List.map_cons,List.sum_cons]
    omega

def affected (e : Policy) (rs : List Receipt) : List Key :=
  Roster.participants e (rs.map posting)

theorem covered (e : Policy) (rs : List Receipt) :
    (affected e rs).Nodup ∧ ∀ c ∈ rs, Roster.covers e (affected e rs) (posting c) := by
  refine ⟨Roster.participants_nodup e _,?_⟩
  intro c hc
  have mem := List.mem_map_of_mem (f := posting) hc
  exact ⟨(Roster.participants_mem ..).mpr ⟨_,mem,Or.inl rfl⟩,
    (Roster.participants_mem ..).mpr ⟨_,mem,Or.inr rfl⟩⟩

theorem affected_conserve (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) :
    Roster.total e u (affected e rs) + (rs.map fee).sum = Roster.total e s (affected e rs) :=
  conserve codec ok chain (covered e rs).1 (covered e rs).2

theorem input_bound (h : Commit e s bs r u) (k : Key)
    (hit : k = e.key (posting r).src ∨ k = e.key (posting r).dst) :
    readAt e s k ≠ none ∧ 0 ≤ Roster.balance e s k := by
  cases h with
  | @paid p u a b ap =>
    obtain ⟨_,_,_,_,_,_,_,_,funds,dest,_,_⟩ := ap.checks
    have pos : 0 < p.amount := ap.valid.amount.1
    have enough : 0 ≤ p.fee := ap.valid.fee.1
    rcases hit with eq | eq
    · simp [eq,posting,Roster.balance,ap.source]
      omega
    · simp [eq,posting,Roster.balance,ap.dest,dest]
  | charged ap =>
    simp only [posting,or_self] at hit
    simp [hit,Roster.balance,ap.ready.source,ap.ready.checks.nonnegative]

theorem affected_before (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) (k : Key) (mem : k ∈ affected e rs) :
    readAt e s k ≠ none ∧ 0 ≤ Roster.balance e s k := by
  induction chain with
  | nil => simp [affected,Roster.participants] at mem
  | @cons s bs r v rs u h _ ih =>
    by_cases hit : k = e.key (posting r).src ∨ k = e.key (posting r).dst
    · exact input_bound h k hit
    obtain ⟨src,dst⟩ := not_or.mp hit
    simp only [affected,List.map_cons,Roster.participants,Roster.includeKey_mem,
      src,dst,false_or] at mem
    obtain ⟨dom,lo⟩ := ih (canonical codec ok h) mem
    obtain ⟨same,_,domain⟩ := movement codec ok h k
    simp [Roster.delta,src,dst] at same
    exact ⟨fun absent => dom (domain.mpr absent),same ▸ lo⟩

theorem fee_bound (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) :
    (rs.map fee).sum ≤ Roster.total e s (affected e rs) := by
  have nonneg (ks : List Key) (sub : ks ⊆ affected e rs) : 0 ≤ Roster.total e u ks := by
    induction ks with
    | nil => simp [Roster.total]
    | cons k ks ih =>
      have first := affected_before codec ok chain k (sub List.mem_cons_self)
      have last := (balances_along codec ok chain k).2.1 first.2
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [Roster.total,List.map_cons,List.sum_cons] at rest ⊢
      omega
  have bound := nonneg (affected e rs) (fun _ h => h)
  have identity := affected_conserve codec ok chain
  omega


def wire (r : Receipt) := PaymentPacket.encode (packet r)

theorem valid_receipts (chain : Chain e s rs u) : ∀ c ∈ rs, Valid (packet c) := by
  induction chain with
  | nil => simp
  | cons h _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | mem
    · exact (accepted h).2.1
    · exact ih c mem

theorem unique_wire (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs u) : (rs.map wire).Nodup := by
  induction chain with
  | nil => simp
  | @cons s bs r v rs u h tail ih =>
    obtain ⟨_,nd,_⟩ := sequences codec ok (.cons h tail)
    refine List.nodup_cons.mpr ⟨?_,ih (canonical codec ok h)⟩
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    have same := encode_injective (valid_receipts tail q hq) (accepted h).2.1 eq
    apply (List.nodup_cons.mp nd).1
    exact List.mem_map.mpr ⟨q,hq,by simp [token,source,same]⟩

/-- Combined contract for any sequence of route choices, including failed checks. -/
theorem mixed_trace (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (run : settle e s xs = (rs,u)) :
    Mutation.canonical u.tree ∧
    (rs.map wire).Sublist (xs.map Attempt.bytes) ∧ (rs.map wire).Nodup ∧
    (rs.map (token e)).Nodup ∧
    0 ≤ (rs.map fee).sum ∧ (rs.map fee).sum ≤ (rs.map fun c => (packet c).fee).sum ∧
    u.supply + (rs.map fee).sum = s.supply ∧
    Roster.total e u (affected e rs) + (rs.map fee).sum = Roster.total e s (affected e rs) ∧
    (rs.map fee).sum ≤ Roster.total e s (affected e rs) ∧
    ∀ k, seqNo e u k = seqNo e s k + (rs.map (consumes e k)).sum ∧
      Roster.balance e u k = Roster.balance e s k +
        (rs.map fun c => Roster.delta e (posting c) k).sum ∧
      (0 ≤ Roster.balance e s k → 0 ≤ Roster.balance e u k) ∧
      (readAt e u k = none ↔ readAt e s k = none) := by
  obtain ⟨chain,sub⟩ := settled run
  obtain ⟨last,nd,inc⟩ := sequences codec ok chain
  obtain ⟨lo,hi,burn,_⟩ := fees chain
  exact ⟨last,sub,unique_wire codec ok chain,nd,lo,hi,burn,
    affected_conserve codec ok chain,fee_bound codec ok chain,
    fun k => ⟨(inc k).1,balances_along codec ok chain k⟩⟩

end
end XRPL.Settlement

#print axioms XRPL.Settlement.mixed_trace
#print axioms XRPL.Settlement.sequences
#print axioms XRPL.Settlement.affected_conserve
#print axioms XRPL.Settlement.fee_bound

