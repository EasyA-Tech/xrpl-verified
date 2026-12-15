import Seal

/- Arbitrary finite chains of closed, projected ledgers. The receipt
   lists are in commitment order, including fee-only outcomes. -/
namespace XRPL.Series
open Pipeline SHAMap Settlement Seal
open scoped Classical
noncomputable section

inductive Span (e : Policy) (h : Hash) : Block → Nat → List Receipt → Block → Prop where
  | nil (b : Block) : Span e h b 0 [] b
  | cons {a b c : Block} {m clock items rs u edits n qs} :
      Sealed e h m a.header clock a.state items rs u edits b →
      Span e h b n qs c → Span e h a (n+1) (rs++qs) c

variable {e : Policy} {h : Hash} {a b : Block} {rs : List Receipt}
  {n : Nat} {s t : State}

def sent (e : Policy) (k : Key) : List Receipt → List Nat
  | [] => []
  | r :: rest => if k = source e r then (packet r).seq :: sent e k rest else sent e k rest

theorem sent_append (k : Key) (rs qs : List Receipt) :
    sent e k (rs++qs) = sent e k rs ++ sent e k qs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,sent,ih]
    split <;> rfl

theorem sum_int (xs ys : List Int) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

theorem local_range (codec : CodecOK e) (ok : Mutation.canonical s.tree)
    (chain : Chain e s rs t) (k : Key) :
    let ns := sent e k rs
    seqNo e t k = seqNo e s k + ns.length ∧
    ns = List.range' (seqNo e s k) ns.length := by
  dsimp only
  induction chain with
  | nil => simp [sent]
  | @cons s bs r v rs t one _ ih =>
    obtain ⟨last,law⟩ := ih (Settlement.canonical codec ok one)
    obtain ⟨start,step⟩ := advance codec ok one
    rw [step k] at last law
    by_cases key : k = source e r
    · subst k
      simp only [sent,if_true,List.length_cons,consumes] at last law ⊢
      rw [List.range'_succ,← start,← law]
      exact ⟨by omega,rfl⟩
    simp only [sent,consumes,if_neg key,Nat.add_zero] at last law ⊢
    exact ⟨last,law⟩

theorem exact_range (codec : CodecOK e) (span : Span e h a n rs b) (addr : Nat) :
    let ns := sent e (e.key addr) rs
    seqNo e b.state (e.key addr) = seqNo e a.state (e.key addr) + ns.length ∧
    ns = List.range' (seqNo e a.state (e.key addr)) ns.length := by
  dsimp only
  induction span with
  | nil => simp [sent]
  | @cons a b c m clock items rs u edits n qs first _ ih =>
    obtain ⟨step,localLaw⟩ := local_range codec first.origin.ok first.effects.chain (e.key addr)
    have skip : seqNo e b.state (e.key addr) = seqNo e u (e.key addr) := by
      simp only [seqNo,readAt,address_frame first]
    rw [skip,step] at ih
    rw [sent_append,List.length_append,ih.1,Nat.add_assoc]
    exact ⟨rfl,by rw [← List.range'_append_1,← localLaw,← ih.2]⟩

theorem no_reuse (codec : CodecOK e) (span : Span e h a n rs b) (addr : Nat) :
    (sent e (e.key addr) rs).Nodup := by
  rw [(exact_range codec span addr).2]
  exact List.nodup_range'

theorem totals (span : Span e h a n rs b) :
    b.header.seq.val = a.header.seq.val + n ∧
    (b.header.drops.val : Int) + (rs.map fee).sum = (a.header.drops.val : Int) ∧
    0 ≤ (rs.map fee).sum ∧ (rs.map fee).sum ≤ (rs.map fun r => (packet r).fee).sum ∧
    (rs.map fee).sum ≤ (a.header.drops.val : Int) := by
  induction span with
  | nil => simp
  | cons first _ ih =>
    have seq := first.seq
    have burn := (header_accounting first).2.1
    obtain ⟨lo,hi,_⟩ := fees first.effects.chain
    simp only [List.map_append,sum_int]
    omega

theorem balance (codec : CodecOK e) (span : Span e h a n rs b) (addr : Nat) :
    Roster.balance e b.state (e.key addr) = Roster.balance e a.state (e.key addr) +
      (rs.map fun r => Roster.delta e (posting r) (e.key addr)).sum := by
  induction span with
  | nil => simp
  | cons first _ ih =>
    rw [ih,(commitments codec first).2.2.1 addr,List.map_append,sum_int,Int.add_assoc]

theorem bounded_height (span : Span e h a n rs b) : a.header.seq.val + n < 256^4 := by
  rw [← (totals span).1]
  exact b.header.seq.isLt

end
end XRPL.Series

