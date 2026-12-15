import BookProof

/-! Classify failure of the all-admitted builder. Once preparation succeeds,
    insertion of the committed receipts cannot fail from a duplicate key. -/
namespace XRPL.BookFailure
open SHAMap (Tree)
open SHAHalf (hash)
open BookChain (Batch)
open PaymentPacket (Packet)
open BookOrder (decode prepare)
open BookRun (Stopped)
open LedgerPayment (Config)
open Record (Mark)

variable {n : Nat} {c : Config} {par : Finality.Header} {clock : Seal.Timing} {t set : Tree}
    {xs : Batch} {ps qs : List Packet}

theorem malformed : decode xs = none ↔ ∃ bs ∈ xs, LocalPayment.checked bs = none := by
  induction xs with
  | nil => simp [decode]
  | cons bs xs ih =>
    cases rd : LocalPayment.checked bs with
    | none => simp [decode,rd]
    | some p =>
      cases tail : decode xs with
      | none => simp [decode,rd,tail,← ih]
      | some ps => simp [decode,rd,tail,← ih]

theorem preparation : prepare xs = none ↔
    (∃ bs ∈ xs, LocalPayment.checked bs = none) ∨
    ∃ ps, decode xs = some ps ∧ ¬(BookSet.ids ps).Nodup := by
  rw [← malformed]
  cases rd : decode xs with
  | none => simp [prepare,rd]
  | some ps =>
    cases tree : BookSet.build ps with
    | none => simp [prepare,rd,tree,(BookSet.failure ps).mp tree]
    | some set =>
      have nd := (BookSet.exists_iff ps).mp ⟨_,tree⟩
      simp [prepare,rd,tree,nd]

theorem prepared (can : Mutation.canonical t) (hit : prepare xs = some (set,qs)) :
    BookOrdered.build n c par clock t xs = none ↔
      ¬BookBuild.Header par t xs ∨ HistoryPayment.load hash t par.seq.val = none ∨
      Stopped n c par (Book.start par t) (qs.map PaymentPacket.encode) := by
  have eq : BookOrdered.build n c par clock t xs =
      BookBuild.build n c par clock t (qs.map PaymentPacket.encode) := by
    rw [BookOrdered.build,hit]; rfl
  obtain ⟨cert,pm,_⟩ := BookOrdered.membership hit
  rw [eq,BookBuild.failure can,BookBuild.Fault]
  have hd : BookBuild.Header par t (qs.map PaymentPacket.encode) ↔ BookBuild.Header par t xs := by
    simp only [BookBuild.Header,pm.length_eq]
  rw [hd]
  refine ⟨?_,fun h => h.imp_right fun a => a.imp_right Or.inl⟩
  rintro (bad|bad|bad|⟨ms,v,tr,collision⟩)
  · exact .inl bad
  · exact .inr (.inl bad)
  · exact .inr (.inr bad)
  left
  intro ok
  have fail := (BookBuild.no_collision tr (hd.mpr ok).2.2.2).mpr collision
  rw [BookTx.failure,BookOrdered.same_ids tr] at fail
  exact fail cert.unique

theorem failure (can : Mutation.canonical t) :
    BookOrdered.build n c par clock t xs = none ↔
    (∃ bs ∈ xs, LocalPayment.checked bs = none) ∨
    (∃ ps, decode xs = some ps ∧ ¬(BookSet.ids ps).Nodup) ∨
    ∃ set qs, prepare xs = some (set,qs) ∧
      (¬BookBuild.Header par t xs ∨ HistoryPayment.load hash t par.seq.val = none ∨
      Stopped n c par (Book.start par t) (qs.map PaymentPacket.encode)) := by
  rw [← or_assoc,← preparation]
  cases hit : prepare xs with
  | none => simp [BookOrdered.build,hit]
  | some out =>
    obtain ⟨set,qs⟩ := out
    rw [prepared can hit]
    simp
    exact ⟨fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩,by rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h⟩
end XRPL.BookFailure
