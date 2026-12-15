import DirectIouSend
import DirectIouExample

/-! Relate recorded transfers to deferred debits and owner changes. -/
namespace XRPL.DirectIouPosting
open DirectIou DirectIouSend
open DirectIouPath (raw)
open IouAmount (Amount Config Normal)
open IouAmountOrder (units)

variable {cfg : Config} {c : Context} {f : Input} {t : Entry} {z : Result}
  {n b : Amount} {e : Edit}

theorem sender (c : Context) (n b : Amount) :
    Sandbox.adjust (Sandbox.record (posted c n b)) c.src c.dst c.currency =
      some ⟨(units n).toNat,units b⟩ := by
  by_cases h : c.src < c.dst <;>
    simp [posted,Sandbox.record,Sandbox.adjust,Sandbox.atKey,h]

theorem receiver (h : c.src ≠ c.dst) (n b : Amount) :
    Sandbox.adjust (Sandbox.record (posted c n b)) c.dst c.src c.currency =
      some ⟨0,-units b⟩ := by
  rcases Nat.lt_or_gt_of_ne h with low|high
  · simp [posted,Sandbox.record,Sandbox.adjust,Sandbox.atKey,low,Nat.not_lt.mpr (Nat.le_of_lt low),
      Sandbox.exchanged c.dst c.src]
  simp [posted,Sandbox.record,Sandbox.adjust,Sandbox.atKey,high,Nat.not_lt.mpr (Nat.le_of_lt high),
    Sandbox.exchanged c.dst c.src]

theorem no_reuse (h : c.src ≠ c.dst) (nonzero : c.src ≠ 0) (n b : Amount)
    (current : Int) (raised : -units b ≤ current) :
    Sandbox.iou [Sandbox.record (posted c n b)] c.dst c.src c.currency current = -units b := by
  simp [Sandbox.iou,Sandbox.total,Sandbox.add,Sandbox.available,receiver h,nonzero]
  omega

theorem exact_debit (nonzero : c.dst ≠ 0) (n b : Amount) (current : Int)
    (valid : units b - (units n).toNat ≤ current) :
    Sandbox.iou [Sandbox.record (posted c n b)] c.src c.dst c.currency current =
      units b - (units n).toNat := by
  simp [Sandbox.iou,Sandbox.total,Sandbox.add,Sandbox.available,sender,nonzero]
  omega

theorem update_eq (normal : Normal b) (release : Bool) :
    raw c.src c.dst (update c t b release).row = b := by
  by_cases h : c.dst < c.src <;>
    simp [raw,update,oriented,h,IouAmountLaw.neg_invol normal]

theorem retained_balance (normal : Normal b) {u : Entry}
    (saved : (write c f t n b).status = .line u) :
    raw c.src c.dst u.row = b ∧ u.receiverReserve = t.receiverReserve ∧
    u.receiverSponsor = t.receiverSponsor ∧ u.low = t.low ∧ u.high = t.high := by
  unfold write at saved
  dsimp only at saved
  (repeat' split at saved) <;> simp only [Status.line.injEq,reduceCtorEq] at saved <;>
    first | contradiction | subst u;exact ⟨update_eq normal _,rfl,rfl,rfl,rfl⟩

theorem cleared (h : drop c t (f.sender.getD false) b = true)
    (saved : (write c f t n b).status = .line t) : False := by
  have old := (release_iff.mp h).2.2.1
  unfold write at saved
  simp only [h] at saved
  (repeat' split at saved) <;> simp [update,old] at saved <;>
    have e := congrArg Entry.senderReserve saved <;> simp [old] at e

theorem applied_issue (cfg : Config) (c : Context) (f : Input) (a : Cache) :
    apply cfg c f none (send c a) = .ok (send c a,some (create c f a.moved)) :=
  applied (n:=a.moved) rfl rfl

theorem deletion (h : raw c.src c.dst t.row = n) (normal : Normal n)
    (free : drop c t (f.sender.getD false) IouAmount.zero = true)
    (no : t.receiverReserve = false) (low : f.removeLow = true) (high : f.removeHigh = true) :
    run cfg c f (some t) n = .ok ⟨0,.absent,some t.low,some t.high,
      .release c.src t.senderSponsor,some (posted c n n)⟩ := by
  have cancel : IouAmount.sub cfg (raw c.src c.dst t.row) n = .ok IouAmount.zero := by
    rw [h,IouAmountLaw.cancel normal]
  rw [touched cancel]
  simp only [write,free,h,no,low,high]
  rfl

end XRPL.DirectIouPosting
