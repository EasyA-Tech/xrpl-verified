import PayCommit

/-! Closed payments and reset claims obtain accepted StateJournal steps,
    with one final burn when nonzero, over any covering roster. -/
namespace XRPL.PayCharge
open SHAMap (Key)
open StateTable (Base Table Command run domain order visits touched result)
open StateJournal (Accepted)
open PayOps
open PayCommit (InRange)

def close (ops : List Command) (fee : Int) :=
  if fee = 0 then ops else ops ++ [.burn fee]

def finish (t : Table) (fee : Int) : Table := {t with destroyed := fee}

variable {b : Base} {ops : List Command} {t : Table} {ks : List Key} {src dst : Key}
    {s d amount fee auth header : Int}

theorem same_commands (view : InvariantView.Attempt) (fee : Int) :
    close view.ops fee = InvariantView.commands view fee ∧
    finish view.table fee = InvariantView.finish view fee := ⟨rfl,rfl⟩

theorem closed_run (hit : run b ops = some t) (fresh : t.destroyed = 0)
    (pos : 0 ≤ fee) (small : fee < Accounting.cap) :
    run b (close ops fee) = some (finish t fee) := by
  by_cases zero : fee = 0
  · rw [close,if_pos zero,hit,finish,zero,← fresh]
  have last : StateTable.step b t (.burn fee) = some (finish t fee) := by
    rw [StateTable.burn_iff (StateTable.run_valid hit),fresh,Int.zero_add]
    refine ⟨pos,?_,rfl⟩
    unfold Accounting.cap at small
    unfold Arithmetic.hi
    omega
  unfold run at hit ⊢
  simp [close,zero,StateTable.replay_append,hit,StateTable.replay,last]

theorem support (ops : List Command) (fee : Int) : touched (close ops fee) = touched ops := by
  have eq : touched (ops ++ [.burn fee]) = touched ops := by
    induction ops with
    | nil => rfl
    | cons o os ih => cases o <;> simp [touched,ih]
  unfold close
  split <;> simp [eq]

theorem roster (mem : touched ops ⊆ ks) : domain ops ks = order ks := by
  refine StateJournal.strict_ext StateTable.rank _ _ (StateTable.ascending _)
    (StateTable.ascending _) ?_
  intro k
  rw [StateTable.mem_domain,StateTable.mem_order]
  exact ⟨fun h => h.elim (fun m => mem m) id,Or.inr⟩

theorem closed_accepted (hit : run b ops = some t) (fresh : t.destroyed = 0)
    (mem : touched ops ⊆ ks)
    (ok : Accounting.accepts (visits b t (domain ops [])) fee auth = true)
    (funds : fee ≤ header) :
    Accepted (order ks) b header (close ops fee) (finish t fee) auth := by
  obtain ⟨lo,hi,_⟩ := (Accounting.accepts_iff ..).mp ok
  have all : touched (close ops fee) ⊆ ks := by rw [support]; exact mem
  rw [← roster all]
  refine StateJournal.extend (closed_run hit fresh lo hi) ks ?_ funds
  unfold domain
  rw [support]
  exact ok

theorem events (hit : run b ops = some t) (mem : touched ops ⊆ ks) (fee : Int) :
    StateTable.events b (finish t fee) (order ks) =
      StateTable.events b t (domain ops []) := by
  rw [← roster mem]
  exact StateJournal.same_events hit ks []

theorem pay_mem (srcIn : src ∈ ks) (dstIn : dst ∈ ks) :
    touched (pay src dst s d amount fee) ⊆ ks := by
  intro k hk
  rcases (touched_pay ..).mp hk with rfl|rfl <;> assumption

theorem reset_mem (srcIn : src ∈ ks) :
    touched (reset src s fee) ⊆ ks := by
  intro k hk
  rw [(touched_reset ..).mp hk]
  exact srcIn

theorem pay_accepted (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) (srcIn : src ∈ ks) (dstIn : dst ∈ ks)
    (lo : 0 ≤ fee) (hi : fee < Accounting.cap) (vs : InRange s) (vd : InRange d)
    (sent : InRange (s-fee-amount)) (received : InRange (d+amount))
    (funds : fee ≤ header) :
    Accepted (order ks) b header (close (pay src dst s d amount fee) fee)
      (finish (payTable src dst s d amount fee) fee) fee :=
  closed_accepted (pay_run hs hd ne) rfl (pay_mem srcIn dstIn)
    ((PayCommit.pay_iff hs hd ne).mpr ⟨lo,hi,vs,vd,sent,received⟩) funds

theorem reset_accepted (hs : b src = some (.account s)) (srcIn : src ∈ ks)
    (lo : 0 ≤ fee) (hi : min fee s < Accounting.cap) (vs : InRange s)
    (funds : min fee s ≤ header) :
    Accepted (order ks) b header (close (reset src s fee) (min fee s))
      (finish (resetTable src s fee) (min fee s)) fee :=
  closed_accepted (reset_run hs) rfl (reset_mem srcIn)
    ((PayCommit.reset_iff hs).mpr ⟨lo,hi,vs⟩) funds

theorem pay_burn (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) (lo : 0 ≤ fee) (hi : fee < Accounting.cap) :
    StateTable.burns (close (pay src dst s d amount fee) fee) = fee :=
  (StateTable.run_fee (closed_run (pay_run hs hd ne) rfl lo hi)).1.symm

theorem reset_burn (hs : b src = some (.account s)) (lo : 0 ≤ min fee s)
    (hi : min fee s < Accounting.cap) :
    StateTable.burns (close (reset src s fee) (min fee s)) = min fee s :=
  (StateTable.run_fee (closed_run (reset_run hs) rfl lo hi)).1.symm

theorem reset_again (src : Key) (s fee : Int) :
    close (reset src s (min fee s)) (min (min fee s) s) = close (reset src s fee) (min fee s) ∧
    finish (resetTable src s (min fee s)) (min (min fee s) s) =
      finish (resetTable src s fee) (min fee s) := by
  obtain ⟨cmd,table,_⟩ := PayCommit.repeat_reset src s fee
  rw [cmd,table,show min (min fee s) s = min fee s by omega]
  exact ⟨rfl,rfl⟩

end XRPL.PayCharge
