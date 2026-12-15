import InvariantView

/-! Native balance projection of a direct ordinary Payment and a fee reset.
    Token 1 names the retained source SLE, token 2 the destination SLE.
    The sequence mutation is a write with unchanged projected balance. -/
namespace XRPL.PayOps
open SHAMap (Key)
open Accounting (Change)
open StateTable (Base Command Table initial set read result run replay domain events visits rank)

def peek (k : Key) (n : Nat) : Command := .atKey k (.peek n true)
def write (k : Key) (n : Nat) (x : Int) : Command := .atKey k (.write n (.account x))
def update (k : Key) (n : Nat) : Command := .atKey k (.update n)

def feeOps (src : Key) (s fee : Int) : List Command :=
  [peek src 1,write src 1 s,peek src 1] ++
  (if fee = 0 then [] else [write src 1 (s-fee),update src 1]) ++ [update src 1]

def prepare (src dst : Key) (s fee : Int) : List Command :=
  feeOps src s fee ++ [peek dst 2,update dst 2,peek src 1]

def pay (src dst : Key) (s d amount fee : Int) : List Command :=
  prepare src dst s fee ++ [write src 1 (s-fee-amount),write dst 2 (d+amount)]

def reset (src : Key) (s fee : Int) : List Command :=
  let left := s - min fee s
  [peek src 1,peek src 1,write src 1 left,write src 1 left,update src 1]

def modified (n : Nat) (x : Int) := StateCell.Cell.modify ⟨n,.account x⟩

def one (src : Key) (n : Int) := set initial src (modified 1 n)
def two (src dst : Key) (n m : Int) := set (one src n) dst (modified 2 m)

def payTable (src dst : Key) (s d amount fee : Int) :=
  two src dst (s-fee-amount) (d+amount)
def resetTable (src : Key) (s fee : Int) := one src (s - min fee s)

def change (old new : Int) : Change := ⟨some (.account old),.account new,false⟩
def ordered (src dst : Key) (a b : Change) :=
  if rank src < rank dst then [(src,a),(dst,b)] else [(dst,b),(src,a)]

def payEvents (src dst : Key) (s d amount fee : Int) :=
  ordered src dst (change s (s-fee-amount)) (change d (d+amount))
def resetEvents (src : Key) (s fee : Int) :=
  [(src,change s (s-min fee s))]

variable {b : Base} {src dst k : Key} {s d amount fee : Int}

theorem overwrite (t : Table) (k : Key) (x y : StateCell.Cell) :
    set (set t k x) k y = set t k y := by
  unfold StateTable.set
  congr 1
  funext j
  split <;> simp_all

theorem commute (ne : src ≠ dst) (t : Table) (x y : StateCell.Cell) :
    set (set t dst y) src x = set (set t src x) dst y := by
  unfold StateTable.set
  congr 1
  funext j
  by_cases eq : j = src
  · subst j; simp [TreeUpdate.sameKey_iff,ne]
  simp [TreeUpdate.sameKey_iff,eq]

theorem fee_run (hs : b src = some (.account s)) :
    run b (feeOps src s fee) = some (one src (s-fee)) := by
  by_cases zero : fee = 0 <;>
    simp [run,feeOps,zero,peek,write,update,replay,StateTable.step,
      StateTable.set_self,overwrite,hs,StateCell.step,StateCell.checked,StateCell.dispatch,
      StateCell.peek,StateCell.write,StateCell.stored,StateCell.update,StateCell.replace,
      StateCell.caller,Except.toOption,one,modified,initial]

theorem prepared_run (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    run b (prepare src dst s fee) = some (two src dst (s-fee) d) := by
  have first := fee_run (fee := fee) hs
  unfold run at first ⊢
  rw [prepare,StateTable.replay_append,first]
  simp [peek,update,replay,StateTable.step,StateTable.set_self,StateTable.set_other ne,
    StateTable.set_other (Ne.symm ne),overwrite,commute ne,hs,hd,StateCell.step,StateCell.checked,
    StateCell.dispatch,StateCell.peek,StateCell.stored,StateCell.update,StateCell.replace,
    StateCell.caller,Except.toOption,two,one,modified,initial]

theorem pay_run (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    run b (pay src dst s d amount fee) = some (payTable src dst s d amount fee) := by
  have first := prepared_run (fee := fee) hs hd ne
  unfold run at first ⊢
  rw [pay,StateTable.replay_append,first]
  simp [write,replay,StateTable.step,StateTable.set_self,StateTable.set_other ne,
    StateTable.set_other (Ne.symm ne),overwrite,commute ne,StateCell.step,StateCell.checked,
    StateCell.dispatch,StateCell.write,StateCell.stored,StateCell.caller,Except.toOption,
    payTable,two,one,modified]

theorem reset_run (hs : b src = some (.account s)) :
    run b (reset src s fee) = some (resetTable src s fee) := by
  simp [run,reset,peek,write,update,replay,StateTable.step,
    StateTable.set_self,overwrite,hs,StateCell.step,StateCell.checked,StateCell.dispatch,
    StateCell.peek,StateCell.write,StateCell.stored,StateCell.update,StateCell.replace,
    StateCell.caller,Except.toOption,resetTable,one,modified,initial]

theorem prepared_reads (b : Base) (s d fee : Int) (ne : src ≠ dst) :
    let t := two src dst (s-fee) d
    read b t src = some (.account (s-fee)) ∧ read b t dst = some (.account d) ∧
    t.item src = modified 1 (s-fee) ∧ t.item dst = modified 2 d := by
  simp [two,one,StateTable.set_self,StateTable.set_other ne,StateTable.read,modified,StateCell.visible]

theorem pay_source (ne : src ≠ dst) :
    result b (payTable src dst s d amount fee) src = some (.account (s-fee-amount)) := by
  simp [result,payTable,two,one,StateTable.set_other ne,StateTable.set_self,
    modified,StateCell.applied]

theorem pay_destination :
    result b (payTable src dst s d amount fee) dst = some (.account (d+amount)) := by
  simp [result,payTable,two,StateTable.set_self,modified,StateCell.applied]

theorem reset_source :
    result b (resetTable src s fee) src = some (.account (s-min fee s)) := by
  simp [result,resetTable,one,StateTable.set_self,modified,StateCell.applied]

theorem pay_frame (ns : k ≠ src) (nd : k ≠ dst) :
    result b (payTable src dst s d amount fee) k = b k := by
  simp [result,payTable,two,one,StateTable.set_other ns,StateTable.set_other nd,
    initial,StateCell.applied]

theorem reset_frame (ns : k ≠ src) :
    result b (resetTable src s fee) k = b k := by
  simp [result,resetTable,one,StateTable.set_other ns,initial,StateCell.applied]

theorem pay_zero (src dst : Key) (s d amount fee : Int) :
    (payTable src dst s d amount fee).destroyed = 0 := rfl

theorem reset_zero (src : Key) (s fee : Int) :
    (resetTable src s fee).destroyed = 0 := rfl

theorem pay_registered (b : Base) (src dst : Key) (s d amount fee : Int) :
    StateTable.Registered b (payTable src dst s d amount fee) := by
  intro j
  simp only [payTable,two,one,StateTable.set,modified,initial]
  split <;> first | trivial | split <;> trivial

theorem reset_registered (b : Base) (src : Key) (s fee : Int) :
    StateTable.Registered b (resetTable src s fee) := by
  intro j
  simp only [resetTable,one,StateTable.set,modified,initial]
  split <;> trivial

theorem touched_pay (k src dst : Key) (s d amount fee : Int) :
    k ∈ StateTable.touched (pay src dst s d amount fee) ↔ k = src ∨ k = dst := by
  by_cases h : fee = 0 <;>
    simp [pay,prepare,feeOps,peek,write,update,h,StateTable.touched,or_assoc,or_left_comm]

theorem touched_reset (k src : Key) (s fee : Int) :
    k ∈ StateTable.touched (reset src s fee) ↔ k = src := by
  simp [reset,peek,write,update,StateTable.touched]

theorem pay_domain (s d amount fee : Int) (ne : src ≠ dst) :
    domain (pay src dst s d amount fee) [] =
      if rank src < rank dst then [src,dst] else [dst,src] := by
  refine StateJournal.strict_ext rank _ _ (StateTable.ascending _) ?_ ?_
  · have diff : rank src ≠ rank dst := mt StateTable.rank_injective ne
    split <;> simp <;> omega
  · intro j
    rw [StateTable.mem_domain,touched_pay]
    split <;> simp [or_comm]

theorem reset_domain (src : Key) (s fee : Int) :
    domain (reset src s fee) [] = [src] := by
  refine StateJournal.strict_ext rank _ _ (StateTable.ascending _) (by simp) ?_
  intro j
  simp [StateTable.mem_domain,touched_reset]

theorem pay_events (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    events b (payTable src dst s d amount fee) (domain (pay src dst s d amount fee) []) =
      payEvents src dst s d amount fee := by
  rw [pay_domain _ _ _ _ ne,payEvents,ordered]
  split <;> simp [events,payTable,two,one,modified,StateTable.set_self,
    StateTable.set_other ne,StateCell.visit,hs,hd,change]

theorem reset_events (hs : b src = some (.account s)) :
    events b (resetTable src s fee) (domain (reset src s fee) []) = resetEvents src s fee := by
  rw [reset_domain]
  simp [events,resetTable,one,modified,StateTable.set_self,StateCell.visit,hs,resetEvents,change]

theorem pay_events_extra (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) (extra : List Key) :
    events b (payTable src dst s d amount fee) (domain (pay src dst s d amount fee) extra) =
      payEvents src dst s d amount fee := by
  rw [StateJournal.same_events (pay_run hs hd ne) extra [],pay_events hs hd ne]

theorem reset_events_extra (hs : b src = some (.account s)) (extra : List Key) :
    events b (resetTable src s fee) (domain (reset src s fee) extra) = resetEvents src s fee := by
  rw [StateJournal.same_events (reset_run hs) extra [],reset_events hs]

theorem pay_visits (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    visits b (payTable src dst s d amount fee) (domain (pay src dst s d amount fee) []) =
      (payEvents src dst s d amount fee).map Prod.snd := by
  rw [← StateTable.event_changes,pay_events hs hd ne]

theorem reset_visits (hs : b src = some (.account s)) :
    visits b (resetTable src s fee) (domain (reset src s fee) []) =
      [change s (s-min fee s)] := by
  rw [← StateTable.event_changes,reset_events hs]; rfl

theorem pay_size (src dst : Key) (s d amount fee : Int) :
    (payEvents src dst s d amount fee).length = 2 := by
  simp only [payEvents,ordered]
  split <;> rfl

theorem reset_size (src : Key) (s fee : Int) : (resetEvents src s fee).length = 1 := rfl

theorem pay_first (low : rank src < rank dst) :
    payEvents src dst s d amount fee =
      [(src,change s (s-fee-amount)),(dst,change d (d+amount))] := by simp [payEvents,ordered,low]

theorem pay_second (low : rank dst < rank src) :
    payEvents src dst s d amount fee =
      [(dst,change d (d+amount)),(src,change s (s-fee-amount))] := by
  simp [payEvents,ordered,show ¬rank src < rank dst by omega]

end XRPL.PayOps
