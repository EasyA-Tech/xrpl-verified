import PayOps

/-! Generate the projected commands by reading the retained AccountRoot
    objects, without supplying either initial balance. -/
namespace XRPL.PayRead
open SHAMap (Key)
open StateTable (Table Base step initial)
open PayOps (write update modified one two)

abbrev Seq := BitVec 32

structure Receipt where
  table : Table
  preFee : Int
  charged : Int
  sequenceNo : Seq

/-- Model a successful typed peek. The pointer returned by peek must
    carry the requested identity and be an account root. -/
def load (b : Base) (t : Table) (k : Key) (token : Nat) : Option (Table × Int) :=
  let (cell,item) := StateCell.peek (b k) (t.item k) token true
  match item with
  | some ⟨n,.account x⟩ =>
    if n = token then some (StateTable.set t k cell,x) else none
  | _ => none

def consume (b : Base) (t : Table) (k : Key) (balance : Int) (seq : Seq) :=
  (step b t (write k 1 balance)).map fun u => (u,seq+1)

def payFee (b : Base) (t : Table) (src : Key) (fee : Int) : Option Table := do
  let (u,x) ← load b t src 1
  if fee = 0 then return u
  let v ← step b u (write src 1 (x-fee))
  step b v (update src 1)

def start (b : Base) (src : Key) (seq : Seq) (fee : Int) : Option Receipt := do
  let (t,s) ← load b initial src 1
  let (u,next) ← consume b t src s seq
  let v ← payFee b u src fee
  let w ← step b v (update src 1)
  return ⟨w,s,fee,next⟩

def transfer (b : Base) (src dst : Key) (amount : Int) (r : Receipt) : Option Receipt := do
  let (t,d) ← load b r.table dst 2
  let u ← step b t (update dst 2)
  let (v,x) ← load b u src 1
  let w ← step b v (write src 1 (x-amount))
  let z ← step b w (write dst 2 (d+amount))
  return {r with table := z}

def pay (b : Base) (src dst : Key) (seq : Seq) (amount fee : Int) :=
  (start b src seq fee).bind (transfer b src dst amount)

def reset (b : Base) (src : Key) (seq : Seq) (fee : Int) : Option Receipt := do
  let (t,s) ← load b initial src 1
  let (u,balance) ← load b t src 1
  let charge := if fee > balance then balance else fee
  let left := balance - charge
  let v ← step b u (write src 1 left)
  let (w,next) ← consume b v src left seq
  let z ← step b w (update src 1)
  return ⟨z,s,charge,next⟩

variable {b : Base} {src dst : Key} {s d amount fee : Int} {seq : Seq} {r : Receipt}

theorem load_step {k : Key} {t u : Table} {n : Nat} {v : Int}
    (h : load b t k n = some (u,v)) :
    step b t (PayOps.peek k n) = some u ∧ StateTable.read b t k = some (.account v) := by
  have obs := StateCell.peek_read (b k) (t.item k) n true
  rw [StateCell.read,if_pos rfl] at obs
  unfold load at h
  rw [PayOps.peek,StateTable.step,StateCell.step_peek]
  cases e : StateCell.peek (b k) (t.item k) n true with
  | mk c item =>
    rw [e] at h obs
    cases item with
    | none => contradiction
    | some value =>
      obtain ⟨m,z⟩ := value
      cases z <;> simp at h
      obtain ⟨_,rfl,rfl⟩ := h
      exact ⟨rfl,obs.symm⟩

theorem cache_alias (b : Base) (t : Table) (k : Key) (n m : Nat) (x : Int) :
    let c := StateCell.Cell.cache ⟨n,.account x⟩
    StateCell.peek (b k) ((StateTable.set t k c).item k) m true =
      (c,some ⟨n,.account x⟩) := by simp [StateTable.set_self,StateCell.peek,StateCell.stored]

theorem modified_alias (b : Base) (t : Table) (k : Key) (n m : Nat) (x : Int) :
    StateCell.peek (b k) ((StateTable.set t k (modified n x)).item k) m true =
      (modified n x,some ⟨n,.account x⟩) := by
  simp [StateTable.set_self,StateCell.peek,StateCell.stored,modified]

theorem start_eq (hs : b src = some (.account s)) :
    start b src seq fee = some ⟨one src (s-fee),s,fee,seq+1⟩ := by
  by_cases zero : fee = 0 <;>
    simp [start,load,consume,payFee,write,update,step,StateTable.set_self,
      PayOps.overwrite,hs,StateCell.step,StateCell.checked,StateCell.dispatch,
      StateCell.peek,StateCell.write,StateCell.stored,StateCell.update,StateCell.replace,
      StateCell.caller,Except.toOption,one,modified,initial,zero]

theorem transfer_eq (hd : b dst = some (.account d)) (ne : src ≠ dst) :
    transfer b src dst amount ⟨one src (s-fee),s,fee,seq+1⟩ =
      some ⟨PayOps.payTable src dst s d amount fee,s,fee,seq+1⟩ := by
  simp [transfer,load,write,update,step,StateTable.set_self,StateTable.set_other ne,
    StateTable.set_other (Ne.symm ne),PayOps.commute ne,PayOps.overwrite,hd,
    StateCell.step,StateCell.checked,StateCell.dispatch,StateCell.peek,StateCell.write,
    StateCell.stored,StateCell.update,StateCell.replace,StateCell.caller,Except.toOption,
    PayOps.payTable,two,one,modified,initial]

theorem pay_eq (hs : b src = some (.account s)) (hd : b dst = some (.account d))
    (ne : src ≠ dst) :
    pay b src dst seq amount fee =
      some ⟨PayOps.payTable src dst s d amount fee,s,fee,seq+1⟩ := by
  rw [pay,start_eq hs]
  exact transfer_eq hd ne

theorem reset_eq (hs : b src = some (.account s)) :
    reset b src seq fee = some ⟨PayOps.resetTable src s fee,s,min fee s,seq+1⟩ := by
  have cap : (if fee > s then s else fee) = min fee s := by split <;> omega
  simp [reset,load,consume,write,update,step,StateTable.set_self,
    PayOps.overwrite,hs,StateCell.step,StateCell.checked,StateCell.dispatch,
    StateCell.peek,StateCell.write,StateCell.stored,StateCell.update,StateCell.replace,
    StateCell.caller,Except.toOption,one,modified,initial,cap,PayOps.resetTable]

theorem wrong_source (bad : ∀ n, b src ≠ some (.account n)) :
    start b src seq fee = none ∧ reset b src seq fee = none := by
  have miss : load b initial src 1 = none := by
    cases h : b src with
    | none => simp [load,h,StateCell.peek,initial]
    | some v =>
      cases v <;> first | exact (bad _ h).elim | simp [load,h,StateCell.peek,initial]
  simp [start,reset,miss]

theorem wrong_destination (hs : b src = some (.account s)) (ne : src ≠ dst)
    (bad : ∀ n, b dst ≠ some (.account n)) : pay b src dst seq amount fee = none := by
  have miss : load b (one src (s-fee)) dst 2 = none := by
    simp only [load,one,StateTable.set_other (Ne.symm ne)]
    cases h : b dst with
    | none => rfl
    | some v =>
      cases v <;> first | exact (bad _ h).elim | rfl
  simp [pay,start_eq hs,transfer,miss]

theorem pay_iff (ne : src ≠ dst) :
    pay b src dst seq amount fee = some r ↔
    ∃ s d, b src = some (.account s) ∧ b dst = some (.account d) ∧
      r = ⟨PayOps.payTable src dst s d amount fee,s,fee,seq+1⟩ := by
  constructor
  · intro hit
    by_cases s : ∃ n, b src = some (.account n)
    · obtain ⟨n,hs⟩ := s
      by_cases d : ∃ v, b dst = some (.account v)
      · obtain ⟨v,hd⟩ := d
        exact ⟨n,v,hs,hd,Option.some.inj (hit.symm.trans (pay_eq hs hd ne))⟩
      rw [wrong_destination hs ne (fun v eq => d ⟨v,eq⟩)] at hit
      contradiction
    rw [pay,(wrong_source (fun n eq => s ⟨n,eq⟩)).1] at hit
    contradiction
  · rintro ⟨_,_,hs,hd,rfl⟩
    exact pay_eq hs hd ne

theorem reset_iff :
    reset b src seq fee = some r ↔
    ∃ s, b src = some (.account s) ∧
      r = ⟨PayOps.resetTable src s fee,s,min fee s,seq+1⟩ := by
  constructor
  · intro hit
    by_cases s : ∃ n, b src = some (.account n)
    · obtain ⟨n,hs⟩ := s
      exact ⟨n,hs,Option.some.inj (hit.symm.trans (reset_eq hs))⟩
    rw [(wrong_source (fun n eq => s ⟨n,eq⟩)).2] at hit
    contradiction
  · rintro ⟨_,hs,rfl⟩
    exact reset_eq hs

theorem pay_replay (ne : src ≠ dst) (hit : pay b src dst seq amount fee = some r) :
    ∃ d, b dst = some (.account d) ∧
      StateTable.run b (PayOps.pay src dst r.preFee d amount r.charged) = some r.table ∧
      r.sequenceNo = seq+1 ∧ r.charged = fee := by
  obtain ⟨_,d,hs,hd,rfl⟩ := (pay_iff ne).mp hit
  exact ⟨d,hd,PayOps.pay_run hs hd ne,rfl,rfl⟩

theorem reset_replay (hit : reset b src seq fee = some r) :
    StateTable.run b (PayOps.reset src r.preFee fee) = some r.table ∧
      r.sequenceNo = seq+1 ∧ r.charged = min fee r.preFee := by
  obtain ⟨_,hs,rfl⟩ := reset_iff.mp hit
  exact ⟨PayOps.reset_run hs,rfl,rfl⟩

theorem sequence (seq : Seq) :
    (seq + 1).toNat = (seq.toNat + 1) % 2^32 := by rw [BitVec.toNat_add]; rfl

theorem sequence_exact (within : seq.toNat + 1 < 2^32) :
    (seq + 1).toNat = seq.toNat + 1 := by rw [sequence,Nat.mod_eq_of_lt within]

end XRPL.PayRead
