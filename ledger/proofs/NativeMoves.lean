import NativeErase
import TicketFee

/-! Mixed histories on one shared account map. Precisely delimit each projection.
    Payment admission and ticket state are external witnesses at each step. -/
namespace XRPL.NativeMoves
open NativeMix
open RootCodec (Row)
open EscrowTrace (Scheme Roster)
open PaymentPacket (Packet)
open BatchExecution (Mode Engine)

def paid (p : Scheme) (s : World) (x y : Row) (tx : Packet) (n : Nat) :=
  let digest := TxMap.txID p.index (.paid tx)
  write (write s tx.src (RootEffects.sent x tx digest n)) tx.dst (RootEffects.received y tx digest n)

def charged (p : Scheme) (s : World) (x : Row) (tx : Packet) (f : Int) (n : Nat) :=
  let digest := TxMap.txID p.index (.charged tx f)
  write s tx.src (RootEffects.charged x tx f digest n)

def ticket (s : World) (t : TicketBook.State) (c : TicketCreate.Context) (x : TicketCreate.Request) :=
  write s (TicketFee.row t).address (TicketFee.row (TicketCreate.run t c x))

def deduct (s : World) (a : Row) (f : Int) :=
  write s a.address {a with balance := a.balance-f}

/-- A payment projection must have a matching successful commitment witness.
    The charged route uses the actual fee after the ordinary fee-only reset. -/
inductive Move (p : Scheme) (r : Roster) : World → Int → World → Prop where
  | localStep {s a} (ok : visible p r s a) : Move p r s 0 (localOp p s a)
  | channelStep {s k src dst a b e body} (ok : ChannelCall p r s k src dst a b e body) :
    Move p r s 0 (channel s k src dst a b e body)
  | payment {s x y tx n policy prior bs after}
    (both : Pair r s tx.src tx.dst x y)
    (applied : Pipeline.Applied policy prior bs tx after (RootCodec.project x) (RootCodec.project y)) :
    Move p r s tx.fee (paid p s x y tx n)
  | feeOnly {s x n policy prior bs out}
    (same : s.core.accounts out.packet.src = some x) (name : x.address = out.packet.src)
    (seen : out.packet.src ∈ r.people)
    (ok : FeeOnly.Claim policy prior bs out (RootCodec.project x)) :
    Move p r s out.fee (charged p s x out.packet out.fee n)
  | deletion {s tx x y a} (ok : NativeErase.Witness r s tx x y a) :
    Move p r s 0 (NativeErase.erase s tx y a)
  | tickets {s t c x}
    (same : s.core.accounts (TicketFee.row t).address = some (TicketFee.row t))
    (seen : (TicketFee.row t).address ∈ r.people) (ok : RootCodec.Valid (TicketFee.row t)) :
    Move p r s (TicketFee.charged t c x) (ticket s t c x)
  | fee {s a f} (same : s.core.accounts a.address = some a) (seen : a.address ∈ r.people)
    (pos : 0 ≤ f) (covers : f ≤ a.balance) (fit : f < Accounting.cap) :
    Move p r s f (deduct s a f)
  | reject (s : World) : Move p r s 0 s

variable {p : Scheme} {r : Roster} {s t u : World} {fee : Int} {fs : List Int}

theorem ledger (h : Move p r s fee t) :
    0 ≤ fee ∧ total r t + fee = total r s := by
  cases h with
  | localStep ok => simp [exchange ok]
  | channelStep ok => simp [channel_total ok]
  | @payment x y tx n policy prior bs after both applied =>
    obtain ⟨left,right,_,ne,ms,md⟩ := both
    refine ⟨applied.valid.fee.1,?_⟩
    unfold paid
    rw [pair left right ne ms md]
    simp only [RootEffects.sent,RootEffects.received,RootEffects.send,RootEffects.credit,RootEffects.thread]
    omega
  | @feeOnly x n policy prior bs out same _ seen ok =>
    refine ⟨(Settlement.terms (.charged ok)).1,?_⟩
    unfold charged
    rw [update same seen]
    simp only [RootEffects.charged,RootEffects.thread,RootEffects.debit]
    omega
  | deletion ok => simp [NativeErase.unchanged ok]
  | @tickets t c x same seen ok =>
    refine ⟨(TicketFee.bounds t c x ok.balance.1).1,?_⟩
    rw [ticket,update same seen,TicketFee.balance]
    omega
  | fee same seen pos _ _ =>
    refine ⟨pos,?_⟩
    rw [deduct,update same seen]
    dsimp only
    omega
  | reject => simp

inductive Path (p : Scheme) (r : Roster) : World → List Int → World → Prop where
  | nil (s : World) : Path p r s [] s
  | cons {s t u f fs} : Move p r s f t → Path p r t fs u → Path p r s (f::fs) u

theorem accounting (h : Path p r s fs t) :
    (∀ f ∈ fs, 0 ≤ f) ∧ 0 ≤ fs.sum ∧ total r t + fs.sum = total r s := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨pos,eq⟩ := ledger head
    obtain ⟨every,low,balance⟩ := ih
    simp only [List.forall_mem_cons,List.sum_cons]
    exact ⟨⟨pos,every⟩,by omega,by omega⟩

theorem append {gs : List Int} (left : Path p r s fs t) (right : Path p r t gs u) :
    Path p r s (fs ++ gs) u := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h (ih right)

theorem flat (h : Path p r s fs t) :
    total r s = total r t ↔ ∀ f ∈ fs, f = 0 := by
  obtain ⟨pos,_,eq⟩ := accounting h
  suffices iff : fs.sum = 0 ↔ ∀ f ∈ fs, f = 0 by rw [← iff]; omega
  clear h eq
  induction fs with
  | nil => simp
  | cons a as ih =>
    have low : ∀ xs : List Int, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ind =>
        simp only [List.forall_mem_cons,List.sum_cons]
        exact fun ⟨hx,rest⟩ => Int.add_nonneg hx (ind rest)
    rw [List.forall_mem_cons] at pos
    have bound := low as pos.2
    rw [List.forall_mem_cons,List.sum_cons,← ih pos.2 bound]
    omega

structure State where
  world : World
  fees : Int

def reaches (p : Scheme) (r : Roster) (s t : State) :=
  ∃ fs, Path p r s.world fs t.world ∧ t.fees = s.fees + fs.sum

theorem reflexive (p : Scheme) (r : Roster) (s : State) : reaches p r s s :=
  ⟨[],.nil _,by simp⟩

theorem sum_concat (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append,List.sum_cons,ih]; omega

theorem trans {a b c : State} (h : reaches p r a b) (i : reaches p r b c) :
    reaches p r a c := by
  obtain ⟨fs,l,el⟩ := h
  obtain ⟨gs,m,em⟩ := i
  exact ⟨fs++gs,append l m,by rw [sum_concat]; omega⟩

def faithful {α : Type} (p : Scheme) (r : Roster) (engine : Engine State α) :=
  ∀ a x, BatchExecution.keep (engine a x).event = true → reaches p r a (engine a x).after

theorem batch {α : Type} (m : Mode) (engine : Engine State α) (s : State) (items : List α)
    (ok : faithful p r engine) :
    reaches p r s (BatchExecution.commit s (BatchExecution.run m engine s items)) :=
  BatchExecution.preserve m engine s items (reaches p r s) (reflexive p r s)
    (fun a x h keep => trans h (ok a x keep))

theorem outer_and_batch {α : Type} (m : Mode) (engine : Engine State α)
    (before outer : State) (items : List α)
    (applied : reaches p r before outer) (ok : faithful p r engine) :
    let last := BatchExecution.commit outer (BatchExecution.run m engine outer items)
    before.fees ≤ last.fees ∧
      total r last.world + (last.fees - before.fees) = total r before.world := by
  obtain ⟨_,path,inc⟩ := trans applied (batch m engine outer items ok)
  obtain ⟨_,lo,eq⟩ := accounting path
  dsimp only
  constructor <;> omega


/-- A path-local alternative to uniform faithfulness. It asks for evidence
    only on the attempted prefix, and only when a step's edits are retained. -/
def visited {α : Type} (p : Scheme) (r : Roster) (m : Mode) (engine : Engine State α) :
    State → List α → Prop
  | _,[] => True
  | a,x::xs =>
    let step := engine a x
    (BatchExecution.keep step.event = true → reaches p r a step.after) ∧
    (BatchExecution.stops m step.event = false →
      visited p r m engine (BatchExecution.advance a step) xs)

theorem executed {α : Type} (m : Mode) (engine : Engine State α) (s : State) (items : List α)
    (ok : visited p r m engine s items) :
    reaches p r s (BatchExecution.run m engine s items).staged := by
  induction items generalizing s with
  | nil => exact reflexive p r s
  | cons x xs ih =>
    rw [visited] at ok
    have first : reaches p r s (BatchExecution.advance s (engine s x)) := by
      rw [BatchExecution.advance]
      split
      · exact ok.1 (by assumption)
      · exact reflexive p r s
    rw [BatchExecution.run]
    cases h : BatchExecution.stops m (engine s x).event
    · exact trans first (ih _ (ok.2 h))
    · exact first

theorem retained {α : Type} (m : Mode) (engine : Engine State α) (s : State) (items : List α)
    (ok : BatchExecution.merge (BatchExecution.run m engine s items) = true →
      visited p r m engine s items) :
    reaches p r s (BatchExecution.commit s (BatchExecution.run m engine s items)) := by
  unfold BatchExecution.commit
  split
  · exact executed m engine s items (ok (by assumption))
  · exact reflexive p r s

theorem actual_batch {α : Type} (m : Mode) (engine : Engine State α)
    (before outer : State) (items : List α) (applied : reaches p r before outer)
    (ok : BatchExecution.merge (BatchExecution.run m engine outer items) = true →
      visited p r m engine outer items) :
    let last := BatchExecution.commit outer (BatchExecution.run m engine outer items)
    before.fees ≤ outer.fees ∧ outer.fees ≤ last.fees ∧
      total r last.world + (last.fees - before.fees) = total r before.world := by
  have inside := retained m engine outer items ok
  obtain ⟨_,path,inc⟩ := trans applied inside
  obtain ⟨_,left,prior⟩ := applied
  obtain ⟨_,right,after⟩ := inside
  have leftFee := (accounting left).2.1
  have rightFee := (accounting right).2.1
  have exactTotal := (accounting path).2.2
  dsimp only
  exact ⟨by omega,by omega,by omega⟩

end XRPL.NativeMoves
