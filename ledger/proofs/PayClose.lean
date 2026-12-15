import PaySchedule

/-! Soundness, existence, and completeness for single-transaction
    children with either no extra writes or modeled skip-list updates. -/
namespace XRPL.PayClose
open SHAMap
open PaySchedule (Closed codes construct input)
open PayExecute (route choose build receipt)
open PayDispatch (code blocked)
open StoredPayment (Crypto check Accepted derived)
open StoredPolicy (Fees)
open Activation (Rules)
open RootCodec (Row)
open PaymentPacket (Packet)
open SHAHalf (hash accountKey)

inductive Mode where
  | plain
  | history (old hist : Option SkipEntry.Row)

def edits (parent : Finality.Header) : Mode → List Mutation.Edit
  | .plain => []
  | .history old hist => SkipClose.plan hash parent old hist

def Ready (e : Crypto) (f : Fees) (parent : Finality.Header) (t : Tree) : Mode → Prop
  | .plain => True
  | .history old hist => SkipClose.present t hash parent.seq.val old hist = true ∧
      Seal.separate (derived e f t) (SkipClose.plan hash parent old hist)

def close (m : Mode) (rules : Rules) (e : Crypto) (f : Fees) (par : Finality.Header)
    (clock : Seal.Timing) (t : Tree) (bs : List Nat) : Option (List Record.Mark × Seal.Block) :=
  match m with
  | .plain => build rules e f par clock t bs
  | .history old hist => do
    let (p,x,y) ← check e f par t bs
    let a ← route (input rules e par t p x y)
    SkipClose.build par clock t [choose p a] (fun _ => a.code.toNat) old hist

variable {e : Crypto} {f : Fees} {par : Finality.Header} {t : Tree} {m : Mode}
  {bs : List Nat} {p : Packet} {x y : Row} {clock : Seal.Timing}
  {rules : Rules} {ms : List Record.Mark} {b : Seal.Block}

theorem replay (real : e.index = accountKey) (ready : Ready e f par t m)
    (ok : Accepted e f par t bs p x y)
    (cl : Closed rules e f par clock t bs p x y (edits par m) ms b) :
    close m rules e f par clock t bs = some (ms,b) := by
  have facts := codes cl
  obtain ⟨_,closed⟩ := cl
  let z := input rules e par t p x y
  cases m with
  | plain =>
    rw [close,PayExecute.reduce ok (fun _ => none)]
    exact RootBuilder.replay_codes closed real (fun _ => (code z).toNat) facts
  | history old hist =>
    have h : PayInput.Ready z := PayInput.accepted _ _ ok
    have eq : choose p (PayDispatch.retained z) = receipt z := PayExecute.choose_eq z
    rw [close,StoredPayment.check_iff.mpr ok]
    change (route z).bind _ = _
    rw [PayExecute.route_eq h,Option.some_bind,eq]
    exact SkipClose.rebuild closed real ready.1 (fun _ => (code z).toNat) facts

theorem total (real : e.index = accountKey) (ready : Ready e f par t m)
    (canon : Mutation.canonical t) (rootOk : par.state = root hash t)
    (ok : Accepted e f par t bs p x y) (rules : Rules) (clock : Seal.Timing) :
    ∃ ms b, Closed rules e f par clock t bs p x y (edits par m) ms b ∧
      close m rules e f par clock t bs = some (ms,b) := by
  have prep : Mutation.ready t (edits par m) ∧ Seal.separate (derived e f t) (edits par m) := by
    cases m with
    | plain => simp [edits,Mutation.ready,Seal.separate]
    | history _ _ => exact ⟨SkipClose.ready_plan ready.1,ready.2⟩
  obtain ⟨marks,child,cl⟩ := construct rules ok canon rootOk prep.1 prep.2 clock
  exact ⟨marks,child,cl,replay real ready ok cl⟩

theorem close_iff (real : e.index = accountKey) (ready : Ready e f par t m)
    (canon : Mutation.canonical t) (rootOk : par.state = root hash t) :
    close m rules e f par clock t bs = some (ms,b) ↔
      ∃ p x y, Accepted e f par t bs p x y ∧
        Closed rules e f par clock t bs p x y (edits par m) ms b := by
  constructor
  · intro done
    cases hit : check e f par t bs with
    | none => cases m <;> simp [close,build,hit] at done
    | some a =>
      obtain ⟨p,x,y⟩ := a
      have ok := StoredPayment.check_iff.mp hit
      obtain ⟨ns,w,cl,built⟩ := total real ready canon rootOk ok rules clock
      cases Option.some.inj (built.symm.trans done)
      exact ⟨p,x,y,ok,cl⟩
  rintro ⟨p,x,y,ok,cl⟩
  exact replay real ready ok cl

theorem build_iff (real : e.index = accountKey)
    (canon : Mutation.canonical t) (rootOk : par.state = root hash t) :
    build rules e f par clock t bs = some (ms,b) ↔
      ∃ p x y, Accepted e f par t bs p x y ∧
        Closed rules e f par clock t bs p x y [] ms b :=
  close_iff (m := .plain) real trivial canon rootOk

theorem rejected (real : e.index = accountKey) (ready : Ready e f par t m)
    (canon : Mutation.canonical t) (rootOk : par.state = root hash t) :
    close m rules e f par clock t bs = none ↔ check e f par t bs = none := by
  cases hit : check e f par t bs with
  | none => cases m <;> simp [close,build,hit]
  | some a =>
    obtain ⟨p,x,y⟩ := a
    obtain ⟨_,_,_,done⟩ := total real ready canon rootOk (StoredPayment.check_iff.mp hit) rules clock
    simp [done]

end XRPL.PayClose
