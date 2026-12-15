import Book

/-! Run validation and the 33 checks on the current provisional state,
    then apply and thread only the chosen writes. There is no per-payment
    insertion into a transaction tree or per-payment history edit here. -/
namespace XRPL.BookPost
open SHAMap
open SHAHalf (hash accountKey)
open Book (State Step tip next)
open LedgerPayment (Config auth Ready)
open Record (Mark)
open PaymentPacket (Packet)
open RootCodec (Row)
open PaySchedule (input)
open PayDispatch (retained observed data)
open PayExecute (id receipt choose)

def route (z : PayInput.Case) (i : Nat) : Option InvariantFallback.Candidate :=
  match ProtocolExecution.execute (PayInput.context z) (data z) (observed z (id z) i false) with
  | .applied a => some a
  | _ => none

def decideAt (c : Config) (par : Finality.Header) (t : Tree)
    (p : Packet) (x y : Row) (i : Nat) :=
  let e := PayCache.crypto (PayCache.pair p.src p.dst) (auth c)
  route (PaySignedFast.cache (input c.rules e par t p x y)) i

def subtract (drops : Fin (256^8)) (fee : Int) : Option (Fin (256^8)) :=
  let balance := (drops.val : Int) - fee
  if ok : 0 ≤ balance ∧ balance.toNat < 256^8 then some ⟨balance.toNat,ok.2⟩ else none

def write (par : Finality.Header) (s : State) (p : Packet)
    (a : InvariantFallback.Candidate) : Option (Mark × State) := do
  let r := choose p a
  let (w,cs) ← RootMachine.effect accountKey hash (par.seq.val+1) s.tree r
  let remaining ← subtract s.drops a.fee
  some (⟨r,a.code.toNat,Footprint.nodes cs⟩,⟨w,remaining⟩)

def select (n : Nat) (c : Config) (par : Finality.Header) (s : State) (bs : List Nat) :=
  Validation.select (ValidatedClose.profile n) c (tip par s) s.tree bs

def post (n : Nat) (c : Config) (par : Finality.Header) (s : State)
    (bs : List Nat) (i : Nat) : Option (Mark × State) := do
  let (_,p,x,y) ← select n c par s bs
  let a ← decideAt c (tip par s) s.tree p x y i
  write par s p a

variable {n : Nat} {c : Config} {par : Finality.Header} {s v : State}
  {bs : List Nat} {m : Mark} {x y : Row} {p : Packet} {f : StoredPolicy.Fees}
  {b : Seal.Block} {t : Tree} {z : PayInput.Case} {i : Nat}

theorem route_eq (h : PayInput.Ready z) (i : Nat) : route z i = some (retained z) := by
  unfold route
  rw [PayDispatch.measured h]
  have eq := PayDispatch.applied h
  unfold PayDispatch.outcome at eq
  rw [eq]

theorem decision (ok : Ready c par t bs f p x y) (i : Nat) :
    decideAt c par t p x y i = some (retained (input c.rules (auth c) par t p x y)) := by
  simp only [decideAt,PaySignedFast.cache_eq,PayCache.same _ _ (LedgerPayment.account_index c)]
  exact route_eq (PayInput.accepted _ _ ok.packet) i

theorem subtract_eq {a b : Fin (256^8)} {fee : Int} :
    subtract a fee = some b ↔ (b.val : Int) + fee = a.val := by
  unfold subtract
  dsimp only
  split
  · constructor
    · intro eq
      have := congrArg Fin.val (Option.some.inj eq)
      dsimp only at this
      omega
    intro eq
    exact congrArg some (Fin.ext (by dsimp only; omega))
  · have := b.isLt
    constructor <;> intro <;> first | contradiction | omega

theorem effect {e : StoredPayment.Crypto} {rules : Activation.Rules}
    {clock : Seal.Timing} {ms : List Mark}
    (h : PayBlock.Result rules e f par clock t bs p x y [] ms b) :
    let z := input rules e par t p x y
    RootMachine.effect e.index hash (par.seq.val+1) t (receipt z) =
      some (b.state.tree,PayResult.changes z) := by
  obtain ⟨_,v,res,committed⟩ := PayResult.effects h.admission h.closed
  change some v = some b.state.tree at committed
  obtain rfl := Option.some.inj committed
  obtain ⟨_,closed⟩ := h.closed
  exact (PayEffects.characterized closed.start.storedOk h.admission).mpr res

theorem wrote {ms : List Mark}
    (h : PayBlock.Result c.rules (auth c) f (tip par s) RootExample.timing
      s.tree bs p x y [] ms b) :
    let z := input c.rules (auth c) (tip par s) s.tree p x y
    write par s p (retained z) = some (PayResult.mark z,next b) := by
  let z := input c.rules (auth c) (tip par s) s.tree p x y
  have eq := effect h
  rw [LedgerPayment.account_index] at eq
  change RootMachine.effect accountKey hash (par.seq.val+1) s.tree (receipt z) =
    some (b.state.tree,PayResult.changes z) at eq
  have fe : subtract s.drops (retained z).fee = some b.header.drops :=
    subtract_eq.mpr h.header.burn
  have chose : choose p (retained z) = receipt z := PayExecute.choose_eq z
  change write par s p (retained z) = some (PayResult.mark z,next b)
  simp only [write,chose,eq,Option.bind_eq_bind,Option.some_bind,fe]
  rfl

theorem realizes (ok : Ready c (tip par s) s.tree bs f p x y)
    (valid : ValidatedClose.Eligible n c p)
    (h : PayBlock.Result c.rules (auth c) f (tip par s) RootExample.timing
      s.tree bs p x y [] [m] b) (i : Nat) :
    post n c par s bs i = some (m,next b) := by
  have sel : select n c par s bs = some (f,p,x,y) := PaySigned.select_iff.mpr ⟨ok,valid⟩
  have eq := wrote h
  have only := List.cons.inj h.transaction.only
  simp only [post,sel,Option.bind_eq_bind,Option.some_bind,decision ok,eq,only.1]

theorem total (canon : Mutation.canonical s.tree)
    (sel : select n c par s bs = some (f,p,x,y)) (i : Nat) :
    ∃ m v, Step n c par s bs m v ∧ post n c par s bs i = some (m,v) := by
  obtain ⟨ok,valid⟩ := PaySigned.select_iff.mp sel
  obtain ⟨ms,b,cl,_⟩ := PayLedger.plain_total canon ok RootExample.timing
  have res := PayBlock.result ok.packet cl (PayResult.plain ok.packet cl)
  obtain rfl := res.transaction.only
  exact ⟨_,_,⟨_,_,_,_,_,ok,valid,res,rfl⟩,realizes ok valid res i⟩

theorem post_iff (canon : Mutation.canonical s.tree) :
    post n c par s bs i = some (m,v) ↔ Step n c par s bs m v := by
  constructor
  · intro done
    cases h : select n c par s bs with
    | none => simp [post,h] at done
    | some info =>
      obtain ⟨f,p,x,y⟩ := info
      obtain ⟨_,_,res,eq⟩ := total canon h i
      cases Option.some.inj (eq.symm.trans done)
      exact res
  rintro ⟨f,p,x,y,b,ok,valid,h,rfl⟩
  exact realizes ok valid h i

theorem failure (canon : Mutation.canonical s.tree) :
    post n c par s bs i = none ↔ select n c par s bs = none := by
  cases h : select n c par s bs with
  | none => simp [post,h]
  | some info =>
    obtain ⟨f,p,x,y⟩ := info
    obtain ⟨_,_,_,eq⟩ := total canon h i
    simp [eq]

theorem independent (canon : Mutation.canonical s.tree) (i j : Nat) :
    post n c par s bs i = post n c par s bs j := by
  apply Option.eq_of_eq_some
  rintro ⟨mark,v⟩
  rw [post_iff canon,post_iff canon]
end XRPL.BookPost
