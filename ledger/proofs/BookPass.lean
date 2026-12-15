import BookOrdered

/-! The initial scheduler pass sets TapRetry. The later invariant fee claim
    is still an applied transaction for the admitted payment family. -/
namespace XRPL.BookPass
open SHAMap (Tree)
open LedgerPayment (Config auth)
open PaymentPacket (Packet encode)
open Record (Mark)
open Book (State Step Trace start tip)
open BookOrder (item order)
open PayInput (Case Ready context)
open PayDispatch (data request profile retained)

def observed (z : Case) (i : Nat) (retry : Bool) :=
  PayMetadata.measure (context z) (data z)
    {request z false with retry := retry, affected := (InvariantView.changes (context z) (PayStage.trial z .original)).length}
    (profile z (PayExecute.id z) i)

def route (z : Case) (i : Nat) (retry : Bool) : Option InvariantFallback.Candidate :=
  match ProtocolExecution.execute (context z) (data z) (observed z i retry) with
  | .applied a => some a
  | _ => none

def post (n : Nat) (c : Config) (par : Finality.Header) (s : State)
    (bs : List Nat) (i : Nat) (retry : Bool) : Option (Mark × State) := do
  let (_,p,x,y) ← BookPost.select n c par s bs
  let e := PayCache.crypto (PayCache.pair p.src p.dst) (auth c)
  let z := PaySignedFast.cache (PaySchedule.input c.rules e (tip par s) s.tree p x y)
  let a ← route z i retry
  BookPost.write par s p a

variable {z : Case} {n : Nat} {c : Config} {par : Finality.Header} {s u v : State}
  {bs : List Nat} {m : Mark} {ms : List Mark} {ps : List Packet} {set t : Tree}

theorem measured (h : Ready z) (i : Nat) (retry : Bool) :
    observed z i retry = {request z false with retry := retry} := by
  rw [observed,PayMetadata.measured,PayStage.count h]; rfl

theorem applied (h : Ready z) (i : Nat) (retry : Bool) :
    ProtocolExecution.execute (context z) (data z) (observed z i retry) =
      .applied (retained z) := by
  rw [measured h]
  have eq := PayDispatch.applied h
  unfold PayDispatch.outcome at eq
  cases retry <;> exact eq

theorem route_eq (h : Ready z) (i : Nat) (retry : Bool) :
    route z i retry = some (retained z) := by
  rw [route,applied h]

theorem post_eq (n : Nat) (c : Config) (par : Finality.Header) (s : State)
    (bs : List Nat) (i : Nat) (retry : Bool) :
    post n c par s bs i retry = BookPost.post n c par s bs i := by
  cases sel : BookPost.select n c par s bs with
  | none => simp only [post,BookPost.post,sel,Option.bind_eq_bind,Option.none_bind]
  | some w =>
    obtain ⟨f,p,x,y⟩ := w
    have ok := (PaySigned.select_iff.mp sel).1
    have h : Ready (PaySchedule.input c.rules (auth c) (tip par s) s.tree p x y) :=
      PayInput.accepted _ _ ok.packet
    simp only [post,BookPost.post,sel,Option.bind_eq_bind,Option.some_bind,
      PaySignedFast.cache_eq,PayCache.same _ _ (LedgerPayment.account_index c),
      route_eq h,BookPost.decision ok]

theorem realizes (h : Step n c par s bs m v) (i : Nat) (retry : Bool) :
    post n c par s bs i retry = some (m,v) := by
  obtain ⟨_,_,_,_,_,ok,valid,res,rfl⟩ := h
  rw [post_eq,BookPost.realizes ok valid res]

/-- Characterize the retained TER, separate from the scheduler category. -/
theorem retained_cases (h : Step n c par s bs m v) :
    ∃ p, bs = encode p ∧ PaymentPacket.Valid p ∧
      ((m.receipt = .paid p ∧ m.code = 0) ∨
       (m.receipt = .charged p p.fee ∧ m.code = 147)) := by
  obtain ⟨_,p,x,y,_,ok,_,res,_⟩ := h
  refine ⟨p,ok.packet.wire,ok.packet.valid,?_⟩
  rw [BookRun.only res]
  let z := PaySchedule.input c.rules (auth c) (tip par s) s.tree p x y
  have hp : z.p = p := rfl
  change (PayExecute.receipt z = _ ∧ (PayDispatch.code z).toNat = 0) ∨
    (PayExecute.receipt z = _ ∧ (PayDispatch.code z).toNat = 147)
  cases g : PayDispatch.blocked z <;> simp [PayExecute.receipt,PayDispatch.code,g,hp]

structure Acc where
  book : State
  marks : List Mark
  failures : List (BitVec 256)

abbrev Schedule := Ordering.Step Packet Acc
abbrev Seen := Ordering.Tx Packet → Bool

/-- Leave every unsupported outcome to the caller. -/
def step (n : Nat) (c : Config) (par : Finality.Header) (fallback : Schedule) : Schedule :=
  fun retry a x =>
    match post n c par a.book (encode x.data) a.marks.length retry with
    | some (m,u) => (⟨u,a.marks ++ [m],a.failures⟩,.success)
    | none => fallback retry a x

theorem hit {p : Packet} (h : Step n c par s (encode p) m v)
    (fallback : Schedule) (pre : List Mark) (log : List (BitVec 256)) (retry : Bool) :
    step n c par fallback retry ⟨s,pre,log⟩ (item p) = (⟨v,pre ++ [m],log⟩,.success) := by
  simp only [step,item,realizes h]

theorem pass (tr : Trace n c par s (ps.map encode) ms v) (seen : Seen)
    (fresh : ∀ p ∈ ps, seen (item p) = false)
    (fallback : Schedule) (pre : List Mark) (log : List (BitVec 256)) (retry : Bool) :
    Ordering.pass (step n c par fallback) seen retry ⟨s,pre,log⟩ (ps.map item) =
      ⟨⟨v,pre ++ ms,log⟩,[],ps.length⟩ := by
  induction ps generalizing s pre ms with
  | nil => cases tr; simp [Ordering.pass]
  | cons p ps ih =>
    cases tr with
    | cons h tail =>
      rename_i m u ms
      have rest := ih tail (fun q hq => fresh q (List.mem_cons_of_mem _ hq)) (pre ++ [m])
      simp only [List.map_cons,Ordering.pass,fresh p (.head _),Bool.false_eq_true,if_false,
        hit h,rest,List.append_assoc,List.singleton_append,List.length_cons]

theorem empty (step : Schedule) (seen : Seen) (i : Nat) (retry : Bool)
    (a : Acc) (fuel : Nat) :
    Ordering.passes step seen i retry a [] fuel = ⟨a,[],0⟩ := by
  induction fuel generalizing i retry with
  | zero => rfl
  | succ fuel ih => cases retry <;> rw [Ordering.passes] <;> simp [Ordering.pass,ih]

theorem passes (tr : Trace n c par s (ps.map encode) ms v) (seen : Seen)
    (fresh : ∀ p ∈ ps, seen (item p) = false) (fallback : Schedule) :
    Ordering.passes (step n c par fallback) seen 0 true ⟨s,[],[]⟩ (ps.map item) 3 =
      ⟨⟨v,ms,[]⟩,[],ps.length⟩ := by
  rw [Ordering.passes]
  have h := pass tr (fun x => 0 == (0 : Nat) && seen x) (by simpa using fresh) fallback [] [] true
  rw [h]
  simp [empty]

theorem run (tr : Trace n c par s ((order set ps).map encode) ms v) (seen : Seen)
    (fresh : ∀ p ∈ ps, seen (item p) = false) (fallback : Schedule) :
    Ordering.run (BookOrder.word (BookSet.salt set)) (step n c par fallback) seen
        ⟨s,[],[]⟩ (ps.map item) = ⟨⟨v,ms,[]⟩,[],ps.length⟩ := by
  have hp := BookOrder.perm set ps
  rw [Ordering.run,← BookOrder.roundtrip,
    passes tr seen (fun p h => fresh p (hp.mem_iff.mp h)),hp.length_eq]

theorem ordered {xs : List (List Nat)} {clock : Seal.Timing} {b : Seal.Block}
    (can : Mutation.canonical t)
    (ok : BookOrdered.build n c par clock t xs = some (ms,b)) :
    ∃ ps set old hist v, xs = ps.map encode ∧ BookSet.Certified ps set ∧
      HistoryPayment.Loaded SHAHalf.hash t par.seq.val old hist ∧
      Trace n c par (start par t) ((order set ps).map encode) ms v ∧
      BookTx.Certified ms b.tx ∧ BookClose.Result par clock v.tree b.tx v.drops old hist b ∧
      ∀ fallback : Schedule,
        Ordering.run (BookOrder.word (BookSet.salt set)) (step n c par fallback)
          (fun _ => false) ⟨start par t,[],[]⟩ (ps.map item) = ⟨⟨v,ms,[]⟩,[],xs.length⟩ := by
  obtain ⟨ps,set,rfl,cert,_,old,hist,v,loaded,tr,tx,close⟩ := (BookOrdered.build_iff can).mp ok
  refine ⟨_,_,_,_,_,rfl,cert,loaded,tr,tx,close,fun f => ?_⟩
  rw [List.length_map]
  exact run tr _ (fun _ _ => rfl) f

theorem retained {xs : List (List Nat)} (tr : Trace n c par s xs ms v)
    (mem : m ∈ ms) :
    ∃ p, encode p ∈ xs ∧ PaymentPacket.Valid p ∧
      ((m.receipt = .paid p ∧ m.code = 0) ∨
       (m.receipt = .charged p p.fee ∧ m.code = 147)) := by
  induction tr with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · obtain ⟨p,rfl,rest⟩ := retained_cases h
      exact ⟨p,.head _,rest⟩
    obtain ⟨p,hp,rest⟩ := ih tail
    exact ⟨p,List.mem_cons_of_mem _ hp,rest⟩

end XRPL.BookPass
