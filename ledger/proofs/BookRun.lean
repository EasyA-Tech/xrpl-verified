import BookPost
import BookTx

/-! Process an ordered list of packet bytes. Keep the offset as a natural
    number until final serialization, which checks the 32-bit count bound. -/
namespace XRPL.BookRun
open SHAMap
open Book (State Step Trace tip)
open LedgerPayment (Config auth)
open Record (Mark)
open BookPost (post select)
open Settlement (wire packet fee)
open SHAHalf (hash)
open PaymentPacket (Packet)

def run (n : Nat) (c : Config) (par : Finality.Header) (s : State)
    (i : Nat) : List (List Nat) → Option (List Mark × State)
  | [] => some ([],s)
  | bs :: xs => do
    let (m,u) ← post n c par s bs i
    let (ms,v) ← run n c par u (i+1) xs
    some (m::ms,v)

variable {n : Nat} {c : Config} {par : Finality.Header} {s u v : State}
  {bs : List Nat} {xs ys : List (List Nat)} {m : Mark} {ms ns : List Mark} {i : Nat}

theorem run_iff (can : Mutation.canonical s.tree) :
    run n c par s i xs = some (ms,v) ↔ Trace n c par s xs ms v := by
  induction xs generalizing s i ms with
  | nil =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .nil _
    intro h; cases h; rfl
  | cons bs xs ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some]
    constructor
    · rintro ⟨⟨a,b⟩,hit,⟨marks,out⟩,done,eq⟩
      cases Option.some.inj eq
      have step := (BookPost.post_iff can).mp hit
      exact .cons step ((ih (Book.canonical step)).mp done)
    intro h
    cases h with
    | cons step tail =>
      exact ⟨_,(BookPost.post_iff can).mpr step,_,(ih (Book.canonical step)).mpr tail,rfl⟩

theorem offset (can : Mutation.canonical s.tree) (i j : Nat) :
    run n c par s i xs = run n c par s j xs := by
  apply Option.eq_of_eq_some
  rintro ⟨_,_⟩
  rw [run_iff can,run_iff can]

theorem length (tr : Trace n c par s xs ms v) : ms.length = xs.length := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem only {f : StoredPolicy.Fees} {p : Packet} {x y : RootCodec.Row} {b : Seal.Block}
    (res : PayBlock.Result c.rules (auth c) f (tip par s)
      RootExample.timing s.tree bs p x y [] [m] b) :
    m = PayResult.mark (PaySchedule.input c.rules (auth c) (tip par s) s.tree p x y) :=
  (List.cons.inj res.transaction.only).1

theorem mark (h : Step n c par s bs m v) :
    PaymentPacket.Valid (packet m.receipt) ∧ Record.Good m ∧ bs = wire m.receipt ∧
    fee m.receipt = (packet m.receipt).fee := by
  obtain ⟨_,p,x,y,_,ok,_,res,_⟩ := h
  obtain rfl := only res
  have full := BookTx.mark_valid res.protocol.ready ok.packet.valid
  refine ⟨full.1,full.2,?_,?_⟩
  · rw [PayResult.mark,wire,PayExecute.packet]
    exact ok.packet.wire
  · rw [PayResult.mark,PayExecute.packet,PayExecute.charge]

theorem valid (tr : Trace n c par s xs ms v) (limit : xs.length ≤ 2^32) : BookTx.Valid ms := by
  refine ⟨by rwa [length tr],?_⟩
  clear limit
  induction tr with
  | nil => simp
  | cons h _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|later
    · exact ⟨(mark h).1,(mark h).2.1⟩
    exact ih z later

theorem wires (tr : Trace n c par s xs ms v) :
    (BookTx.receipts ms).map wire = xs := by
  induction tr with
  | nil => rfl
  | cons h _ ih =>
    simp only [BookTx.receipts,List.map_cons,← (mark h).2.2.1]
    exact congrArg (List.cons _) ih

theorem amounts (tr : Trace n c par s xs ms v) :
    (BookTx.receipts ms).map fee = (BookTx.receipts ms).map (fun r => (packet r).fee) := by
  apply List.map_congr_left
  intro r hr
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hr
  clear hr
  induction tr generalizing a with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl | later
    · exact (mark h).2.2.2
    exact ih _ later

theorem append (left : Trace n c par s xs ms u) (right : Trace n c par u ys ns v) :
    Trace n c par s (xs ++ ys) (ms ++ ns) v := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h (ih right)

theorem prefix_at (tr : Trace n c par s xs ms v) (hit : ms[i]? = some m) :
    ∃ bs u w, xs[i]? = some bs ∧
      Trace n c par s (xs.take i) (ms.take i) u ∧ Step n c par u bs m w ∧
      Trace n c par w (xs.drop (i+1)) (ms.drop (i+1)) v := by
  induction tr generalizing i with
  | nil => simp at hit
  | @cons s bs z u xs ms v h tail ih =>
    cases i with
    | zero =>
      have eq : z = m := Option.some.inj hit
      subst z
      exact ⟨_,_,_,rfl,.nil _,h,tail⟩
    | succ i =>
      obtain ⟨a,r,w,hit',first,one,last⟩ := ih (i := i) hit
      exact ⟨a,r,w,hit',.cons h first,one,last⟩

def Stopped (n : Nat) (c : Config) (par : Finality.Header) (s : State)
    (xs : List (List Nat)) :=
  ∃ pre bs rest ms u, xs = pre ++ bs::rest ∧ Trace n c par s pre ms u ∧
    select n c par u bs = none

theorem stuck (can : Mutation.canonical s.tree) (failed : run n c par s i xs = none) :
    Stopped n c par s xs := by
  induction xs generalizing s i with
  | nil => contradiction
  | cons bs xs ih =>
    cases eq : post n c par s bs i with
    | none => exact ⟨[],bs,xs,[],s,rfl,.nil _,(BookPost.failure can).mp eq⟩
    | some out =>
      obtain ⟨m,u⟩ := out
      have step := (BookPost.post_iff can).mp eq
      have fail : run n c par u (i+1) xs = none := by
        cases r : run n c par u (i+1) xs with
        | none => rfl
        | some p => simp [run,eq,r] at failed
      obtain ⟨pre,a,rest,ms,v,rfl,tr,stop⟩ := ih (Book.canonical step) fail
      exact ⟨bs::pre,a,rest,m::ms,v,rfl,.cons step tr,stop⟩

theorem halted (can : Mutation.canonical s.tree) (tr : Trace n c par s xs ms u)
    (no : select n c par u bs = none) (i : Nat) (ys : List (List Nat)) :
    run n c par s i (xs ++ bs::ys) = none := by
  induction tr generalizing i with
  | nil => simp [run,(BookPost.failure can).mpr no]
  | cons h _ ih =>
    have eq := (BookPost.post_iff (i := i) can).mpr h
    simp [run,eq,ih (Book.canonical h) no (i+1)]

theorem failed_iff (can : Mutation.canonical s.tree) :
    run n c par s i xs = none ↔ Stopped n c par s xs := by
  refine ⟨stuck can,?_⟩
  rintro ⟨_,_,_,_,_,rfl,tr,stop⟩
  exact halted can tr stop i _

end XRPL.BookRun
