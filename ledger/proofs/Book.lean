import PayProof

/-! Each admitted transaction sees a new provisional snapshot. The sequence
    stays at the parent value until all receipts have been posted. -/
namespace XRPL.Book
open SHAMap
open SHAHalf (hash accountKey)
open LedgerPayment (Config auth)
open PaymentPacket (Packet)
open Record (Mark)

structure State where
  tree : Tree
  drops : Fin (256^8)

def start (par : Finality.Header) (t : Tree) : State := ⟨t,par.drops⟩

def tip (par : Finality.Header) (s : State) : Finality.Header :=
  {par with state := SHAHalf.firstHalf (DigestBridge.stateRootBytes s.tree), drops := s.drops}

def next (b : Seal.Block) : State := ⟨b.state.tree,b.header.drops⟩

def Step (n : Nat) (c : Config) (par : Finality.Header) (s : State)
    (bs : List Nat) (m : Mark) (v : State) : Prop :=
  ∃ f p x y b, LedgerPayment.Ready c (tip par s) s.tree bs f p x y ∧
    ValidatedClose.Eligible n c p ∧
    PayBlock.Result c.rules (auth c) f (tip par s) RootExample.timing s.tree bs p x y [] [m] b ∧
    v = next b

inductive Trace (n : Nat) (c : Config) (par : Finality.Header) :
    State → List (List Nat) → List Mark → State → Prop where
  | nil (s) : Trace n c par s [] [] s
  | cons {s bs m u xs ms v} : Step n c par s bs m u → Trace n c par u xs ms v →
      Trace n c par s (bs::xs) (m::ms) v

variable {n : Nat} {c : Config} {par : Finality.Header} {s u v : State}
  {bs : List Nat} {xs : List (List Nat)} {m : Mark} {ms : List Mark}

theorem digest (par : Finality.Header) (s : State) :
    (tip par s).state = root hash s.tree := DigestBridge.restore_state _

theorem canonical (h : Step n c par s bs m v) : Mutation.canonical v.tree := by
  obtain ⟨_,_,_,_,_,_,_,res,rfl⟩ := h
  exact res.header.reproduced.ok

theorem final (canon : Mutation.canonical s.tree) (tr : Trace n c par s xs ms v) :
    Mutation.canonical v.tree := by
  induction tr with
  | nil => exact canon
  | cons h _ ih => exact ih (canonical h)

end XRPL.Book
