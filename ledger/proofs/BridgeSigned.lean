import BridgeSource
import BridgeQuorum

/-! Signed ordinary claims. Every counted ballot has an origin among the
    actual submitted packets. Assumes decoded fields within their widths. -/
namespace XRPL.BridgeSigned
open BridgeSetup (Spec)
open BridgePath (Action Policy)
open BridgeSource (Packet Width Sender envelope proof request)
open BridgePost (Ledger Outcome)
open BridgeWitness (Vote Env)
open SignedClose (Primitives)
open BridgeFinalize (Input)

inductive Command where
  | reserve (x : BridgeAllocate.Request) (before : Int)
  | owner (x : BridgeManual.Request)
  | witness (cleanup : Bool) (x : Packet)

abbrev Item := Policy × Command

def lower (q : Primitives) (b : Spec) : Item → Action
  | (d,.reserve x n) => (d,.reserve x n)
  | (d,.owner x) => (d,.owner x)
  | (d,.witness clean x) => (d,.witness (request q x) (proof clean q b x))

def Fits (b : Spec) (ins : List Item) :=
  ∀ d clean x, (d,Command.witness clean x) ∈ ins →
    Width b x ∧ FlightKey.Bytes x.key ∧ FlightKey.Bytes x.sig

def From (q : Primitives) (b : Spec) (ins : List Item) (id src : Nat) (v : Vote) : Prop :=
  ∃ d clean x, (d,Command.witness clean x) ∈ ins ∧
    BridgeMessage.Valid (envelope b x).msg ∧ BridgeSignature.Accepted clean q (envelope b x) ∧
    x.id = id ∧ x.source = src ∧ v = Sender q b x

def start (accounts : BridgeTransfer.Accounts) : Ledger := ⟨BridgeIDs.empty,accounts⟩

def run (q : Primitives) (b : Spec) (balances : BridgeTransfer.Accounts) (ins : List Item) :=
  BridgePath.run b (start balances) (ins.map (lower q b))

variable {b : Spec} {q : Primitives} {balances : BridgeTransfer.Accounts}
    {ins : List Item} {os : List Outcome} {u : Ledger} {o : Outcome}
    {k : Nat} {i : Input}

theorem provides (q : Primitives) (fit : Fits b ins) :
    ∀ a ∈ ins.map (lower q b), BridgeOrigin.Provides (From q b ins) a := by
  intro a inside
  obtain ⟨⟨d,y⟩,mem,rfl⟩ := List.mem_map.mp inside
  cases y with
  | reserve | owner => trivial
  | witness clean x =>
    obtain ⟨width,key,sig⟩ := fit _ _ _ mem
    intro passed
    have flight : BridgeAuto.flight (proof clean q b x) (request q x) = 0 := passed
    exact ⟨d,clean,x,mem,BridgeSource.valid width flight,(BridgeSource.flight_iff key sig).mp flight,
      rfl,rfl,rfl⟩

theorem stable (fit : Fits b ins) (h : run q b balances ins = (os,u)) :
    BridgeOrigin.Stored (From q b ins) u.ids :=
  (BridgeQuorum.history (s := start balances) BridgeIDs.empty_valid
    (BridgeOrigin.fresh _) (provides q fit) h).1

theorem signers (fit : Fits b ins) (h : run q b balances ins = (os,u)) (mem : o ∈ os)
    (used : o.edit = .consume k) (paid : o.paid = some i) :
    ∃ a ∈ ins, BridgeQuorum.Supported (From q b ins) b a.1.signers k i := by
  obtain ⟨a,inside,yes⟩ := (BridgeQuorum.history (s := start balances) BridgeIDs.empty_valid
    (BridgeOrigin.fresh _) (provides q fit) h).2 o mem k i used paid
  obtain ⟨⟨d,cmd⟩,hit,rfl⟩ := List.mem_map.mp inside
  refine ⟨_,hit,?_⟩
  cases cmd <;> exact yes

def slip (o : Outcome) : Option (Nat × Input) :=
  match o.edit,o.paid with
  | .consume id,some i => some (id,i)
  | _,_ => none

def paid (os : List Outcome) := os.filterMap slip

theorem listed : (k,i) ∈ paid os ↔
    ∃ o ∈ os, o.edit = .consume k ∧ o.paid = some i := by
  rw [paid,List.mem_filterMap]
  constructor
  · rintro ⟨o,mem,eq⟩
    unfold slip at eq
    split at eq
    · rename_i id entry he hp
      cases Option.some.inj eq
      exact ⟨o,mem,he,hp⟩
    contradiction
  rintro ⟨o,mem,he,hp⟩
  exact ⟨o,mem,by rw [slip,he,hp]⟩

theorem paid_ids (b : Spec) (s : Ledger) (as : List Action) :
    ((paid (BridgePath.run b s as).1).map Prod.fst) =
      (((BridgePath.run b s as).1).map Outcome.edit).filterMap BridgeIDs.consumed := by
  induction as generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have same := BridgePath.paid_iff b s a
    have tail := ih (BridgePath.apply b s a).ledger
    simp only [paid] at tail ⊢
    simp only [BridgePath.run,List.map_cons,List.filterMap_cons,slip]
    cases e : (BridgePath.apply b s a).edit <;>
      cases h : (BridgePath.apply b s a).paid <;>
      simp [e,h,BridgeIDs.consumed,tail] at same ⊢

theorem unique (h : run q b balances ins = (os,u)) : ((paid os).map Prod.fst).Nodup := by
  have eq := paid_ids b (start balances) (ins.map (lower q b))
  unfold run at h
  rw [h] at eq
  rw [eq]
  exact (BridgePath.once BridgeIDs.empty_valid h).2.2

end XRPL.BridgeSigned
