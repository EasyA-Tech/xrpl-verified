import ProtocolIff
import RootCodec

/-! Ordinary existing AccountRoot images. Flags, sequence, owner count and
    the unique native amount come from the very same row as the XRP visitor. -/
namespace XRPL.PayRows
open SHAMap (Key)
open RootCodec (Row)
open InvariantView (Context Attempt)
open FixedTable (sfLedgerEntryType sfFlags sfSequence sfAccount)
open FieldPolicy (read)
open AmountWalk (Tree)

structure Roots where
  old : Key → Row
  new : Key → Row

def scalar (k n : Nat) := Nested.Node.scalar ⟨k,n == 0,n⟩

def tree (r : Row) : Tree :=
  ⟨[scalar sfLedgerEntryType 97,scalar sfFlags r.flags,scalar sfSequence r.sequence,
    scalar 131077 r.previousLedger,scalar 131085 r.owners,
    scalar 327685 (Finality.number (List.ofFn r.previousID)),
    Nested.Node.scalar ⟨393218,r.balance == 0,NativeWire.nativeWord r.balance⟩,scalar sfAccount r.address],
   fun f => if f.code = 393218 then .xrp r.balance else .other⟩

def fields (z : Roots) (k : Key) : FieldPolicy.Fields :=
  ⟨tree (z.old k),tree (z.new k)⟩

def lookup (r : Row) : InvariantCleanup.Facts := {owners := r.owners}

def account (z : Roots) (k : Key) : InvariantCreation.Fields :=
  {sequence := (z.new k).sequence,oldSequence := (z.old k).sequence,flags := (z.new k).flags}

def line (z : Roots) (k : Key) : FreezeLines.Extra :=
  {account := ⟨BitVec.ofNat 160 (z.new k).address,BitVec.ofNat 32 (z.new k).flags⟩}

def data (z : Roots) (height : Nat) : ProtocolInputs.Data :=
  {base := {prev := ⟨height,fun _ => {accounts := account z,lines := line z}⟩,given := fun _ => {fields := fields z}}}

def change (a b : Row) : Accounting.Change := ⟨some (.account a.balance),.account b.balance,false⟩

def events (x : Context) (t : Attempt) :=
  StateTable.events x.base t.table (StateTable.domain t.ops [])

structure Ordinary (x : Context) (t : Attempt) (z : Roots) : Prop where
  tx : x.tx = 0
  edits : ∀ kc ∈ events x t, kc.2 = change (z.old kc.1) (z.new kc.1)
  facts : ∀ k, t.lookups k = lookup (z.new k)
  bounded : ∀ kc ∈ events x t, RootCodec.Valid (z.new kc.1)

theorem no_broker (r : Row) : BrokerAssets.brokerRef (tree r) = none := rfl

theorem kind (a : Row) : read (tree a) sfLedgerEntryType = some 97 := rfl
theorem index (a : Row) : read (tree a) FixedTable.sfLedgerIndex = none := rfl

theorem stable (r : Activation.Rules) (a b : Row) :
    FieldPolicy.Stable r 97 (tree a) (tree b) := by
  refine ⟨?_,fun h => by contradiction⟩
  intro k hk
  simp [FieldPolicy.required,FixedTable.common] at hk
  rcases hk with rfl | rfl
  · exact (kind a).trans (kind b).symm
  exact (index a).trans (index b).symm

theorem flat {t : Tree} (all : ∀ v ∈ t.fields, ∃ f, v = Nested.Node.scalar f)
    {n : Nat} {y : Nested.Node} (path : AmountWalk.At 0 (AmountWalk.root t) n y) :
    (n = 0 ∧ y = AmountWalk.root t) ∨ (n = 1 ∧ ∃ f, y = Nested.Node.scalar f) := by
  induction path with
  | root => exact .inl ⟨rfl,rfl⟩
  | step _ mem ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨_,f,rfl⟩
    · exact .inr ⟨rfl,all _ mem⟩
    contradiction

theorem valid {b : Row} (h : RootCodec.Valid b) : AmountWalk.Valid (tree b) := by
  have bound : b.balance.natAbs ≤ 10^17 := by have := h.balance; omega
  have all : ∀ v ∈ (tree b).fields, ∃ f, v = Nested.Node.scalar f := by
    intro v mem
    simp only [tree,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  intro n y path
  rcases flat all path with ⟨rfl,rfl⟩|⟨rfl,f,rfl⟩
  · exact ⟨by decide,rfl⟩
  refine ⟨by decide,?_⟩
  simp only [AmountWalk.amount,tree]
  split
  · split
    · exact decide_eq_true bound
    rfl
  rfl

end XRPL.PayRows
