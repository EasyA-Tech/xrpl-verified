import LocalChecks

/-! The specialised Payment decoder supplies every observation needed by
    local selection on this format. Field payloads remain in the packet. -/
namespace XRPL.LocalPayment
open Template Nested Shapes PaymentPacket

def observations : LocalChecks.Data :=
  ⟨fun _ => false, fun _ => none, fun _ => []⟩

/-- Required fields have no prohibition on default values. We record default
    status for the two present AccountIDs (false) and use placeholders where
    no local rule inspects it. TransactionType has value zero. -/
def defaults (x : Piece) := x.ty == 1
def ids (_ : Piece) : Nat := 0

def structureOf (p : Packet) :=
  (SignedFields.packetFields p defaults ids).map Node.scalar

def skeleton : List Node :=
  [Node.scalar ⟨65538,true,0⟩,Node.scalar ⟨131076,false,0⟩,Node.scalar ⟨393217,false,0⟩,
    Node.scalar ⟨393224,false,0⟩,Node.scalar ⟨458755,false,0⟩,Node.scalar ⟨458756,false,0⟩,
    Node.scalar ⟨524289,false,0⟩,Node.scalar ⟨524291,false,0⟩]

theorem same (p : Packet) : structureOf p = skeleton := rfl

theorem fields (p : Packet) : (structureOf p).map top = SignedFields.packetFields p defaults ids := rfl

theorem scalar (f : Field) : inspect (.scalar f) = true ↔
    f.code ∈ Catalog.codes ∧ Catalog.encodable f.code = true ∧
    f.code ∉ InnerTable.objects ∧ f.code ∉ InnerTable.arrays := by
  rw [inspect,Bool.and_eq_true,visit_iff]
  simp [within,children,Local]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem passes (p : Packet) : LocalChecks.localChecks observations 0 (structureOf p) = true := by
  obtain ⟨out,good,_⟩ := SignedFields.payment_agreement p defaults ids
  have good' : FormatCheck.check true 0 (skeleton.map top) = some (.ok out) := good
  have tag : MptCheck.typeIn (skeleton.map top) = some 0 := by decide
  have pass : Decoded.check false 0 skeleton observations.mpt = some out := by
    rw [Decoded.steps]
    refine ⟨⟨by simp [ObjectOrder.Ordered],good'⟩,?_,tag,?_⟩
    · simp only [skeleton,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
        implies_true,and_true,scalar]
      repeat' first | apply And.intro | decide
    exact (MptCheck.tagged_rules tag good').mpr (by intros; contradiction)
  rw [same,LocalChecks.localChecks,LocalChecks.base,pass]
  simp only [Option.isSome_some,Bool.true_and]
  decide

theorem read_accepted {bs : List Nat} {p : Packet} (ok : decode bs = some p) :
    LocalChecks.read observations bs.length (structureOf p) = some 0 := by
  obtain ⟨v,rfl⟩ := (decode_iff bs p).mp ok
  exact LocalChecks.read_iff.mpr
    ⟨(size_bounds v).1,(size_bounds v).2,LocalChecks.local_iff.mp (passes p)⟩

def checked (bs : List Nat) : Option Packet := do
  let p ← decode bs
  let k ← LocalChecks.read observations bs.length (structureOf p)
  if k = 0 then some p else none

theorem unchanged (bs : List Nat) : checked bs = decode bs := by
  unfold checked
  cases ok : decode bs with
  | none => rfl
  | some p => simp [read_accepted ok]

theorem checked_iff (bs : List Nat) (p : Packet) :
    checked bs = some p ↔ Valid p ∧ bs = encode p := by
  rw [unchanged,decode_iff]

theorem recovered {bs : List Nat} {p : Packet} (ok : checked bs = some p) :
    ∃ slots, Decoded.check true 0 (structureOf p) observations.mpt = some slots ∧
      SignedFields.emit (payment p) (SignedFields.getSortedFields true slots) = bs ∧
      ∀ enabled, SignedFields.message p slots enabled = TxMap.bytes (signingBytes p) := by
  obtain ⟨_,rfl⟩ := (checked_iff _ _).mp ok
  obtain ⟨out,good,_,enc,_,msg⟩ := SignedFields.payment_agreement p defaults ids
  refine ⟨out,?_,enc,msg⟩
  obtain ⟨s,h⟩ := LocalChecks.decoded (Bool.and_eq_true_iff.mp (passes p)).1
  obtain ⟨_,inner⟩ := Decoded.steps.mp h
  rw [Decoded.steps]
  refine ⟨⟨?_,by rw [fields]; exact good⟩,inner⟩
  intro _
  change List.Pairwise (fun a b : Nat => a < b)
    [65538,131076,393217,393224,458755,458756,524289,524291]
  decide

end XRPL.LocalPayment
