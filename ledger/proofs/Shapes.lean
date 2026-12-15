import FormatCheck
import RootCodec
import SkipEntry

/-! Tie three actual encoders to the registered field-presence checker. -/
namespace XRPL.Shapes
open NativeWire

structure Piece where
  ty : Nat
  index : Nat
  data : List Nat

def pack (pieces : List Piece) : List Nat :=
  (pieces.map (fun x => Codec.field x.ty x.index ++ x.data)).flatten

def project (d : Piece → Bool) (v : Piece → Nat) (x : Piece) : Template.Field :=
  ⟨65536*x.ty+x.index,d x,v x⟩

def accepted (tx : Bool) (kind : Nat) (pieces : List Piece)
    (d : Piece → Bool) (v : Piece → Nat) : Bool :=
  match FormatCheck.check tx kind (pieces.map (project d v)) with
  | some (.ok _) => true
  | _ => false

theorem accepted_iff (tx : Bool) (kind : Nat) (pieces : List Piece)
    (d : Piece → Bool) (v : Piece → Nat) :
    accepted tx kind pieces d v = true ↔
      ∃ f ∈ FormatCheck.table tx, f.kind = kind ∧
        Template.Accepts f.fields (pieces.map (project d v)) := by
  have ok : accepted tx kind pieces d v = true ↔ ∃ slots,
      FormatCheck.check tx kind (pieces.map (project d v)) = some (.ok slots) := by
    unfold accepted
    cases FormatCheck.check tx kind (pieces.map (project d v)) with
    | none => simp
    | some r => cases r <;> simp
  rw [ok]
  constructor
  · rintro ⟨slots,success⟩
    obtain ⟨f,mem,eq,pass,_⟩ := FormatCheck.accepts_iff.mp success
    exact ⟨f,mem,eq,pass⟩
  rintro ⟨f,mem,eq,pass⟩
  exact ⟨_,FormatCheck.accepts_iff.mpr ⟨f,mem,eq,pass,rfl⟩⟩

def simple (schema : List Template.Spec) (xs : List Template.Field) : Bool :=
  schema.all (fun s =>
    let n := (Template.rows xs s.code).length
    match s.style with
    | .required => n == 1
    | .optional => decide (n ≤ 1)
    | .defaulted => n == 0) &&
  xs.all (fun x => (schema.map Template.Spec.code).contains x.code)

def covered (tx : Bool) (kind : Nat) (pieces : List Piece)
    (d : Piece → Bool) (v : Piece → Nat) : Bool :=
  match FormatCheck.select tx kind with
  | none => false
  | some f => simple f.fields (pieces.map (project d v))

theorem sufficient {tx : Bool} {kind : Nat} {pieces : List Piece}
    {d : Piece → Bool} {v : Piece → Nat} (test : covered tx kind pieces d v = true) :
    accepted tx kind pieces d v = true := by
  unfold covered at test
  split at test
  · contradiction
  rename_i f selected
  obtain ⟨mem,eq⟩ := FormatCheck.select_iff.mp selected
  obtain ⟨nd,ok,_⟩ := Registry.checked (FormatCheck.includes mem)
  apply (accepted_iff ..).mpr
  refine ⟨f,mem,eq,(Template.success_iff nd).mp ?_⟩
  apply (Template.field_rules nd (fun s hs => (ok s hs).2)).mpr
  simp only [simple,Bool.and_eq_true,List.all_eq_true] at test
  constructor
  · intro s hs
    have shape := test.1 s hs
    cases h : s.style <;> simp [h,Template.Shape] at shape ⊢
    · exact shape
    · exact shape
    · exact Or.inl shape
  intro x hx _
  simpa using test.2 x hx

def payment (p : PaymentPacket.Packet) : List Piece :=
  [⟨1,2,putBE 2 0⟩,⟨2,4,putBE 4 p.seq⟩,⟨6,1,amount p.amount⟩,⟨6,8,amount p.fee⟩,
   ⟨7,3,Codec.vl p.key.length ++ p.key⟩,⟨7,4,Codec.vl p.sig.length ++ p.sig⟩,
   ⟨8,1,account (some p.src)⟩,⟨8,3,account (some p.dst)⟩]

def root (r : RootCodec.Row) : List Piece :=
  [⟨1,1,putBE 2 97⟩,⟨2,2,putBE 4 r.flags⟩,⟨2,4,putBE 4 r.sequence⟩,
   ⟨2,5,putBE 4 r.previousLedger⟩,⟨2,13,putBE 4 r.owners⟩,
   ⟨5,5,(List.ofFn r.previousID).map Fin.val⟩,⟨6,2,amount r.balance⟩,⟨8,1,account (some r.address)⟩]

def hashes (r : SkipEntry.Row) : List Piece :=
  [⟨1,1,[0,104]⟩,⟨2,2,[0,0,0,0]⟩,⟨2,27,(Finality.be 4 r.last).map Fin.val⟩,
   ⟨19,2,(TxMap.frame (SkipEntry.vector r.hashes)).map Fin.val⟩]

theorem payment_shape (p : PaymentPacket.Packet) (d : Piece → Bool) (v : Piece → Nat) :
    pack (payment p) = PaymentPacket.encode p ∧ accepted true 0 (payment p) d v = true := by
  constructor
  · rw [PaymentPacket.release_fields]
    simp only [pack,payment,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.append_assoc]
  exact sufficient rfl

theorem root_shape (r : RootCodec.Row) (d : Piece → Bool) (v : Piece → Nat) :
    pack (root r) = (RootCodec.encode r).map Fin.val ∧ accepted false 97 (root r) d v = true := by
  constructor
  · rw [RootCodec.release_fields]
    simp only [pack,root,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.append_assoc]
  exact sufficient rfl

theorem hashes_shape (r : SkipEntry.Row) (d : Piece → Bool) (v : Piece → Nat) :
    pack (hashes r) = (SkipEntry.encode r).map Fin.val ∧ accepted false 104 (hashes r) d v = true := by
  constructor
  · simp only [pack,hashes,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.append_assoc,SkipEntry.encode,List.map_append]
    rfl
  exact sufficient rfl

end XRPL.Shapes
