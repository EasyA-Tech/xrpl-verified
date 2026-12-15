import CredGrant
import CredKey
import CredDomainRecord
import Mutation

/-! Place the credential and permissioned-domain projections in one tree.
    The account and directory records are not part of this write set. -/
namespace XRPL.CredStore
open CredAccess
open SHAMap (Tree Key Blob lookup root verifyProofPath walk)

abbrev Slot := Sum CredActions.Key Nat
abbrev Cell := Sum CredActions.Row CredDomain.Row

def domainKey (id : Nat) : Key := (RootCodec.word 32 id).get

def address : Slot → Key
  | .inl k => CredKey.key SHAHalf.hash k
  | .inr id => domainKey id

theorem from_digest (d : SHAMap.Digest) : domainKey (CredDomainKeys.unsigned d) = d := by
  have num : NativeWire.putBE 32 (Finality.number (List.ofFn d)) = (List.ofFn d).map Fin.val := by
    simpa only [List.length_ofFn] using (PayEncoding.put_number (List.ofFn d)).2
  have eq : (RootCodec.word 32 (CredDomainKeys.unsigned d)).toList = List.ofFn d := by
    rw [RootCodec.word_bytes,CredDomainKeys.unsigned,num,PayEncoding.unbytes]
  apply SHAMap.ofFn_unique
  rw [domainKey,CredDomainKeys.array_view,eq]

theorem resolved (h : SHAMap.Hash) (x : CredDomain.Packet) (fix : Bool)
    (fresh : x.domain = none) :
    address (.inr (CredDomainKeys.resolve h x fix)) = h (CredDomainKeys.input x fix) := by
  have id : CredDomainKeys.resolve h x fix =
      CredDomainKeys.unsigned (h (CredDomainKeys.input x fix)) := by
    simp only [CredDomainKeys.resolve,fresh,Option.getD_none,CredDomainKeys.id]
  exact (congrArg (fun n => address (.inr n)) id).trans (from_digest (h (CredDomainKeys.input x fix)))

theorem new_domain (x : CredDomain.Packet) (f : CredDomain.Facts) (fresh : x.domain = none) :
    address (.inr (CredDomainKeys.native x f)) =
      SHAHalf.hash (CredDomainKeys.input x f.fixCleanup) :=
  resolved SHAHalf.hash x f.fixCleanup fresh

def focus : Event → Slot
  | .credential e => .inl (CredBook.slot e)
  | .domain e => .inr (CredDomainBook.target e)

def cell (s : State) : Slot → Option Cell
  | .inl k => (s.credentials.rows k).map Sum.inl
  | .inr id => (s.domains.rows id).map Sum.inr

structure Meta where
  seq : Nat
  previous : Nat
  flags : Nat
  deriving DecidableEq, Repr

def record (m : Meta) (r : CredActions.Row) : CredRecord.Record := ⟨m.seq,m.previous,r⟩
def domain (m : Meta) (r : CredDomain.Row) : CredDomainRecord.Record :=
  ⟨m.flags,m.seq,m.previous,r⟩

def decode (k : Slot) (b : Blob) : Option Cell :=
  match k with
  | .inl key => (CredKey.decodeFor key b).map fun r => .inl r.row
  | .inr _ => (CredDomainRecord.decode (b.map Fin.val)).map fun r => .inr r.row

def encode (m : Meta) : Cell → Blob
  | .inl r => CredKey.payload (record m r)
  | .inr r => TxMap.bytes (CredDomainRecord.encode (domain m r))

def Fits (m : Meta) : Cell → Prop
  | .inl r => CredRecord.Valid (record m r)
  | .inr r => CredDomainRecord.Valid (domain m r)

def CanWrite (m : Meta) (s : State) (k : Slot) :=
  ∀ v, cell s k = some v → Fits m v

variable {s t : State} {e : Event} {k : Slot} {m : Meta}

theorem map_value {α β : Type} (x : α) (f : α → β) :
    (some x).map f = some (f x) := rfl

theorem roundtrip (ok : Supported s) (fit : CanWrite m s k) :
    ((cell s k).map (encode m)).bind (decode k) = cell s k := by
  cases k with
  | inl key =>
    cases eq : s.credentials.rows key with
    | none => simp [cell,eq]
    | some r =>
      have v : CredRecord.Valid (record m r) := fit (.inl r) (by simp [cell,eq])
      have atKey : (record m r).row.key = key := (CredBook.last ok.1 eq).1
      have hr := CredKey.decodeFor_iff.mpr ⟨v,atKey,rfl⟩
      simp only [cell,eq,map_value,Option.some_bind,encode,decode,hr]
      rfl
  | inr id =>
    cases eq : s.domains.rows id with
    | none => simp [cell,eq]
    | some r =>
      have v : CredDomainRecord.Valid (domain m r) := fit (.inr r) (by simp [cell,eq])
      have hr := CredDomainRecord.decode_iff.mpr ⟨v,rfl⟩
      have bytes := TxMap.bytes_exact (CredDomainRecord.encode_bytes v)
      simp only [cell,eq,map_value,Option.some_bind,encode,decode,bytes,hr]
      rfl

theorem frame (done : step s e = some t) (off : k ≠ focus e) : cell t k = cell s k := by
  cases e with
  | credential z =>
    cases h : CredBook.step s.credentials z with
    | none => simp [step,h] at done
    | some next =>
      simp [step,h] at done
      subst t
      cases k with
      | inl key =>
        have ne : key ≠ CredBook.slot z := by simpa [focus] using off
        simp [cell,(CredBook.frame ne h).1]
      | inr id => rfl
  | domain z =>
    simp [step] at done
    subst t
    cases k with
    | inl key => rfl
    | inr id =>
      have ne : id ≠ CredDomainBook.target z := by simpa [focus] using off
      simp [cell,(CredDomainBook.frame _ _ ne).1]

end XRPL.CredStore
