import OfferRecord
import OfferDemo

/-! The permissioned USD/XRP member order plus three synthetic token
    combinations. Record metadata is supplied at the serialization boundary. -/
namespace XRPL.OfferVectors
open OfferCreate (Asset Amount)
open OfferRecord (Record Valid encode decode)
open OfferBookKey (directory)
open OfferIndex (number owner page)
open NativeWire (putBE)
open OracleWire (Bytes)

def member : Record := ⟨103,4,OfferDemo.value⟩
def docInput := CredDomainKeys.input CredScenario.settings true

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem domain_key : CredScenario.doc = CredDomainKeys.unsigned (SHAHalf.hash docInput) := rfl

theorem memberValid : Valid member := by
  have fit : CredScenario.doc < 256^32 := by
    rw [domain_key]
    exact CredDomainKeys.bounded _
  apply OfferRecord.build_valid
  · decide
  · decide
  · decide
  · change 1200 < 256^4
    decide
  · change 42 < 256^20
    decide
  · exact fit
  · decide
  · decide
  · intro _
    decide
  · change OfferAmount.Valid OfferExample.pays
    decide
  · change OfferAmount.Valid OfferExample.gets
    decide
  · change OfferDemo.quality < 2^64
    decide

theorem member_read : decode (encode member) = some member :=
  OfferRecord.decode_encode memberValid

theorem member_refs :
    OfferCancel.refs member.order.row = [.owner 42 0,.book OfferDemo.primary 0,
      .book OfferDemo.secondary 0] ∧
    (OfferCancel.refs member.order.row).map OfferIndex.address =
      [OfferIndex.owner 42,OfferDemo.primary,OfferDemo.secondary] := ⟨rfl,rfl⟩

theorem member_size : (encode member).length = 270 := by
  rw [OfferRecord.size,OfferAmount.width,OfferAmount.width,OfferAdditional.size]
  rfl

def one : Nat := 85 * 2^56 + 10^15
def alpha : Amount := ⟨.mpt 13 21,1,false,0⟩
def beta : Amount := ⟨.mpt 4294967295 12,2^63 - 1,false,0⟩
def usd := OfferExample.pays

abbrev Address := Asset → Asset → Option Nat → Nat → Nat

def simpleWith (d : Address) (p g : Amount) (seq ownerPage bookPage : Nat) (sponsor : Option Nat)
    (passive sell : Bool) : Record :=
  let row : OfferCancel.Row := ⟨number (42,seq),42,seq,ownerPage,
      ⟨d p.asset g.asset none one,bookPage⟩,none,false,none,sponsor⟩
  ⟨103+seq,4+seq,⟨row,p,g,one,none,passive,sell⟩⟩

def simple := simpleWith directory

theorem simple_valid {p g : Amount} {seq i j : Nat} {s : Option Nat} {a b : Bool}
    (hp : OfferAmount.Valid p) (hg : OfferAmount.Valid g) (hs : 103+seq < 256^4)
    (hi : i < 256^8) (hj : j < 256^8) (sp : s.getD 0 < 256^20) :
    Valid (simple p g seq i j s a b) := by
  have less : seq < 256^4 := by omega
  have id : 4+seq < 256^32 := by omega
  have book := OfferBookKey.bounded p.asset g.asset none one
  have read := (OfferBookKey.quality (p := p.asset) (g := g.asset) (x := none)
    (q := one) (by decide)).2.1
  refine ⟨⟨hs,id,less,?_,⟨hj,book⟩,hi,?_,?_,sp,?_⟩,hp,hg,rfl,read.symm⟩
  · exact (by decide : 0 < 256^4)
  · exact (by decide : 0 < 256^32)
  · exact (by decide : 42 < 256^20)
  · simp [simple,simpleWith,OfferAdditional.Valid]

def forwardWith (d : Address) := simpleWith d usd alpha 13 0 0 none false false
def reverseWith (d : Address) := simpleWith d alpha usd 14 2 9 (some 7) true true
def bothWith (d : Address) := simpleWith d {alpha with mantissa := 2^63 - 1} beta 15 (2^64-1) (2^64-1) none false true
def forward := forwardWith directory
def reverse := reverseWith directory
def both := bothWith directory
def records := [member,forward,reverse,both]

theorem valid : ∀ r ∈ records, Valid r := by
  simp only [records,List.forall_mem_cons,List.forall_mem_nil,and_true]
  refine ⟨memberValid,?_,?_,?_,by simp⟩ <;> apply simple_valid <;> decide

theorem read : ∀ r ∈ records, decode (encode r) = some r :=
  fun r h => OfferRecord.decode_encode (valid r h)

def blob (b : SHAMap.Blob) : Bytes := b.map Fin.val
def keyBytes (d : SHAMap.Digest) : Bytes := blob (List.ofFn d)

def pageBytes (root i : Nat) : List Bytes :=
  (if i = 0 then [] else [blob (OfferIndex.pageInput root i)]) ++ [putBE 32 (page root i)]

def bookBytes (p g : Asset) (domain : Option Nat) (b : OfferCancel.Book) : List Bytes :=
  let src := OfferBookKey.input p g domain
  [blob src,keyBytes (SHAHalf.hash src),putBE 32 (OfferBookKey.high p g domain * 2^64),
    putBE 32 b.directory] ++ pageBytes b.directory b.page

def buffers (r : Record) : List Bytes :=
  let row := r.order.row
  let p := r.order.pays.asset
  let g := r.order.gets.asset
  [encode r,blob (OfferIndex.input (row.account,row.sequence)),putBE 32 row.index,
    blob (OfferIndex.ownerInput row.account),putBE 32 (owner row.account)] ++
    pageBytes (owner row.account) row.ownerPage ++ bookBytes p g row.domain row.book ++
    (row.additional.getD []).flatMap (bookBytes p g none)

def vectors : List Bytes := [blob docInput,putBE 32 CredScenario.doc] ++ records.flatMap buffers

/- Avoid recomputing the directory hash on every read through two
   nested key projections in the interpreter. -/
def direct (p g : Asset) (domain : Option Nat) (q : Nat) :=
  OfferBookKey.high p g domain * 2^64 + q % 2^64

theorem direct_eq : direct = directory := by
  funext p g d q
  exact (OfferBookKey.value p g d q).symm

def memberWith (d : Address) : Record :=
  let p := OfferExample.pays.asset
  let g := OfferExample.gets.asset
  let a := d p g (some CredScenario.doc) OfferDemo.quality
  let b := d p g none OfferDemo.quality
  let row : OfferCancel.Row := ⟨number (42,12),42,12,0,⟨a,0⟩,
    some [⟨b,0⟩],true,some CredScenario.doc,none⟩
  ⟨103,4,⟨row,OfferExample.pays,OfferExample.gets,OfferDemo.quality,some 1200,false,false⟩⟩

theorem member_eq : memberWith directory = member := rfl

def fastRecords := [memberWith direct,forwardWith direct,reverseWith direct,bothWith direct]
def exportBytes := [blob docInput,putBE 32 CredScenario.doc] ++ fastRecords.flatMap buffers

theorem records_eq : fastRecords = records := by
  rw [fastRecords,direct_eq,member_eq]
  rfl

theorem export_eq : exportBytes = vectors := by
  rw [exportBytes,records_eq]
  rfl

end XRPL.OfferVectors
