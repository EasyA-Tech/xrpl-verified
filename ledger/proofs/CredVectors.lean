import CredKey
import CredDomainRecord

/-! Synthetic before and after payloads and keylet preimages. -/
namespace XRPL.CredVectors

def subject : Nat := 0x0102030405060708090a0b0c0d0e0f1011121314
def issuer : Nat := 0x4242424242424242424242424242424242424242
def sponsor : Nat := 0x3535353535353535353535353535353535353535

def issued : CredRecord.Record :=
  ⟨90210,0x0123456789abcdef,
   ⟨subject,issuer,[0x43,0xff,0],some [0x61,0x62,0x63],some 1700000000,false,
    7,some (2^64-1),none⟩⟩
def accepted : CredRecord.Record :=
  ⟨90211,0x123456,{ issued.row with accepted := true, sponsor := some sponsor }⟩
def own : CredRecord.Record :=
  ⟨90212,0x123457,⟨issuer,issuer,[1],none,none,true,0,none,none⟩⟩

def first : DomainCredentials.Credential := (CredArray.pack subject,[1])
def second : DomainCredentials.Credential := (CredArray.pack issuer,[0x43,0xff,0])
def packet : CredDomain.Packet := ⟨subject,0,some 759,none,[second,first]⟩
def domain : CredDomainRecord.Record :=
  ⟨0,90213,0x123458,⟨subject,759,[first,second],9,none⟩⟩
def revised : CredDomainRecord.Record :=
  ⟨0,90214,0x123459,⟨subject,759,[second],9,some sponsor⟩⟩

def preimages := [
  CredKey.input issued.row.key,
  (CredDomainKeys.input packet true).map Fin.val,
  (CredDomainKeys.credentialInput second).map Fin.val]

def vectors := [
  CredRecord.encode issued, CredRecord.encode accepted, CredRecord.encode own,
  CredDomainRecord.encode domain, CredDomainRecord.encode revised] ++ preimages

theorem issued_roundtrip : CredRecord.decode (CredRecord.encode issued) = some issued :=
  CredRecord.decode_encode (by decide)

theorem accepted_roundtrip :
    CredKey.decodeFor issued.row.key (CredKey.payload accepted) = some accepted :=
  CredKey.decodeFor_iff.mpr ⟨by decide,rfl,rfl⟩

theorem own_roundtrip : CredRecord.decode (CredRecord.encode own) = some own :=
  CredRecord.decode_encode (by decide)

theorem domain_roundtrip :
    CredDomainRecord.decode (CredDomainRecord.encode domain) = some domain :=
  CredDomainRecord.decode_encode (by decide)

theorem revised_roundtrip :
    CredDomainRecord.decode (CredDomainRecord.encode revised) = some revised :=
  CredDomainRecord.decode_encode (by decide)

theorem issuance :
    (CredActions.execute ⟨issuer,issued.row.kind,.create subject issued.row.uri issued.row.expiry⟩
      none { close := 1700000000, issuerPage := some 7, subjectPage := some (2^64-1) }).row =
        some issued.row := by decide

theorem acceptance :
    (CredActions.execute ⟨subject,issued.row.kind,.accept issuer⟩
      (some issued.row) { close := 1700000000, sponsor := some sponsor }).row =
        some accepted.row := by decide

theorem installed :
    CredDomain.apply packet none ⟨true,true,10,10,some 9,true⟩ =
      ⟨0,some domain.row,1⟩ := by
  have order : DomainCredentials.makeSorted packet.accepted = [first,second] := by
    rw [DomainCredentials.sorting,if_pos (by decide)]
    exact DomainCredentials.canonical (by decide) (List.Perm.swap second first [])
  simp only [CredDomain.apply,CredDomain.fresh,order]
  rfl

end XRPL.CredVectors
