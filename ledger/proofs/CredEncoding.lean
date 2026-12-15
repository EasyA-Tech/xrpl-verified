import CredCleanup
import CredKey
import CredDomainRecord

/-! Type and URI lengths come from admission and row preservation.
    Word widths and the byte alphabet are explicit input assumptions. -/
namespace XRPL.CredEncoding
open CredActions
open CredCleanup (post Route)
open CredRecord (Record Valid)

def FitsInput (x : Packet) (f : Facts) :=
  x.account < 256^20 ∧ (∀ b ∈ x.kind, b < 256) ∧
  f.issuerPage.getD 0 < 256^8 ∧ f.subjectPage.getD 0 < 256^8 ∧
  f.sponsor.getD 0 < 256^20 ∧
  ∀ subject uri expiry, x.action = .create subject uri expiry →
    subject < 256^20 ∧ (∀ b ∈ uri.getD [], b < 256) ∧ expiry.getD 0 < 256^4

def Fits (old : Option Row) := ∀ r, old = some r → Valid ⟨0,0,r⟩

variable {x : Packet} {f again : Facts} {old : Option Row} {route : Route} {out : Result}
  {r : Record}

theorem fresh_fit (v : FitsInput x f) {subject uri expiry page}
    (op : x.action = .create subject uri expiry) (pass : flight x = 0)
    (pg : f.issuerPage = some page) : Valid ⟨0,0,fresh x subject uri expiry f page⟩ := by
  obtain ⟨a,k,p,q,sp,info⟩ := v
  obtain ⟨s,u,e⟩ := info subject uri expiry op
  obtain ⟨_,sz,typ⟩ := (create_flight op).mp pass
  obtain ⟨lo,hi⟩ := CredCases.sized_iff.mp typ
  rw [pg] at p
  refine ⟨show 0 < 256^4 by decide,e,p,?_,show 0 < 256^32 by decide,?_,⟨lo,hi,k⟩,a,s,sp⟩
  · simp only [fresh]; split
    · decide
    · exact q
  · change CredRecord.UriOK uri
    cases uri with
    | none => decide
    | some data =>
      obtain ⟨i,j⟩ := CredCases.sized_iff.mp (sz data rfl)
      exact ⟨i,j,u⟩

theorem executed_fit (v : FitsInput x f) (base : Fits old) (ok : AtKey (key x) old) :
    Fits (execute x old f).row := by
  by_cases pass : (execute x old f).code = 0
  · cases op : x.action with
    | create s u e =>
      obtain ⟨p,pg,_,eq⟩ := CredCases.created op pass
      rw [eq]
      intro row hit
      cases hit
      exact fresh_fit v op (execute_iff.mp pass).1 pg
    | accept i =>
      obtain ⟨prev,oldEq,_,_,eq⟩ := CredCases.accepted op pass
      rw [eq]
      intro row hit
      cases hit
      obtain ⟨a,b,c,d,e,u,k,g,h,_⟩ := base prev oldEq
      exact ⟨a,b,c,d,e,u,k,g,h,v.2.2.2.2.1⟩
    | delete s i =>
      obtain ⟨_,_,eq⟩ := CredCases.deleted op pass
      rw [eq]
      intro row hit
      contradiction
  · suffices ∀ prior final, Fits prior → Effect (key x) prior final → final.code ≠ 0 →
        Fits final.row from this _ _ base (effect ok) pass
    intro prior final priorOK eff bad
    cases eff with
    | failed => exact priorOK
    | created | transferred => exact (bad rfl).elim
    | removed => intro row hit; contradiction

theorem retained_fit (v : FitsInput x f) (base : Fits old) (ok : AtKey (key x) old)
    (done : post old (execute x old f) again route = .posted out) : Fits out.row := by
  rcases CredCleanup.post_cases done with orig|reset|⟨_,_,removed⟩
  · rw [orig]; exact executed_fit v base ok
  · rw [reset]; exact base
  · rw [removed]; intro row hit; contradiction

theorem retained (v : FitsInput x f) (base : Fits old) (ok : AtKey (key x) old)
    (done : post old (execute x old f) again route = .posted out)
    (hit : out.row = some r.row) (seq : r.previousLedger < 256^4) (tx : r.previousID < 256^32) :
    Valid r ∧ CredKey.decodeFor (key x) (CredKey.payload r) = some r := by
  obtain ⟨_,b,c,d,_,u,k,g,h,i⟩ := retained_fit v base ok done r.row hit
  have good : Valid r := ⟨seq,b,c,d,tx,u,k,g,h,i⟩
  have atKey := (CredCleanup.post_preserves ok done r.row hit).1
  exact ⟨good,CredKey.decodeFor_iff.mpr ⟨good,atKey,rfl⟩⟩

def DomainFits (r : CredDomain.Row) :=
  r.sequence < 256^4 ∧ r.page < 256^8 ∧ r.owner < 256^20 ∧ r.sponsor.getD 0 < 256^20

theorem stored {d : CredDomainRecord.Record} (info : DomainFits d.row)
    (s : CredDomain.Stored d.row) (fl : d.flags < 256^4)
    (seq : d.previousLedger < 256^4) (tx : d.previousID < 256^32) :
    CredDomainRecord.Valid d := by
  obtain ⟨n,p,a,sp⟩ := info
  obtain ⟨⟨ne,count,_⟩,ok⟩ := s
  refine ⟨fl,n,seq,p,tx,a,sp,List.length_pos_iff.mpr ne,count,?_⟩
  intro c mem
  obtain ⟨_,nz,le⟩ := ok c mem
  exact ⟨List.length_pos_iff.mpr nz,le⟩

theorem domain {x : CredDomain.Packet} {prev : Option CredDomain.Row}
    {f : CredDomain.Facts} {d : CredDomainRecord.Record}
    {hash : DomainCredentials.Credential → Nat} {issuer : Nat → Bool}
    (base : ∀ r, prev = some r → DomainFits r)
    (a : x.account < 256^20) (n : CredDomain.seq x f.fixCleanup < 256^4)
    (p : f.page.getD 0 < 256^8)
    (done : (CredDomain.execute hash x issuer prev f).code = 0)
    (hit : (CredDomain.execute hash x issuer prev f).row = some d.row)
    (fl : d.flags < 256^4) (seq : d.previousLedger < 256^4) (tx : d.previousID < 256^32) :
    CredDomainRecord.Valid d ∧
      CredDomainRecord.decode (CredDomainRecord.encode d) = some d := by
  obtain ⟨row,out,_,_,storeOK,_⟩ := CredDomain.installed done
  rw [hit] at out
  rw [← Option.some.inj out] at storeOK
  have widths : DomainFits d.row := by
    by_cases new : x.domain = none
    · obtain ⟨page,pg,eq⟩ := CredDomain.created done new
      rw [pg] at p
      rw [eq] at hit
      rw [← Option.some.inj hit]
      exact ⟨n,p,a,show 0 < 256^20 by decide⟩
    · obtain ⟨prior,existsPrev,_,eq⟩ := CredDomain.updated done new
      rw [eq] at hit
      rw [← Option.some.inj hit]
      exact base prior existsPrev
  have good := stored widths storeOK fl seq tx
  exact ⟨good,CredDomainRecord.decode_encode good⟩

end XRPL.CredEncoding
