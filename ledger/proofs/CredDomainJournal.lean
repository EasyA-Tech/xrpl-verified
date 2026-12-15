import CredDomainKeys

/-! Permissioned-domain rows supplied to the protocol invariant. The
    post-state edit is assumed to include its terminal fields on deletion. -/
namespace XRPL.CredDomainJournal
open CredDomain
abbrev Edit := InvariantDomain.Row

def written (k : SHAMap.Key) (old : Option Row) (r : Row) : Edit :=
  (k,⟨⟨old.map (fun _ => Accounting.Entry.other),.other,false⟩,
    {oldOther := 130,newOther := 130,sponsor := r.sponsor.isSome}⟩,{credentials := r.accepted})

def deleted (k : SHAMap.Key) (r : Row) : Edit :=
  (k,⟨⟨some .other,.other,true⟩,{oldOther := 130,newOther := 130}⟩,{credentials := r.accepted})

def setLog (k : SHAMap.Key) (old : Option Row) (res : Result) : List Edit :=
  if res.code = 0 then (res.row.map (written k old)).toList else []

def deleteLog (k : SHAMap.Key) (old : Option Row) (res : Result) : List Edit :=
  if res.code = 0 then (old.map (deleted k)).toList else []

variable {x : Packet} {old : Option Row} {f : Facts} {r : Row} {rs : List Edit}
  {issuer : Nat → Bool} {digest : DomainCredentials.Credential → Nat} {account id : Nat}
  {k : SHAMap.Key} {tx : Nat} {rc : Int}

theorem tracked (k : SHAMap.Key) (old : Option Row) (r : Row) :
    InvariantDomain.track (written k old r) = true ∧ InvariantDomain.track (deleted k r) = true :=
  by cases old <;> exact ⟨rfl,rfl⟩

theorem sufficient (current : InvariantDomain.Current tx rc (InvariantDomain.affected rs))
    (rules : Activation.Rules) : InvariantDomain.check rules tx rc rs = true := by
  apply InvariantDomain.check_iff.mpr
  split
  · exact current
  exact InvariantDomain.current_legacy current

theorem set_valid (rules : Activation.Rules)
    (edits : InvariantDomain.affected rs = setLog k old (execute digest x issuer old f)) :
    InvariantDomain.check rules 62 (execute digest x issuer old f).code rs = true := by
  apply sufficient
  rw [edits]
  by_cases success : (execute digest x issuer old f).code = 0
  · obtain ⟨row,stored,_,_,ok,_⟩ := installed success
    simp only [setLog,success,stored,if_true,InvariantDomain.Current,InvariantDomain.setType,
      ne_eq,not_true_eq_false,if_false]
    exact ⟨written k old row,rfl,rfl,ok.1⟩
  simp [InvariantDomain.Current,setLog,success]

theorem delete_valid (rules : Activation.Rules)
    (edits : InvariantDomain.affected rs = deleteLog k old (remove id account old f)) :
    InvariantDomain.check rules 63 (remove id account old f).code rs = true := by
  apply sufficient
  rw [edits]
  by_cases success : (remove id account old f).code = 0
  · obtain ⟨_,⟨row,h,_⟩,_⟩ := remove_iff.mp success
    rw [success,removed success,h]
    exact ⟨deleted k row,rfl,rfl⟩
  simp [InvariantDomain.Current,deleteLog,success]

theorem creation_key (rules : Activation.Rules) (h : SHAMap.Hash)
    (enabled : f.fixCleanup = InvariantDomain.fixed rules) (new : x.domain = none)
    (pass : (execute digest x issuer old f).code = 0) :
    ∃ r, (execute digest x issuer old f).row = some r ∧ r.owner = x.account ∧
      r.sequence = seq x (InvariantDomain.fixed rules) ∧
      CredDomainKeys.resolve h x f.fixCleanup =
        CredDomainKeys.unsigned (InvariantDomain.key h (CredDomainKeys.ownerBytes r.owner)
          (BitVec.ofNat 32 r.sequence)) := by
  obtain ⟨page,_,effect⟩ := created pass new
  rw [effect]
  exact ⟨fresh x f page,rfl,rfl,by rw [←enabled]; rfl,CredDomainKeys.computed new⟩

theorem written_check (rules : Activation.Rules) (k : SHAMap.Key)
    (pass : (execute digest x issuer old f).code = 0) :
    InvariantDomain.check rules 62 0 (setLog k old (execute digest x issuer old f)) = true := by
  suffices kept : InvariantDomain.affected (setLog k old (execute digest x issuer old f)) =
      setLog k old (execute digest x issuer old f) by
    exact pass ▸ set_valid rules kept
  obtain ⟨row,h,_⟩ := installed pass
  simp [setLog,pass,h,InvariantDomain.affected,(tracked k old row).1]

theorem deleted_check (rules : Activation.Rules) (k : SHAMap.Key)
    (pass : (remove id account old f).code = 0) :
    InvariantDomain.check rules 63 0 (deleteLog k old (remove id account old f)) = true := by
  suffices kept : InvariantDomain.affected (deleteLog k old (remove id account old f)) =
      deleteLog k old (remove id account old f) by
    exact pass ▸ delete_valid rules kept
  obtain ⟨_,⟨row,h,_⟩,_⟩ := remove_iff.mp pass
  rw [deleteLog,pass,h]
  exact rfl

end XRPL.CredDomainJournal
