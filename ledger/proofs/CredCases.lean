import CredActions

/-! Complete per-stage decisions and success criteria. -/
namespace XRPL.CredCases
open CredActions
open CommonStages (ite_eq_iff)

variable {x : Packet} {old : Option Row} {f : Facts} {r : Row} {k : Key}
  {s i a close page : Nat} {uri : Option (List Nat)} {e subject issuer : Option Nat}
  {t : Int}

theorem sized_iff {v : List Nat} {n : Nat} :
    sized v n = true ↔ 0 < v.length ∧ v.length ≤ n := by simp [sized]

theorem flight_result : flight x = t ↔
    match x.action with
    | .create sub u _ =>
      let valid := sub ≠ 0 ∧ (∀ b, u = some b → sized b 256 = true) ∧ sized x.kind 64 = true
      (valid ∧ 0 = t) ∨ (¬valid ∧ -299 = t)
    | .accept iss =>
      (iss = 0 ∧ -268 = t) ∨ (iss ≠ 0 ∧
        ((sized x.kind 64 = false ∧ -299 = t) ∨ (sized x.kind 64 = true ∧ 0 = t)))
    | .delete sub iss =>
      ((sub = none ∧ iss = none) ∧ -299 = t) ∨
      ((sub ≠ none ∨ iss ≠ none) ∧
        (((sub = some 0 ∨ iss = some 0) ∧ -268 = t) ∨
        (sub ≠ some 0 ∧ iss ≠ some 0 ∧
         ((sized x.kind 64 = false ∧ -299 = t) ∨ (sized x.kind 64 = true ∧ 0 = t))))) := by
  cases op : x.action with
  | create sub u exp =>
    have range : flight x = 0 ∨ flight x = -299 := by
      simp only [flight,op]
      split <;> simp
    simp only [← create_flight op]
    rcases range with h|h <;> simp [h]
  | accept iss => simp [flight,op,ite_eq_iff]
  | delete sub iss => cases sub <;> cases iss <;> simp [flight,op,ite_eq_iff,and_assoc]

theorem claim_result : claim x old f = t ↔
    match x.action with
    | .create .. =>
      (f.subjectExists = false ∧ 138 = t) ∨
      (f.subjectExists = true ∧ ((old ≠ none ∧ 149 = t) ∨
        (old = none ∧ ((f.fix33 = true ∧ f.pseudo = true ∧ 196 = t) ∨
          ((f.fix33 = true → f.pseudo = false) ∧ 0 = t)))))
    | .accept _ =>
      (f.issuerExists = false ∧ 133 = t) ∨
      (f.issuerExists = true ∧ ((old = none ∧ 140 = t) ∨
        ∃ row, old = some row ∧
          ((row.accepted = true ∧ 149 = t) ∨ (row.accepted = false ∧ 0 = t))))
    | .delete .. => (old = none ∧ 140 = t) ∨ (old ≠ none ∧ 0 = t) := by
  cases op : x.action <;> cases old <;> simp [claim,op,ite_eq_iff,and_assoc]

theorem erase_result : eraseCode r f = t ↔
    (f.issuerExists = false ∧ 144 = t) ∨
    (f.issuerExists = true ∧ ((f.removeIssuer = false ∧ -195 = t) ∨
      (f.removeIssuer = true ∧ ((r.subject = r.issuer ∧ 0 = t) ∨
        (r.subject ≠ r.issuer ∧ ((f.subjectExists = false ∧ 144 = t) ∨
          (f.subjectExists = true ∧ ((f.removeSubject = false ∧ -195 = t) ∨
            (f.removeSubject = true ∧ 0 = t))))))))) := by
  simp [eraseCode,ite_eq_iff]

def CanCreate (x : Packet) (s : Nat) (e : Option Nat) (f : Facts) : Prop :=
  expired f.close e = false ∧ f.issuerExists = true ∧
  f.sponsorCode = 0 ∧ f.reserve = 0 ∧ f.issuerPage ≠ none ∧ (s ≠ x.account → f.subjectPage ≠ none)

def Ready (f : Facts) : Prop :=
  f.subjectExists = true ∧ f.issuerExists = true ∧ f.sponsorCode = 0 ∧ f.reserve = 0

def MayDelete (a s i : Nat) (r : Row) (f : Facts) : Prop :=
  s = a ∨ i = a ∨ expired f.close r.expiry = true

theorem create_iff : (create x s uri e old f).code = 0 ↔ CanCreate x s e f := by
  cases h : f.issuerPage <;> simp [create,h,CanCreate,apply_ite Result.code,stop,ite_eq_iff]

theorem accept_iff : (accept s i old f).code = 0 ↔
    Ready f ∧ ∃ row, old = some row ∧ expired f.close row.expiry = false := by
  cases old <;>
    simp [accept,Ready,erase,stop,apply_ite Result.code,ite_eq_iff,and_assoc]

theorem remove_iff : (remove a s i old f).code = 0 ↔
    ∃ row, old = some row ∧ MayDelete a s i row f ∧ eraseCode row f = 0 := by
  cases old with
  | none => simp [remove,stop]
  | some row =>
    by_cases sa : s = a <;> by_cases ia : i = a <;> by_cases del : eraseCode row f = 0 <;>
      simp [remove,del,erase,MayDelete,sa,ia,apply_ite Result.code,stop,ite_eq_iff]

theorem create_success (op : x.action = .create s uri e) :
    (execute x old f).code = 0 ↔
    s ≠ 0 ∧ (∀ b, uri = some b → sized b 256 = true) ∧ sized x.kind 64 = true ∧
    f.subjectExists = true ∧ old = none ∧ (f.fix33 = true → f.pseudo = false) ∧
    CanCreate x s e f := by
  rw [execute_iff,create_flight op,create_claim op]
  simp only [apply,op,create_iff,and_assoc]

theorem accept_success (op : x.action = .accept i) :
    (execute x old f).code = 0 ↔
    i ≠ 0 ∧ sized x.kind 64 = true ∧ Ready f ∧
      ∃ row, old = some row ∧ row.accepted = false ∧ expired f.close row.expiry = false := by
  rw [execute_iff,accept_flight op,accept_claim op]
  cases old <;> simp [apply,op,accept_iff,Ready,and_assoc]
  simp only [and_assoc,and_comm,and_left_comm]
  exact fun _ _ => and_congr_right (fun _ => ⟨And.right,fun h => ⟨h.1,h⟩⟩)

theorem delete_success (op : x.action = .delete subject issuer) :
    (execute x old f).code = 0 ↔
    flight x = 0 ∧ ∃ row, old = some row ∧
      MayDelete x.account (subject.getD x.account) (issuer.getD x.account) row f ∧
      eraseCode row f = 0 := by
  rw [execute_iff,delete_claim op]
  cases old <;> simp [apply,op,remove_iff]

theorem created (op : x.action = .create s uri e) (h : (execute x old f).code = 0) :
    ∃ p, f.issuerPage = some p ∧ old = none ∧
    execute x old f =
      ⟨0,some (fresh x s uri e f p),none,some (x.account,f.sponsor)⟩ := by
  obtain ⟨_,_,_,_,no,_,live,existsI,sp,res,pg,node⟩ := (create_success op).mp h
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr pg)
  refine ⟨p,hp,no,?_⟩
  rw [executed h]
  by_cases same : s = x.account
  · simp [apply,op,create,live,existsI,sp,res,hp,same]
  simp [apply,op,create,live,existsI,sp,res,hp,same,node same]

theorem accepted (op : x.action = .accept i) (h : (execute x old f).code = 0) :
    ∃ row, old = some row ∧ row.accepted = false ∧ expired f.close row.expiry = false ∧
      execute x old f = ⟨0,some (changed row f),some (i,row.sponsor),some (x.account,f.sponsor)⟩ := by
  obtain ⟨_,_,⟨existsS,existsI,sp,res⟩,row,eq,pend,live⟩ := (accept_success op).mp h
  refine ⟨row,eq,pend,live,?_⟩
  rw [executed h]
  simp [apply,op,accept,eq,existsS,existsI,sp,res,live]

theorem deleted (op : x.action = .delete subject issuer) (h : (execute x old f).code = 0) :
    ∃ row, old = some row ∧
      execute x old f = ⟨0,none,some (unitOwner row),none⟩ := by
  obtain ⟨_,row,eq,allowed,done⟩ := (delete_success op).mp h
  refine ⟨row,eq,?_⟩
  rw [executed h]
  rcases allowed with left|right|late <;> simp_all [apply,remove,erased done]

theorem expired_accept (op : x.action = .accept i)
    (pass : flight x = 0) (ready : Ready f) (pending : r.accepted = false)
    (late : expired f.close r.expiry = true) :
    execute x (some r) f = erase (some r) f 148 := by
  obtain ⟨sok,iok,sp,res⟩ := ready
  simp [execute,pass,claim,op,iok,pending,apply,accept,sok,sp,res,late]

theorem expired_retained (op : x.action = .accept i)
    (pass : flight x = 0) (ready : Ready f) (pending : r.accepted = false)
    (late : expired f.close r.expiry = true) (clean : eraseCode r f = 0) :
    execute x (some r) f = ⟨148,none,some (r.issuer,r.sponsor),none⟩ := by
  rw [expired_accept op pass ready pending late,erased clean]
  simp [unitOwner,owner,pending]

theorem reserve_first (op : x.action = .accept i)
    (pass : flight x = 0) (sub : f.subjectExists = true) (iss : f.issuerExists = true)
    (sp : f.sponsorCode = 0) (low : f.reserve ≠ 0) (pending : r.accepted = false) :
    execute x (some r) f = stop f.reserve (some r) := by
  simp [execute,pass,claim,op,iss,pending,apply,accept,sub,sp,low]

theorem equality (h : e = some close) : expired close e = false := by simp [expired,h]


end XRPL.CredCases
