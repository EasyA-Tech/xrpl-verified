import StreamSelection
import OfferDomain
import OfferCancel

/-! Domain ownership, hybrid offer shape and credential checks in a stream. -/
namespace XRPL.StreamDomain
open Stream
open StreamFilter (Eligible)
open Activation (Rules enabled Active enabled_iff)
open AmendmentTable (fixCleanup3_1_3 fixCleanup3_2_0 fixCleanup3_3_0 fixCleanup3_4_0)
open CredAccess (State access view)
open OfferCancel (Row)
variable {r : Rules} {b : Book} {e : Entry} {q id now : Nat} {s : State} {row : Row}
  {old : Option Row}

def shape (r : Rules) (row : Row) :=
  !row.hybrid || row.additional.any fun books =>
    !enabled r fixCleanup3_1_3.id || books.length == 1

def member (r : Rules) (s : State) (now id : Nat) (old : Option Row) :=
  old.any fun row => row.domain == some id && shape r row &&
    DomainAdmission.legacy (view s now id) row.account (enabled r fixCleanup3_2_0.id) (id == 0)

def Shape (r : Rules) (row : Row) :=
  row.hybrid = true → ∃ books, row.additional = some books ∧
    (Active r fixCleanup3_1_3.id → books.length = 1)

theorem shape_iff : shape r row = true ↔ Shape r row := by
  cases h : row.hybrid <;> cases e : row.additional <;>
    cases g : enabled r fixCleanup3_1_3.id <;>
    simp [shape,Shape,h,e,← enabled_iff,g]

theorem member_iff : member r s now id old = true ↔
    ∃ row, old = some row ∧ row.domain = some id ∧ Shape r row ∧
      (Active r fixCleanup3_2_0.id → id ≠ 0) ∧ access s now id row.account = 0 := by
  cases old <;> simp [member,shape_iff,DomainAdmission.old_member,access,
    DomainAdmission.exact_member,enabled_iff,and_assoc]

theorem aligned (active : Active r fixCleanup3_4_0.id) (dom : b.domain = some id) :
    mismatch r b e = false ↔ e.domain = some id := by
  simp [mismatch,dom,enabled_iff.mpr active]

theorem needed (dom : b.domain = some id) (offer : e.domain = some id) :
    requireMember r b e = true := by simp [requireMember,dom,offer]

theorem open_book (active : Active r fixCleanup3_3_0.id) (none : b.domain = Option.none) :
    requireMember r b e = false := by simp [requireMember,none,enabled_iff.mpr active]

theorem open_same (active : Active r fixCleanup3_3_0.id) (none : b.domain = Option.none)
    (bit : Bool) :
    classify r b q {e with member := bit} = classify r b q e := by
  have off := open_book (r := r) (e := e) active none
  have off' := open_book (r := r) (e := {e with member := bit}) active none
  simp only [classify,off,off',Bool.false_and]
  rfl

theorem checked (ok : Eligible r b q e) (active : Active r fixCleanup3_4_0.id)
    (dom : b.domain = some id) : e.domain = some id ∧ e.member = true := by
  obtain ⟨same,access⟩ := ok.1.2.1
  have offer := (aligned active dom).mp same
  exact ⟨offer,access (needed dom offer)⟩

theorem qualifies (ok : Eligible r b q e) (active : Active r fixCleanup3_4_0.id)
    (dom : b.domain = some id) (same : e.owner = row.account)
    (obs : e.member = member r s now id (some row)) :
    row.domain = some id ∧ Shape r row ∧ (Active r fixCleanup3_2_0.id → id ≠ 0) ∧
      access s now id e.owner = 0 := by
  have yes : member r s now id (some row) = true := obs.symm.trans (checked ok active dom).2
  obtain ⟨_,eq,rest⟩ := member_iff.mp yes
  obtain rfl := Option.some.inj eq
  rw [same];exact rest

theorem admitted (ok : Eligible r b q e) (active : Active r fixCleanup3_4_0.id)
    (dom : b.domain = some id) (same : e.owner = row.account)
    (obs : e.member = member r s now id (some row))
    (supported : CredAccess.Supported s) (bounded : now < 2^32)
    {d : CredDomain.Row} (found : s.domains.rows id = some d) :
    CredDomainPolicy.Allowed s.credentials.rows now e.owner d.owner d.accepted :=
  (CredAccess.member supported bounded found).mp (qualifies ok active dom same obs).2.2.2

theorem selected (active : Active r fixCleanup3_4_0.id) (dom : b.domain = some id)
    {n limit : Nat} {xs : List Tip} {t : Tip}
    (chosen : (run r b n limit xs).tip = some t) :
    ∃ e, t.entry = some e ∧ e.domain = some id ∧ e.member = true := by
  obtain ⟨_,_,_,_,_,_,_,accepted⟩ := StreamSelection.selected.mp chosen
  obtain ⟨e,hit,good,_⟩ := StreamFilter.judged.mp accepted
  exact ⟨e,hit,checked good active dom⟩

end XRPL.StreamDomain
