import OfferCancelState

/-! Synthetic examples. The page projection stores references containing
    a single offer index. Replicated requests still call dirRemove twice. -/
namespace XRPL.OfferCancelSample
open OfferCancel
open OfferDetach (Remove trial result commit)

def hybrid : Row :=
  {index := 71,account := 11,sequence := 40,ownerPage := 2,book := ⟨7,0⟩,
   additional := some [⟨9,3⟩],hybrid := true,domain := some 8,sponsor := some 20}

def duplicate : Row := {hybrid with additional := some [hybrid.book]}

def req : Packet := ⟨11,40⟩

def take : Remove (List Ref) := fun pages p index =>
  if index = 71 ∧ p ∈ pages then (pages.erase p,true) else (pages,false)

theorem checked :
    (execute req (some 41) true none []).code = 0 ∧
    (execute req (some 40) true (some hybrid) []).code = -283 ∧
    (execute req none true none []).code = -96 ∧
    (execute req (some 41) false none []).code = -192 ∧
    (execute ⟨11,0⟩ none false none []).code = -283 := by decide

theorem all_removed :
    (trial take (refs hybrid) hybrid).bits = [true,true,true] ∧
    (result take (refs hybrid) hybrid).code = 0 ∧
    (result take (refs hybrid) hybrid).row = none ∧
    (result take (refs hybrid) hybrid).delta = -1 ∧
    (trial take (refs hybrid) hybrid).staged = [] := by decide

theorem additional_missing :
    (trial take (refs hybrid) duplicate).bits = [true,true,false] ∧
    (result take (refs hybrid) duplicate).code = -195 ∧
    (result take (refs hybrid) duplicate).attempts = [.owner 11 2,.book 7 0,.book 7 0] ∧
    (result take (refs hybrid) duplicate).row = some duplicate ∧
    (result take (refs hybrid) duplicate).delta = 0 ∧
    (trial take (refs hybrid) duplicate).staged = [.book 9 3] ∧
    commit false (refs hybrid) (trial take (refs hybrid) duplicate) = refs hybrid := by decide

theorem owner_first :
    (result take [.book 7 0,.book 9 3] hybrid).attempts = [.owner 11 2] ∧
    (result take [.owner 11 2,.book 9 3] hybrid).attempts = [.owner 11 2,.book 7 0] := by decide

end XRPL.OfferCancelSample
