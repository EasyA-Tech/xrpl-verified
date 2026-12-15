import DirectoryRecord

/-! Exact lengths and a template-wide upper bound counting every optional
    field independently, even mutually exclusive asset representations. -/
namespace XRPL.DirectoryLength
open DirectoryRecord (Record Valid first second third start middle finish)
open DirectorySlots (Tag Cell format pack)

def space (t : Tag) := t.1.length + t.2
def reserved (ts : List Tag) := (ts.map space).sum
def used (c : Cell) := if c.2.isSome then space c.1 else 0
def amount (xs : List Cell) := (xs.map used).sum

theorem length (xs : List Cell) : (pack xs).length = amount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack,List.length_append,CredRecord.maybe_length,ih]
    simp only [amount,used,space,List.map_cons,List.sum_cons]

theorem bound (xs : List Cell) : amount xs ≤ reserved (format xs) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    change used x + amount xs ≤ space x.1 + reserved (format xs)
    exact Nat.add_le_add (by unfold used; split <;> omega) ih

theorem optional :
    reserved start = 65 ∧ reserved middle = 200 ∧ reserved finish = 52 := by decide

theorem exact_length {r : Record} (h : Valid r) :
    (DirectoryRecord.encode r).length = 41 + amount (first r) + amount (second r) +
      amount (third r) + 32 * r.indexes.length + (if r.indexes.length ≤ 6 then 3 else 4) := by
  simp only [DirectoryRecord.encode,OracleWire.word,List.length_append,List.length_cons,
    List.length_nil,NativeWire.putBE_length,length,DirectoryIndexes.size h.2.2.1]
  omega

theorem bounds {r : Record} (h : Valid r) :
    44 ≤ (DirectoryRecord.encode r).length ∧ (DirectoryRecord.encode r).length ≤ 1386 := by
  have a : amount (first r) ≤ reserved start := bound _
  have b : amount (second r) ≤ reserved middle := bound _
  have c : amount (third r) ≤ reserved finish := bound _
  have limit := h.2.2.1.1
  obtain ⟨i,j,k⟩ := optional
  rw [exact_length h]
  split <;> omega

theorem zero_cost {r s : Record} (a : Valid r) (b : Valid s)
    (before : r.next = none) (after : s = {r with next := some 0}) :
    DirectoryRecord.page s = DirectoryRecord.page r ∧
    (DirectoryRecord.encode s).length = (DirectoryRecord.encode r).length + 9 := by
  rw [exact_length a,exact_length b,after]
  constructor
  · simp only [DirectoryRecord.page,before]
    rfl
  · simp only [amount,first,second,third,List.map_cons,List.sum_cons,used,space,
      before,Option.isSome_none,Option.isSome_some,if_true,Bool.false_eq_true,if_false,
      List.length_cons,List.length_nil]
    omega

end XRPL.DirectoryLength
