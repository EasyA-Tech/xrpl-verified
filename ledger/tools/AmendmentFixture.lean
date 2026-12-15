import AmendmentTable
import SHAHalf
open XRPL XRPL.AmendmentTable

def agrees (a : Entry) : Bool :=
  let raw : SHAMap.Blob :=
    a.name.toList.map (fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩)
  ((SHAHalf.full raw).take 32).foldl (fun n b => n * 256 + b.val) 0 == a.id

#guard entries.all agrees
