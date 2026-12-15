import RootEffects
import NFTLayout

/-! Agreement of the unsigned rank used for state events with the
    lexicographic order used for the modified metadata nodes. -/
namespace XRPL.PayOrdering
open SHAMap (Blob Key)
open Finality (number)

theorem increasing {xs ys : Blob} (len : xs.length = ys.length) (h : xs < ys) :
    number xs < number ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have eq := Nat.succ.inj len
      cases h with
      | rel earlier => exact NFTLayout.head_lt eq earlier
      | cons tail =>
        rw [NFTLayout.number_cons,NFTLayout.number_cons,eq]
        exact Nat.add_lt_add_left (ih eq tail) _

theorem ordering (src dst : Key) :
    StateTable.rank src < StateTable.rank dst ↔
      (RootCodec.digestWord src).toList < (RootCodec.digestWord dst).toList := by
  rw [RootCodec.digest_bytes,RootCodec.digest_bytes,StateTable.rank,StateTable.rank]
  constructor
  · intro lt
    have ne := mt (congrArg number) (Nat.ne_of_lt lt)
    exact (RootEffects.lex_compare ne).resolve_right fun bad =>
      Nat.not_lt_of_ge (Nat.le_of_lt lt) (increasing (by simp) bad)
  · exact increasing (by simp)

theorem pair (src dst : Key) (a b : Footprint.Change)
    (ka : a.key = RootCodec.digestWord src) (kb : b.key = RootCodec.digestWord dst) :
    RootEffects.sortedPair a b =
      if StateTable.rank src < StateTable.rank dst then [a,b] else [b,a] := by
  simp only [RootEffects.sortedPair,ka,kb,ordering src dst]

end XRPL.PayOrdering
