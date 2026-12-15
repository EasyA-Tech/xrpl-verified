import Catalog

/-! Six MPT privileges from the release TxSettings table. -/
namespace XRPL.PrivilegeMasks
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def masks : List (Nat × BitVec 16) :=
  [(0,0x2001), (1,0x0000), (2,0x0000), (3,0x0000), (4,0x0000), (5,0x0000),
   (7,0x2000), (8,0x0000), (10,0x0000), (12,0x0000), (13,0x0000), (14,0x0000),
   (15,0x0000), (16,0x0000), (17,0x2000), (18,0x0000), (19,0x0000), (20,0x0000),
   (21,0x0004), (25,0x0020), (26,0x0020), (27,0x0000), (28,0x0000), (29,0x0000),
   (30,0x0000), (31,0x0218), (35,0x2002), (36,0x0000), (37,0x0208), (38,0x0000),
   (39,0x0000), (40,0x0404), (41,0x0000), (42,0x0000), (43,0x0000), (44,0x0000),
   (45,0x0001), (46,0x0001), (47,0x0000), (48,0x0000), (49,0x0000), (50,0x0000),
   (51,0x0000), (52,0x0000), (53,0x0000), (54,0x0040), (55,0x0080), (56,0x0000),
   (57,0x0100), (58,0x0000), (59,0x0000), (60,0x0000), (61,0x0000), (62,0x0000),
   (63,0x0000), (64,0x0000), (65,0x0842), (66,0x0800), (67,0x0884), (68,0x0a00),
   (69,0x0e00), (70,0x0c00), (71,0x0000), (74,0x0202), (75,0x0204), (76,0x0000),
   (77,0x0200), (78,0x0000), (80,0x0a00), (81,0x0000), (82,0x1000), (84,0x0a00),
   (85,0x0000), (86,0x0000), (87,0x0000), (88,0x0000), (89,0x0000), (90,0x0000),
   (91,0x0000), (92,0x0000), (93,0x0000), (94,0x0000), (95,0x0000), (100,0x0000),
   (101,0x0000), (102,0x0000)]

theorem matches_catalog : masks.map Prod.fst = Catalog.transactions := by decide

theorem unique : (masks.map Prod.fst).Nodup := by
  rw [matches_catalog]; exact Catalog.transactions_unique

def has (tx : Nat) (p : BitVec 16) :=
  masks.any (fun row => row.1 == tx && row.2 &&& p != 0)

def permitted (p : BitVec 16) :=
  (masks.filter fun row => row.2 &&& p != 0).map Prod.fst

theorem has_iff {tx : Nat} {p : BitVec 16} : has tx p = true ↔ tx ∈ permitted p := by
  simp [has,permitted,and_assoc,and_left_comm,and_comm]

theorem deprecated {tx : Nat} (absent : tx ∉ Catalog.transactions) (p : BitVec 16) :
    has tx p = false := by
  rw [Bool.eq_false_iff,Ne,has_iff]
  intro h
  obtain ⟨v,hit,rfl⟩ := List.mem_map.mp h
  apply absent
  rw [← matches_catalog]
  exact List.mem_map_of_mem (List.mem_filter.mp hit).1

abbrev create : BitVec 16 := 0x0040
abbrev destroy : BitVec 16 := 0x0080
abbrev must : BitVec 16 := 0x0100
abbrev may : BitVec 16 := 0x0200
abbrev erase : BitVec 16 := 0x0400
abbrev autoCreate : BitVec 16 := 0x2000

theorem issuance : permitted create = [54,65] ∧ permitted destroy = [55,67] := by decide

theorem authorization : permitted must = [57] ∧
    permitted may = [31,37,68,69,74,75,77,80,84] ∧
    permitted (must ||| may) = [31,37,57,68,69,74,75,77,80,84] := by decide

theorem others : permitted erase = [40,69,70] ∧ permitted autoCreate = [0,7,17,35] := by
  decide

theorem either (tx : Nat) : has tx (must ||| may) = (has tx must || has tx may) := by
  apply Bool.eq_iff_iff.mpr
  simp only [has_iff,Bool.or_eq_true,authorization.1,authorization.2.1,authorization.2.2]
  simp [or_assoc,or_comm,or_left_comm]

theorem overlap (tx : Nat) : (has tx erase && has tx (must ||| may)) = true ↔ tx = 69 := by
  simp only [Bool.and_eq_true,has_iff,others.1,authorization.2.2]
  simp; omega

end XRPL.PrivilegeMasks
