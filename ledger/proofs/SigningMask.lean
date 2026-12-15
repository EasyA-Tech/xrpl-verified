import Catalog
-- Generated from sfields.macro by tools/catalog.py.
namespace XRPL.SigningMask
def excluded : List Nat := [458756, 458758, 458770, 917541, 917542, 983043, 983071]

theorem profile : excluded = [458756,458758,458770,917541,917542,983043,983071] ∧
    excluded.length = 7 ∧ excluded.all Catalog.encodable = true := by decide

end XRPL.SigningMask
