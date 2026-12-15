import Std

/- Regenerated from check_guards.py by guard_terms.py. -/
namespace XRPL.GuardTerms

def line_issue (prior : Bool) (fix : Bool) (ml : Bool) (mh : Bool) (u : BitVec 16) : BitVec 64 :=
  (if (!(if (u == 114#16) then ((fix && prior) || (ml || mh)) else prior)) then 1#64 else 0#64)

def line_freeze (prior : Bool) (fix : Bool) (u : BitVec 16) (flags : BitVec 32) : BitVec 64 :=
  (if (!(if (u == 114#16) then ((fix && prior) || ((((flags &&& 33554432#32) != 0#32) && (!((flags &&& 4194304#32) != 0#32))) || (((flags &&& 67108864#32) != 0#32) && (!((flags &&& 8388608#32) != 0#32))))) else prior)) then 1#64 else 0#64)

def offer_check (prior : Bool) (absent : Bool) (t : BitVec 16) (ml : Bool) (mh : Bool) (a : BitVec 64) (b : BitVec 64) (u : BitVec 16) (ml2 : Bool) (mh2 : Bool) (c : BitVec 64) (d : BitVec 64) : BitVec 64 :=
  (if (!(prior || ((!absent) && ((t == 111#16) && ((BitVec.slt a 0#64) || (BitVec.slt b 0#64) || (ml && mh)))) || ((u == 111#16) && ((BitVec.slt c 0#64) || (BitVec.slt d 0#64) || (ml2 && mh2))))) then 1#64 else 0#64)

def escrow_check (prior : Bool) (fix : Bool) (absent : Bool) (t : BitVec 16) (ml : Bool) (mh : Bool) (badOld : Bool) (a : BitVec 64) (u : BitVec 16) (ml2 : Bool) (mh2 : Bool) (badNew : Bool) (has : Bool) (c : BitVec 64) (d : BitVec 64) : BitVec 64 :=
  (if (!(if ((u == 126#16) && has) then ((fix && (prior || ((!absent) && ((t == 117#16) && ((BitVec.sle a 0#64) || (if ml then (BitVec.sle 100000000000000000#64 a) else ((!mh) && badOld))))) || ((u == 117#16) && ((BitVec.sle c 0#64) || (if ml2 then (BitVec.sle 100000000000000000#64 c) else ((!mh2) && badNew)))) || (((u == 126#16) || (u == 127#16)) && ((BitVec.slt c 0#64) || (has && (BitVec.slt d 0#64)))))) || (BitVec.ult c d)) else (prior || ((!absent) && ((t == 117#16) && ((BitVec.sle a 0#64) || (if ml then (BitVec.sle 100000000000000000#64 a) else ((!mh) && badOld))))) || ((u == 117#16) && ((BitVec.sle c 0#64) || (if ml2 then (BitVec.sle 100000000000000000#64 c) else ((!mh2) && badNew)))) || (((u == 126#16) || (u == 127#16)) && ((BitVec.slt c 0#64) || (has && (BitVec.slt d 0#64))))))) then 1#64 else 0#64)

def create_check (n : BitVec 32) (seq : BitVec 32) (flags : BitVec 32) (height : BitVec 32) (ps : Bool) (regular : Bool) (permitted : Bool) (success : Bool) (vault : Bool) (lending : Bool) : BitVec 64 :=
  (if ((n == 0#32) || ((n == 1#32) && success && (regular || permitted) && (if (ps && (vault || lending)) then (permitted && (seq == 0#32) && (flags == 26214400#32)) else (seq == height)))) then 1#64 else 0#64)

def create_count (absent : Bool) (u : BitVec 16) (n : BitVec 32) : BitVec 64 :=
  ((if (absent && (u == 97#16)) then (n + 1#32) else n).zeroExtend 64)

theorem count_width (absent : Bool) (u : BitVec 16) (n : BitVec 32) :
    (create_count absent u n).extractLsb 63 32 = 0 := by
  unfold create_count
  bv_decide

end XRPL.GuardTerms
