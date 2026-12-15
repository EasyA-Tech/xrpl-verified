import Std

/- Regenerated from check_fields.py by field_terms.py. -/
namespace XRPL.FieldTerms

def field_delta (old : Bool) (new : Bool) (same : Bool) : BitVec 64 :=
  (if ((old != new) || (old && new && (!same))) then 1#64 else 0#64)

def fixed_entry (deleted : Bool) (missing : Bool) (active : Bool) (v11 : Bool) (v12 : Bool) (kind : BitVec 16) (prior : BitVec 32) (post : BitVec 32) (diff : BitVec 64) : BitVec 64 :=
  (if (missing || deleted || (!active) || (!(((diff &&& 3#64) != 0#64) || ((kind == 136#16) && (((diff &&& 2044#64) != 0#64) || (v12 && ((diff &&& 2048#64) != 0#64)))) || ((kind == 137#16) && (((diff &&& 268431372#64) != 0#64) || (v11 && (((prior &&& 262144#32) != (post &&& 262144#32)) || (((prior &&& 65536#32) != 0#32) && ((post &&& 65536#32) == 0#32)))))) || ((kind == 132#16) && v11 && ((diff &&& 68451041484#64) != 0#64))))) then 1#64 else 0#64)

def amount_scalar (native : Bool) (mpt : Bool) (neg : Bool) (scale : BitVec 32) (value : BitVec 64) : BitVec 64 :=
  (if (((!native) || (!(BitVec.ult 100000000000000000#64 value))) && ((!mpt) || ((!neg) && (scale == 0#32) && (!(BitVec.ult 9223372036854775807#64 value))))) then 1#64 else 0#64)

def amount_node (tag : BitVec 32) (depth : BitVec 32) (native : Bool) (mpt : Bool) (neg : Bool) (scale : BitVec 32) (value : BitVec 64) (children : Bool) : BitVec 64 :=
  (if ((BitVec.slt 10#32 depth) || ((tag == 6#32) && (!(((!native) || (!(BitVec.ult 100000000000000000#64 value))) && ((!mpt) || ((!neg) && (scale == 0#32) && (!(BitVec.ult 9223372036854775807#64 value))))))) || (((tag == 14#32) || (tag == 15#32) || (tag == 10001#32) || (tag == 10002#32)) && children)) then 1#64 else 0#64)

theorem delta (old new same : Bool) :
    field_delta old new same = 1 ↔ old ≠ new ∨ (old = true ∧ new = true ∧ same = false) := by
  cases old <;> cases new <;> cases same <;> decide

end XRPL.FieldTerms
