/- Regenerated from check_invariant.py by invariant_terms.py. -/
namespace XRPL.InvariantTerms

def inv_fee (fee : BitVec 64) (auth : BitVec 64) : BitVec 64 :=
  (if ((BitVec.sle 0#64 fee) && (BitVec.slt fee 100000000000000000#64) && (BitVec.sle fee auth)) then 1#64 else 0#64)

def inv_net (prior : BitVec 128) (fee : BitVec 64) : BitVec 64 :=
  (if ((BitVec.sle prior 0#128) && ((-prior) == (fee.signExtend 128))) then 1#64 else 0#64)

def inv_balances (bad : Bool) (absent : Bool) (t : BitVec 16) (x : Bool) (b : BitVec 64) (u : BitVec 16) (y : Bool) (c : BitVec 64) : BitVec 64 :=
  (if ((!bad) && (absent || (t != 97#16) || (x && (BitVec.sle 0#64 b) && (BitVec.sle b 100000000000000000#64))) && ((u != 97#16) || (y && (BitVec.sle 0#64 c) && (BitVec.sle c 100000000000000000#64)))) then 1#64 else 0#64)

def inv_low (prior : BitVec 128) (absent : Bool) (t : BitVec 16) (x : Bool) (v : BitVec 64) (b : BitVec 64) (deleted : Bool) (u : BitVec 16) (y : Bool) (w : BitVec 64) (c : BitVec 64) : BitVec 64 :=
  (((prior - ((if absent then 0#64 else (if (t == 97#16) then b else (if (t == 120#16) then (v - b) else (if (((t == 117#16) || (t == 144#16)) && x) then v else 0#64)))).signExtend 128)) + ((if (deleted && (u != 97#16)) then 0#64 else (if (u == 97#16) then c else (if (u == 120#16) then (w - c) else (if (((u == 117#16) || (u == 144#16)) && y) then w else 0#64)))).signExtend 128)).extractLsb 63 0)

def inv_high (prior : BitVec 128) (absent : Bool) (t : BitVec 16) (x : Bool) (v : BitVec 64) (b : BitVec 64) (deleted : Bool) (u : BitVec 16) (y : Bool) (w : BitVec 64) (c : BitVec 64) : BitVec 64 :=
  (((prior - ((if absent then 0#64 else (if (t == 97#16) then b else (if (t == 120#16) then (v - b) else (if (((t == 117#16) || (t == 144#16)) && x) then v else 0#64)))).signExtend 128)) + ((if (deleted && (u != 97#16)) then 0#64 else (if (u == 97#16) then c else (if (u == 120#16) then (w - c) else (if (((u == 117#16) || (u == 144#16)) && y) then w else 0#64)))).signExtend 128)).extractLsb 127 64)

theorem parts (prior : BitVec 128) (absent : Bool) (t : BitVec 16) (x : Bool)
    (v b : BitVec 64) (deleted : Bool) (u : BitVec 16) (y : Bool) (w c : BitVec 64) :
    inv_high prior absent t x v b deleted u y w c ++
      inv_low prior absent t x v b deleted u y w c =
    ((prior - ((if absent then 0#64 else (if (t == 97#16) then b else (if (t == 120#16) then (v - b) else (if (((t == 117#16) || (t == 144#16)) && x) then v else 0#64)))).signExtend 128)) + ((if (deleted && (u != 97#16)) then 0#64 else (if (u == 97#16) then c else (if (u == 120#16) then (w - c) else (if (((u == 117#16) || (u == 144#16)) && y) then w else 0#64)))).signExtend 128)) := by
  unfold inv_high inv_low BitVec.extractLsb
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

end XRPL.InvariantTerms
