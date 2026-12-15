import PoolPostWords

namespace XRPL.PoolRV
abbrev W := BitVec 64
abbrev Reg := Nat → W
abbrev Code := List Nat

def write (r : Reg) (dst : Nat) (v : W) : Reg :=
  fun i => if i = 0 then 0 else if i = dst then v else r i

def start (a b : W) : Reg :=
  fun i => if i = 10 then a else if i = 11 then b else 0

inductive Op where
  | addi (d x : Nat) (imm : W)
  | srli (d x n : Nat)
  | add (d x y : Nat)
  | sub (d x y : Nat)
  | beq (x y offset : Nat)
  | bge (x y offset : Nat)
  | ret
  | invalid
  deriving Repr, DecidableEq

def field (w lo bits : Nat) := w / 2^lo % 2^bits

/-- The executable subset uses word indices and forward, four-byte-aligned branches. -/
def decode (w : Nat) : Op :=
  let d := field w 7 5
  let x := field w 15 5
  let y := field w 20 5
  let f := field w 12 3
  let k := field w 25 7
  let imm := field w 20 12
  let jump := field w 7 1 * 2048 + field w 25 6 * 32 + field w 8 4 * 2
  if w = 0x00008067 then .ret
  else match field w 0 7 with
  | 0x13 => if f = 0 then .addi d x ((BitVec.ofNat 12 imm).signExtend 64)
    else if f = 5 ∧ field w 26 6 = 0 then .srli d x (field w 20 6) else .invalid
  | 0x33 => if f ≠ 0 then .invalid else
    if k = 0 then .add d x y else if k = 32 then .sub d x y else .invalid
  | 0x63 => if field w 31 1 ≠ 0 ∨ jump % 4 ≠ 0 then .invalid else
    if f = 0 then .beq x y (jump/4) else if f = 5 then .bge x y (jump/4) else .invalid
  | _ => .invalid

def run (code : List Op) : Nat → Nat → Reg → Option W
  | 0,_,_ => none
  | n+1,pc,r =>
    match code[pc]?.getD .invalid with
    | .ret => some (r 10)
    | .invalid => none
    | .addi d x i => run code n (pc+1) (write r d (r x + i))
    | .srli d x k => run code n (pc+1) (write r d (r x >>> k))
    | .add d x y => run code n (pc+1) (write r d (r x + r y))
    | .sub d x y => run code n (pc+1) (write r d (r x - r y))
    | .beq x y k => run code n (if r x = r y then pc+k else pc+1) r
    | .bge x y k => run code n (if (r y).toInt ≤ (r x).toInt then pc+k else pc+1) r

def eval (code : Code) (a b : W) := run (code.map decode) 15 0 (start a b)

def addFits : Code := [0xfff00613,0x00165613,0x00b05a63,0x40b60633,0x02a65263,0x00000513,0x00008067,0x00058c63,0x40b60633,0x00160613,0x00c55663,0x00000513,0x00008067,0x00100513,0x00008067]
def addValue : Code := [0xfff00613,0x00165613,0x00b05a63,0x40b60633,0x02a65263,0x00000513,0x00008067,0x00058c63,0x40b60633,0x00160613,0x00c55663,0x00000513,0x00008067,0x00a58533,0x00008067]
def subFits : Code := [0xfff00613,0x00165613,0x00b05c63,0x00b605b3,0x00158593,0x02b55063,0x00000513,0x00008067,0x00058a63,0x00c585b3,0x00a5d663,0x00000513,0x00008067,0x00100513,0x00008067]
def subValue : Code := [0xfff00613,0x00165613,0x00b05c63,0x00b60633,0x00160613,0x02c55063,0x00000513,0x00008067,0x00058a63,0x00c58633,0x00a65663,0x00000513,0x00008067,0x40b50533,0x00008067]

def bound : W := BitVec.ofNat 64 (2^63-1)

end XRPL.PoolRV
