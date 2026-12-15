import SHAMap
import NativeWire

/-! Executable SHA-512 and the XRP Ledger first-32-byte projection.
    Octet strings only. See SHAHalf.md for the specification and limits. -/
namespace XRPL.SHAHalf
open SHAMap NativeWire

/-- Fixed-width big-endian output. Values above the width are truncated. -/
def octets (n x : Nat) : Blob :=
  (putBE n x).map (fun b => ⟨b % 256, Nat.mod_lt _ (by decide)⟩)

theorem octets_length (n x : Nat) : (octets n x).length = n := by
  simp [octets]

theorem octets_values (n x : Nat) : (octets n x).map Fin.val = putBE n x := by
  unfold octets
  rw [List.map_map]
  refine Eq.trans (b := List.map id (putBE n x)) ?_ ?_
  · apply List.map_congr_left
    intro b hb
    exact Nat.mod_eq_of_lt (putBE_bytes n x b hb)
  · simp

theorem octets_decode (n x : Nat) (h : x < 256^n) :
    getBE n ((octets n x).map Fin.val) = some (x,[]) := by
  rw [octets_values]
  simpa using getBE_roundtrip n x h []

def blockCount (n : Nat) := (n + 16) / 128 + 1

def zeroCount (n : Nat) := (n + 16) / 128 * 128 + 111 - n

def pad (m : Blob) : Blob :=
  (m ++ [0x80] ++ List.replicate (zeroCount m.length) 0) ++ octets 16 (8*m.length)

theorem zeroCount_small (n : Nat) : zeroCount n < 128 := by
  unfold zeroCount
  omega

theorem pad_length (m : Blob) : (pad m).length = 128 * blockCount m.length := by
  simp only [pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate,octets_length,blockCount,zeroCount]
  omega

theorem pad_boundary (n : Nat) :
    blockCount n = n / 128 + (if n % 128 ≤ 111 then 1 else 2) := by
  unfold blockCount
  split <;> omega

theorem pad_minimal (m : Blob) (k : Nat) (enough : m.length + 17 ≤ 128*k) :
    (pad m).length ≤ 128*k := by
  rw [pad_length,blockCount]
  omega

theorem pad_head (m : Blob) : (pad m).take m.length = m := by
  unfold pad
  rw [List.append_assoc,List.append_assoc,List.take_left]

theorem pad_suffix (m : Blob) :
    (pad m).drop ((pad m).length - 16) = octets 16 (8*m.length) := by
  unfold pad
  rw [List.length_append,octets_length,Nat.add_sub_cancel,List.drop_left]

theorem pad_length_word (m : Blob) (h : 8*m.length < 2^128) :
    getBE 16 (((pad m).drop ((pad m).length - 16)).map Fin.val) = some (8*m.length,[]) := by
  rw [pad_suffix]
  exact octets_decode _ _ h

theorem pad_injective {m n : Blob} (hm : 8*m.length < 2^128) (hn : 8*n.length < 2^128)
    (same : pad m = pad n) : m = n := by
  have a := pad_length_word m hm
  rw [same,pad_length_word n hn] at a
  have len : m.length = n.length := by simp at a; omega
  rw [← pad_head m, same, len, pad_head]

/-- Exact finite splitting into 1024-bit blocks, before compression. -/
def splitBlocks : Nat → Blob → List Blob
  | 0, _ => []
  | n+1, m => m.take 128 :: splitBlocks n (m.drop 128)

def blocks (m : Blob) : List Blob := splitBlocks (blockCount m.length) (pad m)

theorem splitting (n : Nat) (m : Blob) (size : m.length = 128*n) :
    (splitBlocks n m).length = n ∧
    (∀ b ∈ splitBlocks n m, b.length = 128) ∧ (splitBlocks n m).flatten = m := by
  induction n generalizing m with
  | zero => simp at size; simp [splitBlocks,size]
  | succ n ih =>
    obtain ⟨len,all,back⟩ := ih (m.drop 128) (by rw [List.length_drop]; omega)
    rw [splitBlocks]
    refine ⟨by simp [len], ?_, by rw [List.flatten_cons,back,List.take_append_drop]⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl|tail
    · rw [List.length_take]; omega
    · exact all b tail

theorem blocks_exact (m : Blob) :
    (blocks m).length = blockCount m.length ∧
    (∀ b ∈ blocks m, b.length = 128) ∧ (blocks m).flatten = pad m :=
  splitting _ _ (pad_length m)

/-- The SHA-512 initial words, FIPS 180-4 section 5.3.5. -/
structure State where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  deriving Repr, DecidableEq

def initial : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- FIPS 180-4 section 4.2.3, in schedule order. -/
def constants : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

theorem constants_size : constants.size = 80 := by decide

def rotr (x n : UInt64) := (x >>> n) ||| (x <<< (64 - n))
def choose (x y z : UInt64) := (x &&& y) ^^^ ((~~~x) &&& z)
def majority (x y z : UInt64) := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def big0 (x : UInt64) := rotr x 28 ^^^ rotr x 34 ^^^ rotr x 39
def big1 (x : UInt64) := rotr x 14 ^^^ rotr x 18 ^^^ rotr x 41
def small0 (x : UInt64) := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
def small1 (x : UInt64) := rotr x 19 ^^^ rotr x 61 ^^^ (x >>> 6)

def wordBytes (b : Blob) (j : Nat) := (b.drop (8*j)).take 8

def readWord (b : Blob) (j : Nat) : UInt64 :=
  match getBE 8 ((wordBytes b j).map Fin.val) with
  | some (w,_) => UInt64.ofNat w
  | none => 0

theorem getBE_total (bs : Blob) (n : Nat) (size : n ≤ bs.length) :
    ∃ x tail, getBE n (bs.map Fin.val) = some (x,tail) := by
  induction n with
  | zero => exact ⟨0,bs.map Fin.val,rfl⟩
  | succ n ih =>
    obtain ⟨x,tail,h⟩ := ih (by omega)
    have eq := ((getBE_iff ..).mp h).2
    cases tail with
    | nil =>
      have := congrArg List.length eq
      simp at this
      omega
    | cons b tail =>
      have mem : b ∈ bs.map Fin.val := by rw [eq]; simp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨x*256+v.val,tail,by rw [getBE,h]; simp [v.isLt]⟩

theorem readWord_exact (b : Blob) (j : Nat) (size : b.length = 128) (index : j < 16) :
    (wordBytes b j).map Fin.val = putBE 8 (readWord b j).toNat := by
  have h : (wordBytes b j).length = 8 := by
    rw [wordBytes,List.length_take,List.length_drop]; omega
  obtain ⟨x,tail,parsed⟩ := getBE_total (wordBytes b j) 8 (by omega)
  obtain ⟨lt,eq⟩ := (getBE_iff ..).mp parsed
  have lengths := congrArg List.length eq
  rw [List.length_map,h,List.length_append,putBE_length] at lengths
  have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
  have narrow : x < 2^64 := lt
  have val : (UInt64.ofNat x).toNat = x := by
    change x % 2^64 = x
    exact Nat.mod_eq_of_lt narrow
  rw [readWord, parsed]
  simp [eq,empty,val]

/-- Entry t of the expanded schedule reads t−2, t−7, t−15 and t−16. -/
def expandWord (w : Array UInt64) (t : Nat) :=
  small1 (w.getD (t-2) 0) + w.getD (t-7) 0 +
  small0 (w.getD (t-15) 0) + w.getD (t-16) 0

def expand (b : Blob) : Nat → Array UInt64
  | 0 => Array.ofFn (fun j : Fin 16 => readWord b j.val)
  | n+1 =>
    let w := expand b n
    w.push (expandWord w (16+n))

def schedule (b : Blob) := expand b 64

theorem expansion_size (b : Blob) (n : Nat) : (expand b n).size = 16+n := by
  induction n with
  | zero => simp [expand]
  | succ n ih => simp only [expand,Array.size_push,ih]; omega

theorem schedule_size (b : Blob) : (schedule b).size = 80 := expansion_size b 64

theorem schedule_preserves (b : Blob) (i m n : Nat) (le : m ≤ n) (lt : i < 16+m) :
    (expand b n).getD i 0 = (expand b m).getD i 0 := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases eq : m = n+1
    · rw [eq]
    · rw [← ih (by omega),expand]
      simp [Array.getD_eq_getD_getElem?,Array.getElem?_push,expansion_size,
        show i ≠ 16+n by omega]

theorem schedule_initial (b : Blob) (i : Nat) (h : i < 16) :
    (schedule b).getD i 0 = readWord b i := by
  rw [schedule,schedule_preserves b i 0 64 (by decide) h]
  simp [expand,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,h]

theorem schedule_recurrence (b : Blob) (i : Nat) (lo : 16 ≤ i) (hi : i < 80) :
    (schedule b).getD i 0 = expandWord (schedule b) i := by
  let n := i-16
  have bound : n+1 ≤ 64 := by omega
  have idx : i = 16+n := by omega
  have push : (expand b (n+1)).getD i 0 = expandWord (expand b n) i := by
    rw [expand]
    simp [Array.getD_eq_getD_getElem?,Array.getElem?_push,Array.getElem_push,expansion_size,idx]
  rw [schedule,schedule_preserves b i (n+1) 64 bound (by omega),push]
  unfold expandWord
  rw [schedule_preserves b (i-2) n 64 (by omega) (by omega),
      schedule_preserves b (i-7) n 64 (by omega) (by omega),
      schedule_preserves b (i-15) n 64 (by omega) (by omega),
      schedule_preserves b (i-16) n 64 (by omega) (by omega)]

theorem round_inputs (b : Blob) (i : Nat) (h : i < 80) :
    i < constants.size ∧ i < (schedule b).size := by
  rw [constants_size, schedule_size]
  exact ⟨h,h⟩


/-- Bit-level characterization of the two nonlinear Boolean functions. -/
theorem choose_bit (x y z : UInt64) (i : Nat) (h : i < 64) :
    (choose x y z).toBitVec.getLsbD i =
      if x.toBitVec.getLsbD i then y.toBitVec.getLsbD i else z.toBitVec.getLsbD i := by
  simp only [choose, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true h]
  cases x.toBitVec.getLsbD i <;> simp

theorem majority_bit (x y z : UInt64) (i : Nat) :
    (majority x y z).toBitVec.getLsbD i =
      ((x.toBitVec.getLsbD i && y.toBitVec.getLsbD i) ||
       (x.toBitVec.getLsbD i && z.toBitVec.getLsbD i) ||
       (y.toBitVec.getLsbD i && z.toBitVec.getLsbD i)) := by
  simp only [majority, UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;>
    cases z.toBitVec.getLsbD i <;> decide

/-- Relate the UInt64 shift implementation to BitVec rotations at every
    rotation distance used by the four SHA-512 functions. -/
theorem sigma_spec (x : UInt64) :
    let v := x.toBitVec
    (big0 x).toBitVec = (v.rotateRight 28 ^^^ v.rotateRight 34 ^^^ v.rotateRight 39) ∧
    (big1 x).toBitVec = (v.rotateRight 14 ^^^ v.rotateRight 18 ^^^ v.rotateRight 41) ∧
    (small0 x).toBitVec = (v.rotateRight 1 ^^^ v.rotateRight 8 ^^^ (v >>> 7)) ∧
    (small1 x).toBitVec = (v.rotateRight 19 ^^^ v.rotateRight 61 ^^^ (v >>> 6)) := by
  simp only [big0,big1,small0,small1,rotr,UInt64.toBitVec_xor,UInt64.toBitVec_or,
    UInt64.toBitVec_shiftRight,UInt64.toBitVec_shiftLeft,BitVec.rotateRight_def]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Recover the first n big-endian word encodings directly from the
    completed 80-word schedule. -/
theorem schedule_prefix (b : Blob) (size : b.length = 128) (n : Nat) (h : n ≤ 16) :
    ((List.range n).map (fun i => putBE 8 ((schedule b).getD i 0).toNat)).flatten =
      (b.map Fin.val).take (8*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < 16 := h
    rw [List.range_succ,List.map_append,List.flatten_append,ih (by omega),
      List.map_singleton,List.flatten_singleton,schedule_initial b n lt,
      ← readWord_exact b n size lt,Nat.mul_succ,List.take_add]
    simp only [wordBytes,List.map_take,List.map_drop]

theorem schedule_block (b : Blob) (size : b.length = 128) :
    ((List.range 16).map (fun i => putBE 8 ((schedule b).getD i 0).toNat)).flatten =
      b.map Fin.val := by
  rw [schedule_prefix b size 16 (by decide), List.take_of_length_le (by simp [size])]

def upperTerm (a b c : UInt64) := big0 a + majority a b c
def lowerTerm (e f g k w : UInt64) := big1 e + choose e f g + k + w

def round (k w : UInt64) (s : State) : State :=
  let t₁ := s.h + lowerTerm s.e s.f s.g k w
  let t₂ := upperTerm s.a s.b s.c
  ⟨t₁+t₂,s.a,s.b,s.c,s.d+t₁,s.e,s.f,s.g⟩

/-- Inverse of the working-state update for fixed schedule words.
    This operation does not invert compression with feed-forward. -/
def undoRound (k w : UInt64) (s : State) : State :=
  let t₁ := s.a - upperTerm s.b s.c s.d
  ⟨s.b,s.c,s.d,s.e-t₁,s.f,s.g,s.h,t₁-lowerTerm s.f s.g s.h k w⟩

theorem undo_round (k w : UInt64) (s : State) : undoRound k w (round k w s) = s := by
  simp [undoRound,round,UInt64.add_sub_cancel]

theorem redo_round (k w : UInt64) (s : State) : round k w (undoRound k w s) = s := by
  simp [undoRound,round,UInt64.sub_add_cancel]

def rounds (w : Array UInt64) (s : State) : Nat → State
  | 0 => s
  | i+1 => round (constants.getD i 0) (w.getD i 0) (rounds w s i)

theorem rounds_injective (w : Array UInt64) (n : Nat) (s t : State)
    (eq : rounds w s n = rounds w t n) : s = t := by
  induction n with
  | zero => exact eq
  | succ n ih =>
    have same := congrArg (undoRound (constants.getD n 0) (w.getD n 0)) eq
    rw [rounds,rounds,undo_round,undo_round] at same
    exact ih same

def feed (s t : State) : State :=
  ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d,s.e+t.e,s.f+t.f,s.g+t.g,s.h+t.h⟩

def compress (s : State) (b : Blob) := feed s (rounds (schedule b) s 80)

def output (s : State) : Blob :=
  octets 8 s.a.toNat ++ octets 8 s.b.toNat ++ octets 8 s.c.toNat ++ octets 8 s.d.toNat ++
  octets 8 s.e.toNat ++ octets 8 s.f.toNat ++ octets 8 s.g.toNat ++ octets 8 s.h.toNat

def full (m : Blob) : Blob := output ((blocks m).foldl compress initial)

theorem full_length (m : Blob) : (full m).length = 64 := by
  simp only [full,output,List.length_append,octets_length]

/-- Capture the computed digest before indexing individual bytes. -/
def firstHalf (bs : Blob) : SHAMap.Digest := fun i => bs.getD i.val 0

def hash : SHAMap.Hash := fun m => firstHalf (full m)

theorem hash_prefix (m : Blob) : List.ofFn (hash m) = (full m).take 32 := by
  apply List.ext_getElem
  · simp [full_length]; decide
  intro i hi hj
  have fit : i < (full m).length := by
    rw [List.length_take] at hj
    omega
  rw [List.getElem_ofFn,List.getElem_take]
  simp [hash,firstHalf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fit]

theorem hash_length (m : Blob) : (List.ofFn (hash m)).length = 32 := List.length_ofFn

def accountInput (a : Nat) : Blob := 0 :: 0x61 :: octets 20 a

def accountKey (a : Nat) : SHAMap.Key := hash (accountInput a)

theorem account_layout (a : Nat) :
    (accountInput a).map Fin.val = [0,97] ++ putBE 20 a := by
  simp only [accountInput,List.map_cons,octets_values,List.cons_append,List.nil_append,
    show (0x61 : Fin 256).val = 97 by decide,show (0 : Fin 256).val = 0 by decide]

theorem account_length (a : Nat) : (accountInput a).length = 22 := by
  simp [accountInput,octets_length]

theorem account_one_block (a : Nat) : (blocks (accountInput a)).length = 1 := by
  rw [(blocks_exact _).1, account_length]; decide

theorem account_input_injective {a b : Nat} (ha : a < 2^160) (hb : b < 2^160)
    (eq : accountInput a = accountInput b) : a = b := by
  have same : octets 20 a = octets 20 b := by simpa [accountInput] using eq
  have decoded := octets_decode 20 a ha
  rw [same,octets_decode 20 b hb] at decoded
  exact (Prod.mk.inj (Option.some.inj decoded)).1.symm

theorem account_digest (a : Nat) :
    List.ofFn (accountKey a) = (full (accountInput a)).take 32 :=
  hash_prefix (accountInput a)

end XRPL.SHAHalf

#print axioms XRPL.SHAHalf.pad_injective
#print axioms XRPL.SHAHalf.blocks_exact
#print axioms XRPL.SHAHalf.schedule_recurrence
#print axioms XRPL.SHAHalf.schedule_block
#print axioms XRPL.SHAHalf.sigma_spec
#print axioms XRPL.SHAHalf.rounds_injective
#print axioms XRPL.SHAHalf.hash_prefix
#print axioms XRPL.SHAHalf.account_digest

