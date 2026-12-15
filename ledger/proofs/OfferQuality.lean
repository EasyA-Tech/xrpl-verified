import Std

/-! Tick rounding of a packed 64-bit offer quality. The top eight bits
    are an exponent biased by 100. The low 56 bits hold the mantissa.
    A rounded mantissa may reach 10^16 before STAmount normalization. -/
namespace XRPL.OfferQuality

def table : List Nat := [
  10000000000000000,1000000000000000,100000000000000,
  10000000000000,1000000000000,100000000000,10000000000,
  1000000000,100000000,10000000,1000000,100000,10000,1000,100,10,1]

def modulus (digits : Nat) := 10^(16-digits)
def mantissa (quality : Nat) := quality % 2^56
def biased (quality : Nat) := quality / 2^56
def pack (e m : Nat) := e * 2^56 + m
def bump (m digits : Nat) := m + (modulus digits - 1)
def rounded (m digits : Nat) :=
  let a := bump m digits
  a - a % modulus digits

def round (quality digits : Nat) :=
  ((quality >>> 56) <<< 56) ||| rounded (quality &&& 0x00ffffffffffffff) digits

def machine (q : BitVec 64) (d : Fin 17) : BitVec 64 :=
  let e := q >>> 56
  let m := q &&& 0x00ffffffffffffff
  let k := BitVec.ofNat 64 (table[d.val]?.getD 0)
  let a := m + (k - 1)
  (e <<< 56) ||| (a - a % k)

variable {d m n e q : Nat}

theorem release_moduli : table.length = 17 ∧
    ∀ i : Fin 17, table[i.val]?.getD 0 = modulus i.val := by decide

theorem positive (d : Nat) : 0 < modulus d := Nat.pow_pos (by decide)
theorem divides (d : Nat) : modulus d ∣ 10^16 := Nat.pow_dvd_pow 10 (Nat.sub_le _ _)
theorem bounded (d : Nat) : modulus d ≤ 10^16 := Nat.le_of_dvd (by decide) (divides d)

theorem quotient (m d : Nat) : rounded m d = (bump m d / modulus d) * modulus d := by
  have h := Nat.div_add_mod (bump m d) (modulus d)
  rw [Nat.mul_comm] at h
  simp only [rounded]
  omega

theorem aligned (m d : Nat) : modulus d ∣ rounded m d := by
  rw [quotient]
  exact Nat.dvd_mul_left _ _

theorem bounds (m d : Nat) : m ≤ rounded m d ∧ rounded m d < m + modulus d := by
  have lo := Nat.mod_lt (bump m d) (positive d)
  have pos := positive d
  simp only [rounded,bump] at *
  omega

theorem least (m : Nat) (mn : m ≤ n) (dn : modulus d ∣ n) : rounded m d ≤ n := by
  rw [quotient,← Nat.le_div_iff_mul_le (positive d),Nat.div_le_iff_le_mul (positive d),
    Nat.div_mul_cancel dn]
  have := positive d
  unfold bump
  omega

theorem fixed_iff : rounded m d = m ↔ modulus d ∣ m := by
  constructor
  · intro h
    rw [← h]; exact aligned _ _
  · intro h
    exact Nat.le_antisymm (least m (Nat.le_refl _) h) (bounds _ _).1

theorem monotone (h : m ≤ n) (d : Nat) : rounded m d ≤ rounded n d :=
  least _ (Nat.le_trans h (bounds _ _).1) (aligned n d)

theorem coarser {i : Nat} (h : i ≤ d) (m : Nat) : rounded m d ≤ rounded m i := by
  have div : modulus d ∣ modulus i := Nat.pow_dvd_pow 10 (by omega)
  exact least _ (bounds _ _).1 (Nat.dvd_trans div (aligned m i))

theorem capped (h : m ≤ 10^16) (d : Nat) : rounded m d ≤ 10^16 := least _ h (divides d)

theorem mask (q : Nat) : q &&& 0x00ffffffffffffff = mantissa q :=
  Nat.and_two_pow_sub_one_eq_mod q 56

theorem split (q : Nat) : pack (biased q) (mantissa q) = q := by
  rw [pack,Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem combine {n : Nat} (w : n < 2^56) (e : Nat) :
    (e * 2^56 ||| n) = pack e n := by
  have a := Nat.div_add_mod (e * 2^56 ||| n) (2^56)
  rw [Nat.or_div_two_pow,Nat.or_mod_two_pow,Nat.mul_div_cancel _ (by decide : 0 < 2^56),
    Nat.div_eq_of_lt w,Nat.or_zero,Nat.mul_mod_left,Nat.mod_eq_of_lt w,Nat.zero_or,
    Nat.mul_comm] at a
  exact a.symm

theorem unpack {m : Nat} (w : m < 2^56) (e : Nat) :
    biased (pack e m) = e ∧ mantissa (pack e m) = m := by
  unfold biased mantissa pack
  omega

theorem pack_fit (ex : e < 256) (ma : m < 2^56) : pack e m < 2^64 := by
  unfold pack
  omega

abbrev Bounded (q : Nat) := q < 2^64 ∧ mantissa q ≤ 10^16

theorem formula (ok : Bounded q) (d : Nat) :
    round q d = pack (biased q) (rounded (mantissa q) d) := by
  rw [round,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,mask]
  exact combine (Nat.lt_of_le_of_lt (capped ok.2 d) (by decide)) _

theorem fields (ok : Bounded q) (d : Nat) :
    biased (round q d) = biased q ∧ mantissa (round q d) = rounded (mantissa q) d := by
  rw [formula ok]
  exact unpack (Nat.lt_of_le_of_lt (capped ok.2 d) (by decide)) _

theorem stays (ok : Bounded q) (d : Nat) : Bounded (round q d) := by
  have top : biased q < 256 := by
    have := ok.1
    unfold biased
    omega
  have low := capped ok.2 d
  exact ⟨by rw [formula ok]; exact pack_fit top (Nat.lt_of_le_of_lt low (by decide)),
    by rw [(fields ok d).2]; exact low⟩

theorem round_bounds (ok : Bounded q) (d : Nat) :
    q ≤ round q d ∧ round q d < q + modulus d := by
  have eq := split q
  have := bounds (mantissa q) d
  rw [formula ok]
  unfold pack at *
  omega

theorem round_fixed (ok : Bounded q) :
    round q d = q ↔ modulus d ∣ mantissa q := by
  constructor
  · intro h
    have g := (fields ok d).2
    rw [h] at g
    exact fixed_iff.mp g.symm
  · intro h
    rw [formula ok,fixed_iff.mpr h,split]

theorem idempotent (ok : Bounded q) (d : Nat) :
    round (round q d) d = round q d := by
  rw [round_fixed (stays ok d),(fields ok d).2]
  exact aligned _ _

theorem zero (d : Nat) : round 0 d = 0 :=
  (round_fixed (by decide : Bounded 0)).mpr (Nat.dvd_zero _)

theorem zero_iff (ok : Bounded q) : round q d = 0 ↔ q = 0 := by
  constructor
  · intro h
    have := (round_bounds ok d).1
    omega
  · rintro rfl; exact zero _

theorem machine_eq (w : BitVec 64) (d : Fin 17) :
    (machine w d).toNat = round w.toNat d.val := by
  let m := w &&& 0x00ffffffffffffff
  let k := BitVec.ofNat 64 (table[d.val]?.getD 0)
  let a := m + (k - 1)
  have m_nat : m.toNat = mantissa w.toNat := by
    rw [show m = w &&& 0x00ffffffffffffff by rfl,BitVec.toNat_and]
    exact mask _
  have k_fit : modulus d.val < 2^64 := Nat.lt_of_le_of_lt (bounded _) (by decide)
  have k_nat : k.toNat = modulus d.val := by
    simp only [k,BitVec.toNat_ofNat,release_moduli.2,Nat.mod_eq_of_lt k_fit]
  have one : (1 : BitVec 64).toNat = 1 := by decide
  have ge : (1 : BitVec 64) ≤ k := by
    rw [BitVec.le_def,one,k_nat]
    exact positive _
  have add_fit : bump (mantissa w.toNat) d.val < 2^64 := by
    have := bounded d.val
    have := Nat.mod_lt w.toNat (by decide : 0 < 2^56)
    unfold bump mantissa
    omega
  have a_nat : a.toNat = bump (mantissa w.toNat) d.val := by
    simp only [a,BitVec.toNat_add,BitVec.toNat_sub_of_le ge,one,m_nat,k_nat]
    exact Nat.mod_eq_of_lt add_fit
  have no_underflow : a % k ≤ a := by
    rw [BitVec.le_def,BitVec.toNat_umod]
    exact Nat.mod_le _ _
  have pref : w.toNat >>> 56 <<< 56 < 2^64 := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) w.isLt
  change (((w >>> 56) <<< 56) ||| (a - a % k)).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.mod_eq_of_lt pref,BitVec.toNat_sub_of_le no_underflow,BitVec.toNat_umod,
    a_nat,k_nat,round,mask]
  rfl

theorem words {q : Nat} (fit : q < 2^64) {digits : Nat} (bound : digits ≤ 16) :
    (machine (BitVec.ofNat 64 q) ⟨digits,Nat.lt_succ_of_le bound⟩).toNat = round q digits := by
  rw [machine_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem all_digits (ok : Bounded q) : round q 16 = q :=
  (round_fixed ok).mpr (show 1 ∣ mantissa q from Nat.one_dvd _)

theorem round_coarser (ok : Bounded q) {i : Nat} (h : i ≤ d) :
    round q d ≤ round q i := by
  rw [formula ok,formula ok,pack,pack]
  exact Nat.add_le_add_left (coarser h _) _

theorem same_exponent (a : Bounded q) {r : Nat} (b : Bounded r)
    (ex : biased q = biased r) (before : q ≤ r) (d : Nat) : round q d ≤ round r d := by
  have left := split q
  have right := split r
  rw [ex] at left
  unfold pack at left right
  have sides : mantissa q ≤ mantissa r := by omega
  rw [formula a,formula b,pack,pack,ex]
  exact Nat.add_le_add_left (monotone sides d) _

theorem monotone_words (a : Bounded q) {r : Nat} (b : Bounded r)
    (before : q ≤ r) (d : Nat) : round q d ≤ round r d := by
  by_cases ex : biased q = biased r
  · exact same_exponent a b ex before d
  have order : biased q ≤ biased r := by unfold biased; omega
  have strict : biased (round q d) < biased (round r d) := by
    rw [(fields a d).1,(fields b d).1]
    omega
  unfold biased at strict
  omega

theorem quality_carry :
    round (pack 85 (10^16 - 1)) 3 = pack 85 (10^16) ∧
    (machine (BitVec.ofNat 64 (pack 85 (10^16 - 1))) 3).toNat = pack 85 (10^16) := by decide

end XRPL.OfferQuality
