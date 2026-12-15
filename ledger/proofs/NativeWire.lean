import Codec

/-! XRPL 3.5.0. Native Payment fields at a known field boundary.
    A List Nat is a byte stream with bounds checked as bytes are consumed.
    Results describe the restricted field parser, before transaction admission. -/
namespace XRPL.NativeWire

def putBE : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => putBE n (x / 256) ++ [x % 256]

def getBE : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0, bs)
  | n+1, bs =>
    match getBE n bs with
    | some (x, b :: rest) => if b < 256 then some (x*256+b, rest) else none
    | _ => none

@[simp] theorem putBE_length (n x : Nat) : (putBE n x).length = n := by
  induction n generalizing x <;> simp_all [putBE]

theorem putBE_bytes (n x : Nat) : ∀ b ∈ putBE n x, b < 256 := by
  induction n generalizing x with
  | zero => simp [putBE]
  | succ n ih =>
    intro b hb
    simp [putBE] at hb
    rcases hb with hb | rfl
    · exact ih _ b hb
    · omega

theorem getBE_roundtrip (n x : Nat) (h : x < 256^n) (tail : List Nat) :
    getBE n (putBE n x ++ tail) = some (x,tail) := by
  induction n generalizing x tail with
  | zero =>
    have z : x = 0 := by simp at h; omega
    simp [putBE, getBE, z]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [putBE, List.append_assoc, getBE, ih _ (by omega)]
    simp [show x%256 < 256 by omega]
    omega

theorem getBE_iff (n x : Nat) (bs tail : List Nat) :
    getBE n bs = some (x,tail) ↔ x < 256^n ∧ bs = putBE n x ++ tail := by
  constructor
  · induction n generalizing x tail with
    | zero => simp [getBE, putBE]; intro h e; exact ⟨by omega,e⟩
    | succ n ih =>
      intro h
      cases hp : getBE n bs with
      | none => simp [getBE, hp] at h
      | some pair =>
        obtain ⟨a, rest⟩ := pair
        obtain ⟨lt, eq⟩ := ih _ _ hp
        cases rest with
        | nil => simp [getBE, hp] at h
        | cons b rest =>
          simp [getBE, hp] at h
          obtain ⟨hb,rfl,rfl⟩ := h
          rw [Nat.pow_succ, putBE, show (a*256+b)/256 = a by omega,
            show (a*256+b)%256 = b by omega, List.append_assoc]
          exact ⟨by omega, eq⟩
  · rintro ⟨h,rfl⟩
    exact getBE_roundtrip _ _ h _

/-- The three leading bits select IOU, sign and MPT. The lower 61 bits
    carry the native magnitude. This decoder projects only the XRP case. -/
def nativeWord (x : Int) : Nat :=
  if x < 0 then (-x).toNat else 2^62 + x.toNat

def unpack (word : Nat) : Option Int :=
  if word ≥ 2^63 ∨ word / 2^61 % 2 ≠ 0 then none
  else if word / 2^62 % 2 = 1 then some ((↑(word % 2^61 : Nat) : Int))
  else if word = 0 then none
  else some (-((↑(word % 2^61 : Nat) : Int)))

def fitsXRP (x : Int) := -(2^61) < x ∧ x < 2^61

theorem unpack_iff (w : Nat) (x : Int) :
    unpack w = some x ↔ fitsXRP x ∧ w = nativeWord x := by
  unfold unpack fitsXRP nativeWord
  repeat' split
  all_goals simp only [Option.some.injEq, reduceCtorEq, false_iff] <;> omega

theorem word_fits (x : Int) (h : fitsXRP x) : nativeWord x < 256^8 := by
  unfold fitsXRP at h
  unfold nativeWord
  split <;> omega

def amount (x : Int) : List Nat := putBE 8 (nativeWord x)

def readAmount (bs : List Nat) : Option (Int × List Nat) := do
  let (w,rest) ← getBE 8 bs
  let x ← unpack w
  return (x,rest)

theorem readAmount_iff (bs tail : List Nat) (x : Int) :
    readAmount bs = some (x,tail) ↔ fitsXRP x ∧ bs = amount x ++ tail := by
  constructor
  · intro h
    cases hp : getBE 8 bs with
    | none => simp [readAmount, hp] at h
    | some pair =>
      obtain ⟨w,rest⟩ := pair
      cases hu : unpack w with
      | none => simp [readAmount, hp, hu] at h
      | some y =>
        simp [readAmount, hp, hu] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨fit,rfl⟩ := (unpack_iff _ _).mp hu
        exact ⟨fit, ((getBE_iff _ _ _ _).mp hp).2⟩
  · rintro ⟨fit,rfl⟩
    have hu := (unpack_iff (nativeWord x) x).mpr ⟨fit,rfl⟩
    simp [readAmount, amount, getBE_roundtrip _ _ (word_fits x fit), hu]

/-- STAccount distinguishes a default account (empty buffer) from a
    populated 20-byte account whose value can itself be zero. -/
def account : Option Nat → List Nat
  | none => Codec.vl 0
  | some x => Codec.vl 20 ++ putBE 20 x

def readAccount (bs : List Nat) : Option (Option Nat × List Nat) :=
  match Codec.readVL bs with
  | some (0, rest) => some (none, rest)
  | some (20, rest) =>
    match getBE 20 rest with
    | some (x, tail) => some (some x, tail)
    | none => none
  | _ => none

def fitsAccount : Option Nat → Prop
  | none => True
  | some x => x < 2^160

theorem readAccount_iff (bs tail : List Nat) (x : Option Nat) :
    readAccount bs = some (x,tail) ↔ fitsAccount x ∧ bs = account x ++ tail := by
  constructor
  · intro h
    unfold readAccount at h
    split at h
    · rename_i rest hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨True.intro, (Codec.vl_canonical hv).2⟩
    · rename_i rest hv
      split at h
      · rename_i a rest' hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨bound, data⟩ := (getBE_iff _ _ _ _).mp hb
        exact ⟨bound, by rw [account, List.append_assoc, (Codec.vl_canonical hv).2, data]⟩
      · contradiction
    · contradiction
  · rintro ⟨fit,rfl⟩
    cases x with
    | none =>
      rw [readAccount, account, Codec.vl_roundtrip 0 (by decide)]
    | some a =>
      rw [readAccount, account, List.append_assoc, Codec.vl_roundtrip 20 (by decide)]
      simp only [getBE_roundtrip 20 a fit]

def legal (fee : Bool) (x : Int) : Prop :=
  (if fee then 0 ≤ x else 0 < x) ∧ x ≤ 100000000000000000

def goodID (x : Nat) : Prop := 0 < x ∧ x < 2^160

def amountTag (fee : Bool) : Nat := if fee then 0x68 else 0x61
def accountTag (destination : Bool) : Nat := if destination then 0x83 else 0x81

theorem tags (fee destination : Bool) :
    [amountTag fee] = Codec.field 6 (if fee then 8 else 1) ∧
    [accountTag destination] = Codec.field 8 (if destination then 3 else 1) ∧
    Codec.vl 20 = [20] ∧ Codec.vl 0 = [0] := by
  cases fee <;> cases destination <;> decide

def amountField (fee : Bool) (x : Int) : List Nat := amountTag fee :: amount x

def readAmountField (fee : Bool) : List Nat → Option (Int × List Nat)
  | [] => none
  | b :: rest =>
    if b = amountTag fee then
      match readAmount rest with
      | some (x,tail) =>
        if (if fee then 0 ≤ x else 0 < x) ∧ x ≤ 100000000000000000 then some (x,tail)
        else none
      | none => none
    else none

def accountField (destination : Bool) (x : Nat) : List Nat :=
  accountTag destination :: account (some x)

def readAccountField (destination : Bool) : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if b = accountTag destination then
      match readAccount rest with
      | some (some x, tail) => if x = 0 then none else some (x,tail)
      | _ => none
    else none

theorem legal_fits {fee : Bool} {x : Int} (h : legal fee x) : fitsXRP x := by
  unfold legal at h
  unfold fitsXRP
  cases fee <;> simp at h <;> omega

theorem amountField_iff (fee : Bool) (bs tail : List Nat) (x : Int) :
    readAmountField fee bs = some (x,tail) ↔ legal fee x ∧ bs = amountField fee x ++ tail := by
  constructor
  · intro h
    cases bs with
    | nil => contradiction
    | cons b rest =>
      rw [readAmountField] at h
      split at h
      · rename_i tag
        split at h
        · rename_i a more ha
          by_cases hv : (if fee then 0 ≤ a else 0 < a) ∧ a ≤ 100000000000000000
          · rw [if_pos hv] at h
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨hv, by rw [amountField, tag, ((readAmount_iff _ _ _).mp ha).2]; rfl⟩
          · rw [if_neg hv] at h
            contradiction
        · contradiction
      · contradiction
  · rintro ⟨hx,rfl⟩
    have h := (readAmount_iff _ tail x).mpr ⟨legal_fits hx,rfl⟩
    unfold legal at hx
    simp only [amountField, List.cons_append, readAmountField, if_true, h, hx, true_and]

theorem accountField_iff (destination : Bool) (bs tail : List Nat) (x : Nat) :
    readAccountField destination bs = some (x,tail) ↔
      goodID x ∧ bs = accountField destination x ++ tail := by
  constructor
  · intro h
    cases bs with
    | nil => contradiction
    | cons b rest =>
      rw [readAccountField] at h
      split at h
      · rename_i tag
        split at h
        · rename_i a more ha
          split at h
          · contradiction
          · rename_i nz
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨fit,he⟩ := (readAccount_iff _ _ _).mp ha
            exact ⟨⟨Nat.pos_of_ne_zero nz,fit⟩, by rw [accountField, tag, he]; rfl⟩
        · contradiction
      · contradiction
  · rintro ⟨hx,rfl⟩
    have h := (readAccount_iff _ tail (some x)).mpr ⟨hx.2,rfl⟩
    simp only [accountField, List.cons_append, readAccountField, if_true, h,
      Nat.ne_of_gt hx.1, if_false]

/-- Exact arithmetic reading of each single-bit mask. -/
theorem bit_mask (w n : Nat) : w &&& 2^n = 0 ↔ w / 2^n % 2 = 0 := by
  constructor
  · intro h
    have eq := congrArg (fun k : Nat => k.testBit n) h
    rw [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]
    change (w &&& 2^n).testBit n = (0 : Nat).testBit n at eq
    simpa only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] using eq
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : n = i
    · subst i
      simp [Nat.testBit_two_pow_self, Nat.testBit_to_div_mod (x := w), h]
    · simp [Nat.testBit_two_pow_of_ne hi]

/-- The value mask retains bit 63. The native branch already ruled it out. -/
theorem magnitude_mask (w : Nat) (low : w < 2^63) :
    w &&& 0x9fffffffffffffff = w % 2^61 := by
  change w &&& (2^63 ||| (2^61 - 1)) = _
  rw [Nat.and_or_distrib_left, (bit_mask _ _).mpr (by omega), Nat.zero_or,
    Nat.and_two_pow_sub_one_eq_mod]

def unpackMasked (w : Nat) : Option Int :=
  if w &&& 2^63 ≠ 0 then none
  else if w &&& 2^61 ≠ 0 then none
  else if w &&& 2^62 ≠ 0 then some (↑(w &&& 0x9fffffffffffffff : Nat) : Int)
  else if w = 0 then none
  else some (-(↑(w &&& 0x9fffffffffffffff : Nat) : Int))

theorem unpack_masked_eq (w : Nat) (width : w < 2^64) : unpackMasked w = unpack w := by
  unfold unpackMasked unpack
  simp only [ne_eq, bit_mask]
  by_cases low : w < 2^63
  · rw [magnitude_mask _ low]
    repeat' split
    all_goals first | rfl | omega
  · repeat' split
    all_goals first | rfl | omega

theorem encode_positive_mask (x : Int) (fit : fitsXRP x) (pos : 0 ≤ x) :
    nativeWord x = (x.toNat ||| 2^62) := by
  unfold fitsXRP at fit
  rw [nativeWord, if_neg (by omega)]
  have lo : (x.toNat ||| 2^62) % 2^62 = x.toNat := by
    rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt (show x.toNat < 2^62 by omega),
      Nat.mod_self, Nat.or_zero]
  have hi : (x.toNat ||| 2^62) / 2^62 = 1 := by
    rw [Nat.or_div_two_pow, Nat.div_eq_of_lt (show x.toNat < 2^62 by omega), Nat.zero_or,
      Nat.div_self (by decide)]
  omega

theorem amountField_roundtrip (fee : Bool) (x : Int) (hx : legal fee x) (tail : List Nat) :
    readAmountField fee (amountField fee x ++ tail) = some (x,tail) :=
  (amountField_iff _ _ _ _).mpr ⟨hx,rfl⟩

theorem accountField_roundtrip (dest : Bool) (x : Nat) (hx : goodID x) (tail : List Nat) :
    readAccountField dest (accountField dest x ++ tail) = some (x,tail) :=
  (accountField_iff _ _ _ _).mpr ⟨hx,rfl⟩

theorem amountField_prefix {a b : Bool} {x y : Int} (hx : legal a x) (hy : legal b y)
    {s t : List Nat} (eq : amountField a x ++ s = amountField b y ++ t) :
    a = b ∧ x = y ∧ s = t := by
  have same : a = b := by
    have h := (List.cons.inj eq).1
    cases a <;> cases b <;> simp_all [amountTag]
  subst b
  have h := amountField_roundtrip _ _ hx s
  rw [eq, amountField_roundtrip _ _ hy] at h
  exact ⟨rfl,Prod.mk.inj (Option.some.inj h.symm)⟩

theorem accountField_prefix {a b : Bool} {x y : Nat} (hx : goodID x) (hy : goodID y)
    {s t : List Nat} (eq : accountField a x ++ s = accountField b y ++ t) :
    a = b ∧ x = y ∧ s = t := by
  have same : a = b := by
    have h := (List.cons.inj eq).1
    cases a <;> cases b <;> simp_all [accountTag]
  subst b
  have h := accountField_roundtrip a _ hx s
  rw [eq, accountField_roundtrip a _ hy] at h
  exact ⟨rfl,Prod.mk.inj (Option.some.inj h.symm)⟩

theorem field_sizes (fee dest : Bool) (x : Int) (a : Nat) :
    (amountField fee x).length = 9 ∧ (accountField dest a).length = 22 ∧
    (∀ b ∈ amountField fee x, b < 256) ∧ (∀ b ∈ accountField dest a, b < 256) := by
  have ht : amountTag fee < 256 := by cases fee <;> decide
  have hu : accountTag dest < 256 := by cases dest <;> decide
  simp [amountField, accountField, amount, account, (tags fee dest).2.2.1, ht, hu,
    List.forall_mem_cons]
  exact ⟨putBE_bytes _ _,putBE_bytes _ _⟩

theorem negative_zero (tail : List Nat) :
    readAmount (List.replicate 8 0 ++ tail) = none := by
  change readAmount (putBE 8 0 ++ tail) = none
  rw [readAmount, getBE_roundtrip 8 0 (by decide)]
  rfl

theorem raw_zero_accounts (tail : List Nat) :
    readAccount (0 :: tail) = some (none,tail) ∧
    readAccount (20 :: (List.replicate 20 0 ++ tail)) = some (some 0,tail) := by
  constructor
  · exact (readAccount_iff _ _ _).mpr ⟨True.intro,rfl⟩
  · exact (readAccount_iff _ _ _).mpr ⟨by change 0 < 2^160; decide,rfl⟩

theorem strict_zero_accounts (dest : Bool) (tail : List Nat) :
    readAccountField dest (accountTag dest :: 0 :: tail) = none ∧
    readAccountField dest (accountTag dest :: 20 :: (List.replicate 20 0 ++ tail)) = none := by
  obtain ⟨empty,explicit⟩ := raw_zero_accounts tail
  simp only [readAccountField, empty, explicit, if_true, and_self]

theorem readAmountField_too_short (fee : Bool) (bs : List Nat) (short : bs.length < 9) :
    readAmountField fee bs = none := by
  cases h : readAmountField fee bs with
  | none => rfl
  | some p =>
    obtain ⟨x,tail⟩ := p
    rw [((amountField_iff _ _ _ _).mp h).2, List.length_append,
        (field_sizes fee false x 0).1] at short
    omega

theorem readAccountField_too_short (dest : Bool) (bs : List Nat) (short : bs.length < 22) :
    readAccountField dest bs = none := by
  cases h : readAccountField dest bs with
  | none => rfl
  | some p =>
    obtain ⟨x,tail⟩ := p
    rw [((accountField_iff _ _ _ _).mp h).2, List.length_append,
        (field_sizes false dest 0 x).2.1] at short
    omega

theorem tag_separation (fee dest : Bool) (x : Int) (a : Nat) (s t : List Nat) :
    amountField fee x ++ s ≠ accountField dest a ++ t := by
  intro h
  have eq := (List.cons.inj h).1
  cases fee <;> cases dest <;> simp [amountTag,accountTag] at eq

example : amountField false 1000000 = [0x61,0x40,0,0,0,0,0x0f,0x42,0x40] ∧
    amountField true 0 = [0x68,0x40,0,0,0,0,0,0,0] := by decide

example : readAmount (amount 100000000000000001) = some (100000000000000001,[]) ∧
    readAmountField false (amountField false 100000000000000001) = none := by decide

#print axioms getBE_iff
#print axioms readAccount_iff
#print axioms readAmount_iff
#print axioms unpack_masked_eq
#print axioms encode_positive_mask
#print axioms amountField_iff
#print axioms accountField_iff
#print axioms accountField_prefix
#print axioms amountField_prefix
#print axioms strict_zero_accounts
#print axioms field_sizes

end XRPL.NativeWire
