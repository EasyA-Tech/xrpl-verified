import InvariantView

/-! Exact bit layout and order used for XRPL NFToken pages. -/
namespace XRPL.NFTLayout
open SHAMap (Blob Key)
open Finality (number)

abbrev Word := BitVec 256
def mask : Word := 0x0000000000000000000000000000000000000000ffffffffffffffffffffffff
def key (k : Key) : Word := BitVec.ofNat 256 (StateTable.rank k)
def owner (w : Word) := w.toNat / 2^96
def slot (w : Word) := w.toNat % 2^96

theorem fold_value (xs : Blob) (n : Nat) :
    xs.foldl (fun a b => a*256 + b.val) n = n * 256^xs.length + number xs := by
  induction xs generalizing n with
  | nil => simp [number]
  | cons b xs ih =>
    have zero : number (b :: xs) = b.val * 256^xs.length + number xs := by
      simpa [number] using ih b.val
    rw [List.foldl_cons,ih,zero,List.length_cons,Nat.pow_succ,Nat.add_mul]
    simp only [Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm 256]

theorem number_append (xs ys : Blob) :
    number (xs ++ ys) = number xs * 256^ys.length + number ys := by
  exact (List.foldl_append ..).trans (fold_value ys (number xs))

theorem number_lt (xs : Blob) : number xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [← List.singleton_append,number_append,List.length_append,List.length_singleton,
      Nat.add_comm 1,Nat.pow_succ]
    have val : number [b] = b.val := by simp [number]
    rw [val]
    have le := Nat.mul_le_mul_right (256^xs.length) (show b.val ≤ 255 by omega)
    omega

theorem number_cons (b : Fin 256) (xs : Blob) :
    number (b :: xs) = b.val * 256^xs.length + number xs := by
  simpa [number] using fold_value xs b.val

/-- Strict unsigned comparison by the first differing byte for equal-length
    big-endian byte arrays, as used by BaseUInt. -/
def byteLess : Blob → Blob → Bool
  | a :: xs, b :: ys => if a == b then byteLess xs ys else decide (a.val < b.val)
  | _, _ => false

theorem head_lt {a b : Fin 256} {xs ys : Blob} (len : xs.length = ys.length)
    (lt : a.val < b.val) : number (a :: xs) < number (b :: ys) := by
  have le := Nat.mul_le_mul_right (256^xs.length) lt
  change (a.val+1) * 256^xs.length ≤ _ at le
  rw [Nat.add_mul,Nat.one_mul] at le
  have := number_lt xs
  rw [number_cons,number_cons,← len]
  omega

theorem byteLess_iff {xs ys : Blob} (len : xs.length = ys.length) :
    byteLess xs ys = true ↔ number xs < number ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [byteLess]
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have eq := Nat.succ.inj len
      by_cases same : a = b
      · subst b
        simp only [byteLess,beq_self_eq_true,if_true,ih eq,number_cons,eq,
          Nat.add_lt_add_iff_left]
      by_cases lt : a.val < b.val
      · simp [byteLess,same,lt,head_lt eq lt]
      · have gt : b.val < a.val := by omega
        have nlt := Nat.not_lt_of_ge (Nat.le_of_lt (head_lt eq.symm gt))
        simp [byteLess,same,lt,nlt]

theorem key_value (k : Key) : (key k).toNat = StateTable.rank k := by
  have bound := number_lt (List.ofFn k)
  rw [List.length_ofFn] at bound
  rw [key,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact bound

theorem key_order (a b : Key) :
    key a < key b ↔ byteLess (List.ofFn a) (List.ofFn b) = true := by
  rw [BitVec.lt_def,key_value,key_value,byteLess_iff (by simp)]
  rfl

theorem key_injective {i j : Key} (h : key i = key j) : i = j := by
  apply StateTable.rank_injective
  rw [← key_value,← key_value,h]

theorem key_bytes (k : Key) :
    owner (key k) = number ((List.ofFn k).take 20) ∧
    slot (key k) = number ((List.ofFn k).drop 20) := by
  let a := (List.ofFn k).take 20
  let b := (List.ofFn k).drop 20
  have len : b.length = 12 := by simp [b]
  have lt : number b < 2^96 := by
    have h := number_lt b
    rw [len] at h
    exact h
  have sum : (key k).toNat = 2^96 * number a + number b := by
    have h := number_append a b
    rw [len,Nat.mul_comm] at h
    rw [key_value, StateTable.rank]
    simpa only [a,b,List.take_append_drop] using h
  change owner (key k) = number a ∧ slot (key k) = number b
  simp only [owner,slot,sum,Nat.mul_add_div (by decide : 2^96 > 0),
    Nat.mul_add_mod_self_left,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.add_zero,and_self]

theorem slot_lt (w : Word) : slot w < 2^96 := Nat.mod_lt _ (by decide)

theorem owner_lt (w : Word) : owner w < 2^160 := by
  have bound := w.isLt
  unfold owner
  omega

theorem decompose (w : Word) : 2^96 * owner w + slot w = w.toNat :=
  Nat.div_add_mod _ _

theorem recover {u v : Word} : u = v ↔ owner u = owner v ∧ slot u = slot v := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨ho,hs⟩
    apply BitVec.eq_of_toNat_eq
    rw [← decompose u,← decompose v,ho,hs]

theorem order_iff {u v : Word} :
    u < v ↔ owner u < owner v ∨ (owner u = owner v ∧ slot u < slot v) := by
  rw [BitVec.lt_def]
  have := slot_lt u
  have := slot_lt v
  have := decompose u
  have := decompose v
  omega

theorem mask_nat : mask.toNat = 2^96 - 1 := by decide

theorem page_bits (w : Word) : (w &&& mask).toNat = slot w := by
  rw [BitVec.toNat_and,mask_nat,Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem account_bits (w : Word) : (w &&& ~~~mask).toNat = 2^96 * owner w := by
  have div : (w &&& ~~~mask).toNat / 2^96 = owner w := by
    rw [BitVec.toNat_and,Nat.and_div_two_pow,
      show (~~~mask).toNat / 2^96 = 2^160 - 1 by decide]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (owner_lt w)
  have rem : (w &&& ~~~mask).toNat % 2^96 = 0 := by
    rw [BitVec.toNat_and,Nat.and_mod_two_pow,
      show (~~~mask).toNat % 2^96 = 0 by decide,Nat.and_zero]
  have h := Nat.div_add_mod (w &&& ~~~mask).toNat (2^96)
  rw [div,rem,Nat.add_zero] at h
  exact h.symm

theorem masked_owner {u v : Word} : (u &&& ~~~mask) = (v &&& ~~~mask) ↔ owner u = owner v := by
  constructor
  · intro h
    have n := congrArg BitVec.toNat h
    rw [account_bits,account_bits] at n
    omega
  · intro h
    exact BitVec.eq_of_toNat_eq (by rw [account_bits,account_bits,h])

theorem masked_last {w : Word} : w &&& mask = mask ↔ slot w = 2^96 - 1 := by
  constructor
  · intro h; rw [← page_bits,h,mask_nat]
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [page_bits,mask_nat,h])

/-- Build the lookup key by keeping the directory's owner bits and importing
    the token's suffix. This is keylet::nftokenPage, before the successor read. -/
def locate (page token : Word) := (page &&& ~~~mask) + (token &&& mask)

theorem locate_value (page token : Word) :
    (locate page token).toNat = 2^96 * owner page + slot token := by
  rw [locate,BitVec.toNat_add,account_bits,page_bits,Nat.mod_eq_of_lt]
  have := owner_lt page
  have := slot_lt token
  omega

theorem locate_parts (page token : Word) :
    owner (locate page token) = owner page ∧ slot (locate page token) = slot token := by
  unfold owner slot
  rw [locate_value,Nat.mul_add_div (by decide : 2^96 > 0),
    Nat.mul_add_mod_self_left,Nat.div_eq_of_lt (slot_lt token),Nat.mod_eq_of_lt (slot_lt token)]
  exact ⟨rfl,rfl⟩

def compareTokens (u v : Word) :=
  if u &&& mask != v &&& mask then decide (u &&& mask < v &&& mask) else decide (u < v)

def Earlier (u v : Word) := slot u < slot v ∨ (slot u = slot v ∧ u.toNat < v.toNat)

variable {u v w : Word}

theorem compare_iff : compareTokens u v = true ↔ Earlier u v := by
  have eq : u &&& mask = v &&& mask ↔ slot u = slot v := by
    constructor
    · intro h; rw [← page_bits,← page_bits,h]
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [page_bits,page_bits,h])
  unfold compareTokens Earlier
  simp only [bne_iff_ne,Ne,eq]
  split <;> simp only [decide_eq_true_eq,BitVec.lt_def,page_bits] <;> omega

theorem earlier_trans (hu : Earlier u v) (hv : Earlier v w) : Earlier u w := by
  unfold Earlier at *
  omega

theorem earlier_ne (h : Earlier u v) : u ≠ v := by
  rintro rfl
  simp [Earlier] at h

theorem earlier_trichotomy (u v : Word) : Earlier u v ∨ u = v ∨ Earlier v u := by
  by_cases h : u.toNat = v.toNat
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  unfold Earlier
  omega

theorem slot_mono (h : Earlier u v) : slot u ≤ slot v := by unfold Earlier at h; omega

theorem tie (eq : slot u = slot v) : Earlier u v ↔ owner u < owner v := by
  unfold Earlier
  have := decompose u
  have := decompose v
  omega

/-- The running comparator is initialized with the masked previous page
    key or the all-zero word, before the first token is compared. -/
def ascending : Word → List Word → Bool
  | _, [] => true
  | p, x :: xs => compareTokens p x && ascending x xs

theorem ascending_iff {xs : List Word} :
    ascending u xs = true ↔ (u :: xs).Pairwise Earlier := by
  induction xs generalizing u with
  | nil => simp [ascending]
  | cons x xs ih =>
    rw [ascending,Bool.and_eq_true,compare_iff,ih]
    constructor
    · rintro ⟨lt,tail⟩
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|hy
      · exact lt
      · exact earlier_trans lt ((List.pairwise_cons.mp tail).1 y hy)
    · intro h
      obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
      exact ⟨all x (by simp),tail⟩

theorem distinct {xs : List Word} (h : xs.Pairwise Earlier) : xs.Nodup :=
  h.imp earlier_ne

end XRPL.NFTLayout
