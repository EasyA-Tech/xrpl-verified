import Finality

/-! PREIMAGE-SHA-256 decoding and matching for the escrow gates.
    The SHA-256 function is an explicit parameter. -/
namespace XRPL.EscrowCondition
open SHAMap
abbrev Byte := Fin 256

/-- Decode one tag with its length, retaining the bytes after the length.
    The release's length-of-length ceiling is sizeof(size_t), here eight. -/
def header (tag : Byte) : Blob → Option (Nat × Blob)
  | t :: b :: rest =>
    if t ≠ tag then none
    else if b.val < 128 then some (b.val,rest)
    else
      let n := b.val - 128
      let len := Finality.number (rest.take n)
      if n = 0 ∨ n > 8 ∨ n > rest.length ∨ len = 0 then none
      else some (len,rest.drop n)
  | _ => none

def field (tag : Byte) (bs : Blob) : Option (Blob × Blob) := do
  let (n,xs) ← header tag bs
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

def single (tag : Byte) (bs : Blob) : Option Blob := do
  let (xs,rest) ← field tag bs
  if rest.isEmpty then some xs else none

def cost (xs : Blob) : Option Nat := do
  let bytes ← single 0x81 xs
  match bytes with
  | [] => none
  | b :: rest =>
    if b.val ≥ 128 ∨ 4 < rest.length ∨ (rest.length = 4 ∧ b.val ≠ 0) then none
    else
      let n := Finality.number bytes
      if n ≤ 128 then some n else none

def condition (bs : Blob) : Option (Blob × Nat) := do
  let outer ← single 0xa0 bs
  if outer.length > 128 then none else
    let (fp,rest) ← field 0x80 outer
    if fp.length ≠ 32 then none else
      let n ← cost rest
      some (fp,n)

def fulfillment (bs : Blob) : Option Blob := do
  let outer ← single 0xa0 bs
  if outer.length > 256 then none else
    let data ← single 0x80 outer
    if data.length ≤ 128 then some data else none

def byte (n : Nat) : Byte := ⟨n % 256, Nat.mod_lt _ (by decide)⟩

/-- Canonical writer only needs bodies up to 131 bytes. -/
def wrap (tag : Byte) (xs : Blob) : Blob :=
  if xs.length < 128 then tag :: byte xs.length :: xs
  else tag :: 0x81 :: byte xs.length :: xs

def costBytes (n : Nat) : Blob :=
  if n < 128 then [0x81,1,byte n] else [0x81,2,0,byte n]

def encode (fp : Digest) (n : Nat) : Blob :=
  wrap 0xa0 (wrap 0x80 (List.ofFn fp) ++ costBytes n)

def witness (xs : Blob) : Blob := wrap 0xa0 (wrap 0x80 xs)

theorem byte_ok {n : Nat} (small : n < 256) : (byte n).val = n := Nat.mod_eq_of_lt small

theorem header_wrap (t : Byte) (xs rest : Blob) (small : xs.length < 256) :
    header t (wrap t xs ++ rest) = some (xs.length,xs ++ rest) := by
  by_cases h : xs.length < 128
  · simp [wrap,h,header,byte_ok small]
  · have nonzero : xs.length ≠ 0 := by omega
    simp [wrap,h,header,Finality.number,byte_ok small,nonzero,show (129 : Byte).val = 129 from rfl]

theorem field_wrap (t : Byte) (xs rest : Blob) (small : xs.length < 256) :
    field t (wrap t xs ++ rest) = some (xs,rest) := by
  simp [field,header_wrap t xs rest small]

theorem single_wrap (t : Byte) (xs : Blob) (small : xs.length < 256) :
    single t (wrap t xs) = some xs := by
  have h := field_wrap t xs [] small
  rw [List.append_nil] at h
  simp [single,h]

theorem wrap_size (t : Byte) (xs : Blob) :
    (wrap t xs).length = xs.length + (if xs.length < 128 then 2 else 3) := by
  unfold wrap
  split <;> simp

theorem cost_encode {n : Nat} (bound : n ≤ 128) : cost (costBytes n) = some n := by
  by_cases h : n < 128
  · have small : n < 256 := by omega
    have field : single 0x81 (costBytes n) = some [byte n] := by
      rw [show costBytes n = wrap 0x81 [byte n] from by simp [costBytes,h,wrap,byte]]
      exact single_wrap _ _ (by simp)
    simp [cost,field,Finality.number,byte_ok small,Nat.not_le.mpr h,bound]
  · obtain rfl : n = 128 := by omega
    decide

theorem condition_encode (fp : Digest) {n : Nat} (bound : n ≤ 128) :
    condition (encode fp n) = some (List.ofFn fp,n) := by
  let body := wrap 0x80 (List.ofFn fp) ++ costBytes n
  have fit : body.length ≤ 128 := by
    simp [body,wrap_size,costBytes]
    split <;> simp
  have outer := single_wrap 0xa0 body (by omega)
  have inner := field_wrap 0x80 (List.ofFn fp) (costBytes n) (by simp)
  change condition (wrap 0xa0 body) = _
  simp only [condition,outer,Option.bind_eq_bind,Option.some_bind,Nat.not_lt.mpr fit,if_false]
  simp only [body,inner,Option.some_bind,List.length_ofFn,cost_encode bound]
  simp

theorem fulfillment_witness {xs : Blob} (bound : xs.length ≤ 128) :
    fulfillment (witness xs) = some xs := by
  have fit : (wrap 0x80 xs).length ≤ 131 := by rw [wrap_size]; split <;> omega
  simp [witness,fulfillment,single_wrap _ (wrap 0x80 xs) (by omega),
    single_wrap _ xs (by omega),show ¬ (wrap 0x80 xs).length > 256 by omega,bound]

theorem size_witness {xs : Blob} (bound : xs.length ≤ 128) : (witness xs).length ≤ 134 := by
  simp only [witness,wrap_size]
  split <;> split <;> omega

theorem fulfillment_length {bs xs : Blob} (h : fulfillment bs = some xs) : xs.length ≤ 128 := by
  simp only [fulfillment,Option.bind_eq_bind,Option.bind_eq_some] at h
  obtain ⟨body,_,h⟩ := h
  split at h
  · contradiction
  obtain ⟨data,_,h⟩ := Option.bind_eq_some.mp h
  split at h
  · exact Option.some.inj h ▸ by assumption
  contradiction

theorem cost_limit {bs : Blob} {n : Nat} (h : cost bs = some n) : n ≤ 128 := by
  simp only [cost,Option.bind_eq_bind,Option.bind_eq_some] at h
  obtain ⟨data,_,h⟩ := h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · exact Option.some.inj h ▸ by assumption
  contradiction

theorem condition_bounds {bs fp : Blob} {n : Nat} (h : condition bs = some (fp,n)) :
    fp.length = 32 ∧ n ≤ 128 := by
  simp only [condition,Option.bind_eq_bind,Option.bind_eq_some] at h
  obtain ⟨body,_,h⟩ := h
  split at h
  · contradiction
  obtain ⟨⟨a,b⟩,_,h⟩ := Option.bind_eq_some.mp h
  split at h
  · contradiction
  rename_i len
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some.mp h
  cases Option.some.inj h
  exact ⟨by simpa using len,cost_limit hc⟩

theorem encode_injective {i j : Nat} {fp fq : Digest} (hi : i ≤ 128) (hj : j ≤ 128)
    (same : encode fp i = encode fq j) : fp = fq ∧ i = j := by
  have eq := congrArg condition same
  rw [condition_encode _ hi,condition_encode _ hj] at eq
  exact ⟨ofFn_unique (congrArg Prod.fst (Option.some.inj eq)),congrArg Prod.snd (Option.some.inj eq)⟩

theorem witness_injective {xs ys : Blob} (hi : xs.length ≤ 128) (hj : ys.length ≤ 128)
    (same : witness xs = witness ys) : xs = ys := by
  have eq := congrArg fulfillment same
  rw [fulfillment_witness hi,fulfillment_witness hj] at eq
  exact Option.some.inj eq

def check (sha256 : Hash) (cb fb : Blob) : Bool :=
  match condition cb, fulfillment fb with
  | some (fp,n),some xs => fp == List.ofFn (sha256 xs) && n == xs.length
  | _,_ => false

theorem check_iff (h : Hash) (cb fb : Blob) :
    check h cb fb = true ↔ ∃ xs, fulfillment fb = some xs ∧
      condition cb = some (List.ofFn (h xs),xs.length) := by
  cases c : condition cb with
  | none => simp [check,c]
  | some p =>
    obtain ⟨fp,n⟩ := p
    cases f : fulfillment fb <;> simp [check,c,f]

theorem check_pair (h : Hash) {xs : Blob} (bound : xs.length ≤ 128) :
    check h (encode (h xs) xs.length) (witness xs) = true :=
  (check_iff ..).mpr ⟨xs,fulfillment_witness bound,condition_encode _ bound⟩

theorem match_pair (h : Hash) {fp : Digest} {n : Nat} {xs : Blob}
    (small : n ≤ 128) (bound : xs.length ≤ 128) :
    check h (encode fp n) (witness xs) = true ↔ fp = h xs ∧ n = xs.length := by
  rw [check_iff,fulfillment_witness bound,condition_encode _ small]
  simp only [Option.some.injEq,Prod.mk.injEq,exists_eq_left']
  exact and_congr ⟨ofFn_unique,congrArg List.ofFn⟩ Iff.rfl

theorem two_witnesses {h : Hash} {cb fb gb : Blob} (p : check h cb fb = true)
    (q : check h cb gb = true) :
    ∃ xs ys, fulfillment fb = some xs ∧ fulfillment gb = some ys ∧
      xs.length = ys.length ∧ h xs = h ys := by
  obtain ⟨xs,e,f⟩ := (check_iff ..).mp p
  obtain ⟨ys,g,k⟩ := (check_iff ..).mp q
  have eq := Option.some.inj (f.symm.trans k)
  exact ⟨xs,ys,e,g,congrArg Prod.snd eq,ofFn_unique (congrArg Prod.fst eq)⟩

/-- One absent or coherent cached result for the transaction's exact pair. -/
def coherent (h : Hash) (cb fb : Blob) (cached : Option Bool) : Prop :=
  ∀ value, cached = some value → value = check h cb fb

def refresh (h : Hash) (cb fb : Blob) (cached : Option Bool) : Bool :=
  cached.getD (check h cb fb)

theorem refresh_eq {h : Hash} {cb fb : Blob} {cached : Option Bool}
    (ok : coherent h cb fb cached) : refresh h cb fb cached = check h cb fb := by
  cases cached with
  | none => rfl
  | some b => exact ok b rfl

/-- Cleanup 3.5 tests malformed inputs after an invalid result. -/
def parseGate (cleanup : Bool) (verified : Bool) (cb fb : Blob) : Int :=
  if !verified && cleanup && ((condition cb).isNone || (fulfillment fb).isNone)
  then -299 else 0

theorem syntax_eq {h : Hash} {cb fb : Blob} {cached : Option Bool}
    (ok : coherent h cb fb cached) (cleanup : Bool) :
    parseGate cleanup (refresh h cb fb cached) cb fb = 0 ↔
      (cleanup = true → (condition cb).isSome = true ∧ (fulfillment fb).isSome = true) := by
  rw [refresh_eq ok]
  cases c : condition cb <;> cases f : fulfillment fb <;> cases cleanup <;>
    simp [parseGate,check,c,f]

def extra (base : Nat) (fb : Option Blob) : Nat :=
  match fb with
  | none => 0
  | some bs => base * (32 + bs.length / 16)

theorem fee_witness (base : Nat) {xs : Blob} (fit : xs.length ≤ 128) :
    32 * base ≤ extra base (some (witness xs)) ∧ extra base (some (witness xs)) ≤ 40 * base := by
  have len := size_witness fit
  simp only [extra,Nat.mul_comm base]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

#print axioms condition_encode
#print axioms fulfillment_witness
#print axioms match_pair
#print axioms syntax_eq

end XRPL.EscrowCondition
