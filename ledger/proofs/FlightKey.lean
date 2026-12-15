import CommonFlight

/-! Public key encoding rejection under fixCleanup3_5_0.
    The group operation and signature check are separate. -/
namespace XRPL.FlightKey

/-- PublicKey.h, kEd25519SmallOrderPoints, in declaration order. -/
def points : List (List Nat) := [
  [0xED,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00],
  [0xED,0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80],
  [0xED,0xEC,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,
   0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,
   0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0x7F],
  [0xED,0xEC,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,
   0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,
   0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF],
  [0xED,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00],
  [0xED,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
   0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x80],
  [0xED,0x26,0xE8,0x95,0x8F,0xC2,0xB2,0x27,0xB0,0x45,0xC3,
   0xF4,0x89,0xF2,0xEF,0x98,0xF0,0xD5,0xDF,0xAC,0x05,0xD3,
   0xC6,0x33,0x39,0xB1,0x38,0x02,0x88,0x6D,0x53,0xFC,0x05],
  [0xED,0xC7,0x17,0x6A,0x70,0x3D,0x4D,0xD8,0x4F,0xBA,0x3C,
   0x0B,0x76,0x0D,0x10,0x67,0x0F,0x2A,0x20,0x53,0xFA,0x2C,
   0x39,0xCC,0xC6,0x4E,0xC7,0xFD,0x77,0x92,0xAC,0x03,0x7A],
  [0xED,0x26,0xE8,0x95,0x8F,0xC2,0xB2,0x27,0xB0,0x45,0xC3,
   0xF4,0x89,0xF2,0xEF,0x98,0xF0,0xD5,0xDF,0xAC,0x05,0xD3,
   0xC6,0x33,0x39,0xB1,0x38,0x02,0x88,0x6D,0x53,0xFC,0x85],
  [0xED,0xC7,0x17,0x6A,0x70,0x3D,0x4D,0xD8,0x4F,0xBA,0x3C,
   0x0B,0x76,0x0D,0x10,0x67,0x0F,0x2A,0x20,0x53,0xFA,0x2C,
   0x39,0xCC,0xC6,0x4E,0xC7,0xFD,0x77,0x92,0xAC,0x03,0xFA]]

def primeBytes : List Nat := 0x7f :: List.replicate 30 0xff ++ [0xed]

def clearSign : List Nat → List Nat
  | [] => []
  | b :: bs => (b &&& 0x7f) :: bs

def before : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | _ :: _, [] | [], [] => false
  | a :: as', b :: bs => if a = b then before as' bs else decide (a < b)

def weak (key : List Nat) : Bool :=
  key.length == 33 && key.head? == some 0xed &&
  (points.contains key || !before (clearSign key.tail.reverse) primeBytes)

def be : List Nat → Nat
  | [] => 0
  | b :: bs => b * 256^bs.length + be bs

def Bytes (v : List Nat) := ∀ b ∈ v, b < 256

def Reduced (key : List Nat) := be key.tail.reverse % 2^255 < 2^255 - 19


theorem prime : primeBytes.length = 32 ∧ Bytes primeBytes ∧ be primeBytes = 2^255 - 19 := by
  unfold Bytes
  decide

set_option maxHeartbeats 400000 in
theorem table : points.length = 10 ∧ points.Nodup ∧
    ∀ k ∈ points, Bytes k ∧ k.length = 33 ∧ k.head? = some 0xed ∧ Reduced k := by
  unfold Bytes Reduced
  decide

theorem bounded {v : List Nat} (h : Bytes v) : be v < 256^v.length := by
  induction v with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨hb,hbs⟩ := List.forall_mem_cons.mp h
    rw [be,List.length_cons,Nat.pow_succ,Nat.mul_comm (256^_)]
    exact Nat.lt_of_lt_of_le
      (show b * 256^bs.length + be bs < (b+1) * 256^bs.length by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_lt_add_left (ih hbs) _)
      (Nat.mul_le_mul_right _ hb)

theorem different {a b : Nat} {x y : List Nat} (lt : a < b) (hx : Bytes x)
    (len : x.length = y.length) : be (a::x) < be (b::y) := by
  rw [be,be,← len]
  exact Nat.lt_of_lt_of_le
    (show a * 256^x.length + be x < (a+1) * 256^x.length by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_lt_add_left (bounded hx) _)
    (Nat.le_trans (Nat.mul_le_mul_right _ lt) (Nat.le_add_right ..))

theorem before_iff {x y : List Nat} (hx : Bytes x) (hy : Bytes y)
    (len : x.length = y.length) : before x y = true ↔ be x < be y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [before,be]
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      obtain ⟨_,xt⟩ := List.forall_mem_cons.mp hx
      obtain ⟨_,yt⟩ := List.forall_mem_cons.mp hy
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases ab : a = b
      · subst b
        rw [before,if_pos rfl,be,be,ih (y := y) xt yt len,len,Nat.add_lt_add_iff_left]
      · by_cases lt : a < b
        · simp [before,ab,lt,different lt xt len]
        · have opp := different (show b < a by omega) yt len.symm
          simp [before,ab,lt,Nat.not_lt_of_ge (Nat.le_of_lt opp)]



theorem masked {x : List Nat} (hx : Bytes x) (len : x.length = 32) :
    Bytes (clearSign x) ∧ (clearSign x).length = 32 ∧ be (clearSign x) = be x % 2^255 := by
  cases x with
  | nil => contradiction
  | cons b xs =>
    obtain ⟨_,tail⟩ := List.forall_mem_cons.mp hx
    have l : xs.length = 31 := Nat.succ.inj len
    have bound := bounded tail
    rw [l] at bound
    have m : b &&& 0x7f = b % 128 := Nat.and_two_pow_sub_one_eq_mod b 7
    simp only [clearSign,m,be,List.length_cons,l]
    exact ⟨List.forall_mem_cons.mpr ⟨by omega,tail⟩,trivial,by omega⟩

theorem y_lt {key : List Nat} (hx : Bytes key) (len : key.length = 33) :
    before (clearSign key.tail.reverse) primeBytes = true ↔ Reduced key := by
  have ht : Bytes key.tail.reverse := by
    intro a ha
    exact hx a (List.mem_of_mem_tail (List.mem_reverse.mp ha))
  obtain ⟨h,l,v⟩ := masked ht (by simp [len])
  rw [before_iff h prime.2.1 (l.trans prime.1.symm),v,prime.2.2]
  rfl

theorem weak_iff {key : List Nat} (hx : Bytes key) : weak key = true ↔
    key.length = 33 ∧ key.head? = some 0xed ∧ (key ∈ points ∨ ¬Reduced key) := by
  by_cases len : key.length = 33
  · simp [weak,len,← y_lt hx len]
  · simp [weak,len]

theorem listed {key : List Nat} (h : key ∈ points) : weak key = true := by
  obtain ⟨b,l,p,_⟩ := table.2.2 key h
  exact (weak_iff b).mpr ⟨l,p,.inl h⟩

theorem secp {key : List Nat} (h : key.head? = some 2 ∨ key.head? = some 3) :
    weak key = false := by
  rcases h with h|h <;> simp [weak,h]

theorem acceptable {key : List Nat} (hx : Bytes key) (shape : PaymentPacket.keyOK key = true) :
    weak key = false ↔ (key.head? = some 0xed → key ∉ points ∧ Reduced key) := by
  have len : key.length = 33 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp shape).1
  rw [← Bool.not_eq_true,weak_iff hx]
  simp [len]

theorem payment {p : PaymentPacket.Packet} (valid : PaymentPacket.Valid p)
    (network : Nat) (zeroID cleanup32 cleanup35 : Bool) (verdict : CommonFlight.Validity)
    (specific : Int) :
    CommonFlight.invoke (CommonFlight.paymentCtx network cleanup32 cleanup35 weak verdict)
      (CommonFlight.paymentTx p zeroID) specific = 0 ↔
    network ≤ 1024 ∧ zeroID = false ∧
      (cleanup35 = true → p.key.head? = some 0xed → p.key ∉ points ∧ Reduced p.key) ∧
      specific = 0 ∧ verdict ≠ .sigBad := by
  rw [CommonFlight.invoke_payment_iff valid,acceptable valid.key.bytes valid.key.ok]

#print axioms table
#print axioms weak_iff
#print axioms payment


end XRPL.FlightKey
