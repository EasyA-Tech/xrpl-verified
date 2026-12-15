import FlightKey

/-! Canonical encodings accepted before the underlying signature
    library is called. Bounds refer to byte inputs. -/
namespace XRPL.SignatureEncoding
open FlightKey (Bytes before be)

def order : List Nat :=
  [0x10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0x14,0xde,0xf9,0xde,0xa2,0xf7,0x9c,0xd6,0x58,0x12,0x63,0x1a,0x5c,0xf5,0xd3,0xed]

def ed (sig : List Nat) : Bool :=
  sig.length == 64 && before (sig.drop 32).reverse order

def groupOrder : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def positive : List Nat → Bool
  | [] => false
  | a :: rest =>
    (a &&& 0x80) == 0 && (a != 0 || rest.head?.any fun b => (b &&& 0x80) != 0)

def part : List Nat → Option (List Nat × List Nat)
  | 2 :: n :: bs =>
    if n ≤ bs.length ∧ 1 ≤ n ∧ n ≤ 33 ∧ positive (bs.take n) = true
    then some (bs.take n,bs.drop n) else none
  | _ => none

def parse : List Nat → Option (List Nat × List Nat)
  | 0x30 :: n :: bs => do
    if n ≠ bs.length ∨ n < 6 ∨ 70 < n then none else
    let (r,rest) ← part bs
    let (s,last) ← part rest
    if last.isEmpty then some (r,s) else none
  | _ => none

def classify (sig : List Nat) : Nat :=
  match parse sig with
  | none => 0
  | some (r,s) =>
    if be r ≥ groupOrder ∨ be s ≥ groupOrder then 0
    else if be s > groupOrder - be s then 1 else 2

def passes (key sig : List Nat) : Bool :=
  PaymentPacket.keyOK key &&
    (if key.head? == some 0xed then ed sig else classify sig == 2)

theorem order_value : order.length = 32 ∧ Bytes order ∧
    be order = 2^252 + 27742317777372353535851937790883648493 := by
  unfold Bytes
  decide

variable {sig r s tail : List Nat}

theorem ed_iff (bytes : Bytes sig) : ed sig = true ↔
    sig.length = 64 ∧ be (sig.drop 32).reverse < 2^252 + 27742317777372353535851937790883648493 := by
  have hb : Bytes (sig.drop 32).reverse := by
    intro b mem
    exact bytes b (List.mem_of_mem_drop (List.mem_reverse.mp mem))
  rw [ed,Bool.and_eq_true,beq_iff_eq,← order_value.2.2]
  exact and_congr_right fun len =>
    FlightKey.before_iff hb order_value.2.1 (by simp [order_value.1,len])

def component (xs : List Nat) := 2 :: xs.length :: xs

def Correct (xs : List Nat) := 1 ≤ xs.length ∧ xs.length ≤ 33 ∧ positive xs = true

def sequence (r s : List Nat) :=
  let body := component r ++ component s
  0x30 :: body.length :: body

theorem part_iff :
    part sig = some (r,tail) ↔ Correct r ∧ sig = component r ++ tail := by
  constructor
  · intro ok
    unfold part at ok
    split at ok
    · rename_i n bs
      split at ok
      · rename_i valid
        cases ok
        simp [Correct,component,List.length_take,Nat.min_eq_left valid.1,
          valid.2.1,valid.2.2.1,valid.2.2.2]
      contradiction
    contradiction
  rintro ⟨⟨lo,hi,first⟩,rfl⟩
  simp [part,component,lo,hi,first]

theorem parse_iff :
    parse sig = some (r,s) ↔ Correct r ∧ Correct s ∧ sig = sequence r s := by
  constructor
  · intro hit
    unfold parse at hit
    split at hit
    · rename_i n bs
      split at hit
      · contradiction
      rename_i bounds
      simp only [Option.bind_eq_bind,Option.bind_eq_some] at hit
      obtain ⟨⟨x,rest⟩,h,⟨y,last⟩,g,ok⟩ := hit
      split at ok
      · rename_i empty
        cases ok
        obtain ⟨a,rfl⟩ := part_iff.mp h
        obtain ⟨b,rfl⟩ := part_iff.mp g
        simp at empty
        subst last
        refine ⟨a,b,?_⟩
        simp [sequence] at bounds ⊢
        omega
      contradiction
    contradiction
  rintro ⟨hr,hs,rfl⟩
  have lim : 6 ≤ (component r ++ component s).length ∧
      (component r ++ component s).length ≤ 70 := by
    have a := hr.1
    have b := hr.2.1
    have c := hs.1
    have d := hs.2.1
    simp [component]
    omega
  have first : part (component r ++ component s) = some (r,component s) :=
    part_iff.mpr ⟨hr,rfl⟩
  have second : part (component s) = some (s,[]) := part_iff.mpr ⟨hs,by simp⟩
  simp only [sequence,parse,ne_eq,not_true_eq_false,Nat.not_lt.mpr lim.1,
    Nat.not_lt.mpr lim.2,or_self,if_false,first,Option.bind_eq_bind,Option.some_bind,second]
  rfl

theorem header {a : Nat} (byte : a < 256) : a &&& 0x80 = 0 ↔ a < 128 := by
  have m : a &&& (2^7 - 1) = a % 128 := Nat.and_two_pow_sub_one_eq_mod a 7
  have h : a &&& (2^8 - 1) = a % 256 := Nat.and_two_pow_sub_one_eq_mod a 8
  have e : a &&& 127 ||| a &&& 128 = a := by
    rw [← Nat.and_or_distrib_left,show 127 ||| 128 = 2^8-1 by decide,h,Nat.mod_eq_of_lt byte]
  constructor
  · intro zero
    rw [zero,Nat.or_zero] at e
    change a &&& 127 = a % 128 at m
    omega
  intro less
  have e' : a &&& 127 = a := m.trans (Nat.mod_eq_of_lt less)
  calc
    _ = (a &&& 127) &&& 128 := by rw [e']
    _ = 0 := by rw [Nat.and_assoc,show 127 &&& 128 = 0 by decide,Nat.and_zero]

theorem upper {a : Nat} {xs : List Nat} (byte : Bytes (a::xs))
    (ok : positive (a::xs) = true) : be (a::xs) < 128 * 256^xs.length := by
  obtain ⟨b,rest⟩ := List.forall_mem_cons.mp byte
  have first := (header b).mp (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ok).1)
  exact Nat.lt_of_lt_of_le (FlightKey.different (y := List.replicate xs.length 0) first rest
    (by simp)) (by
      have z : ∀ n, be (List.replicate n 0) = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ,be,ih]
      simp [be,z])

theorem lower {a b : Nat} {xs : List Nat} (byte : Bytes (a::b::xs))
    (ok : positive (a::b::xs) = true) : 128 * 256^xs.length ≤ be (a::b::xs) := by
  by_cases h : a = 0
  · subst a
    have bt := (List.forall_mem_cons.mp (List.forall_mem_cons.mp byte).2).1
    have lower : 128 ≤ b := by
      simp [positive,header bt] at ok
      exact ok
    simp only [be,Nat.zero_mul,Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lower) (Nat.le_add_right ..)
  have m := Nat.mul_le_mul_right (256^(b::xs).length) (show 1 ≤ a by omega)
  rw [Nat.one_mul,List.length_cons,Nat.pow_succ] at m
  rw [be,List.length_cons,Nat.pow_succ]
  omega

theorem nonzero (byte : Bytes r) (ok : Correct r) : 0 < be r := by
  rcases r with _|⟨a,_|⟨b,xs⟩⟩
  · exact False.elim (by have := ok.1; simp at this)
  · have pos := ok.2.2
    simp [positive] at pos
    simp [be]
    omega
  have pos := lower byte ok.2.2
  have nz : 0 < 256^xs.length := Nat.pow_pos (by decide)
  omega

theorem shorter (br : Bytes r) (bs : Bytes s) (hr : Correct r) (hs : Correct s)
    (len : r.length < s.length) : be r < be s := by
  rcases r with _|⟨a,xs⟩
  · exact False.elim (by have := hr.1; simp at this)
  rcases s with _|⟨b,_|⟨c,ys⟩⟩
  · simp at len
  · simp at len
  have m : xs.length ≤ ys.length := by simp at len; omega
  exact Nat.lt_of_lt_of_le (upper br hr.2.2) (Nat.le_trans
    (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by decide) m)) (lower bs hs.2.2))

theorem same_length (br : Bytes r) (bs : Bytes s) (len : r.length = s.length)
    (eq : be r = be s) : r = s := by
  induction r generalizing s with
  | nil => cases s <;> simp_all
  | cons a xs ih =>
    cases s with
    | nil => contradiction
    | cons b ys =>
      have lt := (List.forall_mem_cons.mp br).2
      have rt := (List.forall_mem_cons.mp bs).2
      have lengths := Nat.succ.inj len
      have same : a = b := by
        by_cases l : a < b
        · exact False.elim (Nat.ne_of_lt (FlightKey.different l lt lengths) eq)
        by_cases g : b < a
        · exact False.elim (Nat.ne_of_lt (FlightKey.different g rt lengths.symm) eq.symm)
        omega
      subst b
      rw [be,be,lengths,Nat.add_left_cancel_iff] at eq
      rw [ih lt rt lengths eq]

theorem unique (br : Bytes r) (bs : Bytes s) (hr : Correct r) (hs : Correct s)
    (eq : be r = be s) : r = s := by
  apply same_length br bs _ eq
  have left : ¬r.length < s.length := fun h => Nat.ne_of_lt (shorter br bs hr hs h) eq
  have right : ¬s.length < r.length := fun h => Nat.ne_of_lt (shorter bs br hs hr h) eq.symm
  omega

theorem decoded_bytes (all : Bytes sig) (found : parse sig = some (r,s)) :
    Bytes r ∧ Bytes s := by
  obtain ⟨_,_,rfl⟩ := parse_iff.mp found
  constructor
  · exact fun b mem => all b (by simp [sequence,component,mem])
  exact fun b mem => all b (by simp [sequence,component,mem])

set_option exponentiation.threshold 264 in
theorem numeric_bounds (all : Bytes sig) (found : parse sig = some (r,s)) :
    (0 < be r ∧ be r < 2^264) ∧ (0 < be s ∧ be s < 2^264) := by
  obtain ⟨br,bs⟩ := decoded_bytes all found
  obtain ⟨hr,hs,_⟩ := parse_iff.mp found
  have bound (xs : List Nat) (h : Bytes xs) (form : Correct xs) :
      0 < be xs ∧ be xs < 2^264 :=
    ⟨nonzero h form,Nat.lt_of_lt_of_le (FlightKey.bounded h)
      (show 256^xs.length ≤ 256^33 from Nat.pow_le_pow_right (by decide) form.2.1)⟩
  exact ⟨bound r br hr,bound s bs hs⟩

def Full (sig : List Nat) : Prop :=
  ∃ r s, parse sig = some (r,s) ∧ be r < groupOrder ∧ 2 * be s ≤ groupOrder

theorem full_iff : classify sig = 2 ↔ Full sig := by
  unfold classify Full
  cases h : parse sig with
  | none => simp
  | some out =>
    obtain ⟨x,y⟩ := out
    have e : (∃ r s, some (x,y) = some (r,s) ∧ be r < groupOrder ∧ 2 * be s ≤ groupOrder) ↔
        be x < groupOrder ∧ 2 * be y ≤ groupOrder := by
      constructor
      · rintro ⟨r,s,eq,rest⟩
        cases eq
        exact rest
      exact fun h => ⟨_,_,rfl,h⟩
    rw [e]
    clear e
    dsimp only
    have positiveOrder : groupOrder > 1 := by decide
    split
    · omega
    split <;> omega

theorem canonical_unique {a b r' s' : List Nat}
    (ba : Bytes a) (bb : Bytes b)
    (left : parse a = some (r,s)) (right : parse b = some (r',s'))
    (er : be r = be r') (es : be s = be s') : a = b := by
  obtain ⟨bx,by'⟩ := decoded_bytes ba left
  obtain ⟨bx',by''⟩ := decoded_bytes bb right
  obtain ⟨x,y,rfl⟩ := parse_iff.mp left
  obtain ⟨x',y',rfl⟩ := parse_iff.mp right
  rw [unique bx bx' x x' er,unique by' by'' y y' es]

end XRPL.SignatureEncoding
