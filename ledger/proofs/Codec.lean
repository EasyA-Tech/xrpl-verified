import Std

/- XRPLF/rippled 3.5.0. Serializer.cpp and Serializer.h.
   A list of byte values is represented by naturals, with explicit byte checks.
   Lengths in this model are nonnegative. The suffix is never interpreted. -/
namespace XRPL.Codec

def vl (n : Nat) : List Nat :=
  if n ≤ 192 then [n]
  else if n ≤ 12480 then [193 + (n-193)/256, (n-193)%256]
  else if n ≤ 918744 then [241 + (n-12481)/65536, (n-12481)/256%256, (n-12481)%256]
  else []

def readVL : List Nat → Option (Nat × List Nat)
  | [] => none
  | a::tail =>
    if a ≤ 192 then some (a, tail)
    else if a ≤ 240 then
      match tail with
      | b::rest => if b < 256 then some (193 + (a-193)*256 + b, rest) else none
      | _ => none
    else if a ≤ 254 then
      match tail with
      | b::c::rest =>
        let n := 12481 + (a-241)*65536 + b*256 + c
        if b < 256 ∧ c < 256 ∧ n ≤ 918744 then some (n, rest) else none
      | _ => none
    else none

theorem vl_wellformed (n : Nat) (h : n ≤ 918744) :
    (∀ b ∈ vl n, b < 256) ∧ 1 ≤ (vl n).length ∧ (vl n).length ≤ 3 := by
  unfold vl
  (repeat' split) <;> simp <;> omega

theorem vl_roundtrip (n : Nat) (h : n ≤ 918744) (tail : List Nat) :
    readVL (vl n ++ tail) = some (n,tail) := by
  unfold vl
  (repeat' split) <;> simp [readVL] <;> (repeat' split) <;> simp <;> omega

theorem vl_canonical {bytes tail : List Nat} {n : Nat}
    (h : readVL bytes = some (n,tail)) : n ≤ 918744 ∧ bytes = vl n ++ tail := by
  cases bytes with
  | nil => simp [readVL] at h
  | cons a rest =>
    by_cases h1 : a ≤ 192
    · simp [readVL, h1] at h
      rcases h with ⟨rfl, rfl⟩
      simp [vl,h1]
      omega
    cases rest with
    | nil => simp [readVL,h1] at h
    | cons b rest =>
      by_cases h2 : a ≤ 240
      · simp [readVL,h1,h2] at h
        rcases h with ⟨hb,rfl,rfl⟩
        unfold vl
        (repeat' split) <;> simp <;> omega
      cases rest with
      | nil => simp [readVL,h1,h2] at h
      | cons c tail' =>
        simp [readVL,h1,h2] at h
        rcases h with ⟨ha, ⟨hb,hc,hmax⟩,rfl,rfl⟩
        unfold vl
        (repeat' split) <;> simp <;> omega

theorem vl_iff (bytes tail : List Nat) (n : Nat) :
    readVL bytes = some (n,tail) ↔ n ≤ 918744 ∧ bytes = vl n ++ tail := by
  refine ⟨vl_canonical, ?_⟩
  rintro ⟨h,rfl⟩
  exact vl_roundtrip n h tail

theorem vl_prefix_free {x y : Nat} (hx : x ≤ 918744) (hy : y ≤ 918744)
    {s t : List Nat} (eq : vl x ++ s = vl y ++ t) : x = y ∧ s = t := by
  have h := congrArg readVL eq
  simpa [vl_roundtrip x hx, vl_roundtrip y hy] using h

def field (t f : Nat) : List Nat :=
  if t < 16 then
    if f < 16 then [t*16+f] else [t*16,f]
  else if f < 16 then [f,t] else [0,t,f]

def extended (n : Nat) (xs : List Nat) : Option (Nat × List Nat) :=
  if n = 0 then
    match xs with
    | [] => none
    | x::tail => if 16 ≤ x ∧ x < 256 then some (x,tail) else none
  else some (n,xs)

def readField : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | b::xs => do
    guard (b < 256)
    let (t,ys) ← extended (b/16) xs
    let (f,tail) ← extended (b%16) ys
    return (t,f,tail)

def valid (t f : Nat) := 0 < t ∧ t < 256 ∧ 0 < f ∧ f < 256

theorem field_bytes (t f : Nat) (h : valid t f) : ∀ b ∈ field t f, b < 256 := by
  unfold valid at h
  unfold field
  (repeat' split) <;> simp <;> omega

theorem field_roundtrip (t f : Nat) (h : valid t f) (s : List Nat) :
    readField (field t f ++ s) = some (t,f,s) := by
  unfold valid at h
  unfold field
  (repeat' split) <;>
    simp [readField, extended, guard, show t*16/16 = t by omega,
      show t*16%16 = 0 by omega] <;> (repeat' split) <;> simp_all <;> omega

theorem extended_inv {n x : Nat} {xs tail : List Nat} (bound : n < 16)
    (h : extended n xs = some (x,tail)) :
    0 < x ∧ x < 256 ∧ n = (if x < 16 then x else 0) ∧
    xs = (if x < 16 then tail else x::tail) := by
  by_cases z : n = 0
  · cases xs with
    | nil => simp [extended,z] at h
    | cons a rest =>
      simp [extended,z] at h
      rcases h with ⟨⟨ha,hb⟩,rfl,rfl⟩
      simp [z,show ¬a<16 by omega]
      omega
  · simp [extended,z] at h
    rcases h with ⟨rfl,rfl⟩
    simp [bound]
    omega

theorem field_canonical {t f : Nat} {bs tail : List Nat}
    (h : readField bs = some (t,f,tail)) : valid t f ∧ bs = field t f ++ tail := by
  cases bs with
  | nil => simp [readField] at h
  | cons b xs =>
    by_cases small : b < 256
    · cases h1 : extended (b/16) xs with
      | none => simp [readField,guard,small,h1] at h
      | some pair =>
        obtain ⟨x,ys⟩ := pair
        cases h2 : extended (b%16) ys with
        | none => simp [readField,guard,small,h1,h2] at h
        | some pair =>
          obtain ⟨y,zs⟩ := pair
          simp [readField,guard,small,h1,h2] at h
          rcases h with ⟨rfl,rfl,rfl⟩
          obtain ⟨hx,hx',ex,rfl⟩ := extended_inv (by omega) h1
          obtain ⟨hy,hy',ey,rfl⟩ := extended_inv (by omega) h2
          refine ⟨⟨hx,hx',hy,hy'⟩,?_⟩
          by_cases xt : x < 16 <;> by_cases yf : y < 16 <;>
            simp [field,xt,yf] at ex ey ⊢ <;> omega
    · simp [readField,guard,small, failure, Alternative.failure] at h

theorem field_prefix_free {t f u g : Nat} (h : valid t f) (h' : valid u g)
    {s r : List Nat} (eq : field t f ++ s = field u g ++ r) :
    t = u ∧ f = g ∧ s = r := by
  have e := congrArg readField eq
  simpa [field_roundtrip t f h,field_roundtrip u g h'] using e

theorem framed_roundtrip (t f n : Nat) (h : valid t f) (hn : n ≤ 918744)
    (payload rest : List Nat) (size : payload.length = n) :
    (do
      let (a,b,xs) ← readField (field t f ++ (vl n ++ (payload ++ rest)))
      let (k,ys) ← readVL xs
      pure (a,b,ys.take k,ys.drop k)) = some (t,f,payload,rest) := by
  subst n
  simp [field_roundtrip t f h, vl_roundtrip _ hn]

#print axioms field_canonical
#print axioms vl_iff
#print axioms vl_prefix_free
#print axioms field_prefix_free
#print axioms framed_roundtrip
end XRPL.Codec
