import Catalog
import Codec

/-! Field identifiers in the extracted XRPL 3.5.0 transaction and ledger-entry
schemas. A sequence below is a projection of headers alone. Actual field data
is left as an arbitrary suffix in the individual-header theorems. -/
namespace XRPL.Wire

open Catalog Codec

def header (code : Nat) := field (code / 65536) (code % 65536)

def readHeader (bytes : List Nat) : Option (Nat × List Nat) := do
  let (t, f, rest) ← readField bytes
  return (65536 * t + f, rest)

theorem valid_parts {c : Nat} (h : encodable c = true) :
    valid (c / 65536) (c % 65536) := by
  simpa only [encodable, decide_eq_true_eq, valid] using h

theorem header_roundtrip {c : Nat} (h : encodable c = true) (tail : List Nat) :
    readHeader (header c ++ tail) = some (c, tail) := by
  simp [readHeader, header, field_roundtrip _ _ (valid_parts h), Nat.div_add_mod]

theorem header_iff (c : Nat) (bytes tail : List Nat) :
    readHeader bytes = some (c, tail) ↔
    encodable c = true ∧ bytes = header c ++ tail := by
  constructor
  · intro h
    cases hf : readField bytes with
    | none => simp [readHeader, hf] at h
    | some pair =>
      obtain ⟨t, f, rest⟩ := pair
      obtain ⟨hv, hb⟩ := field_canonical hf
      simp [readHeader, hf] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold valid at hv
      have ht : (65536 * t + f) / 65536 = t := by omega
      have hn : (65536 * t + f) % 65536 = f := by omega
      simp only [encodable, decide_eq_true_eq, header, ht, hn]
      exact ⟨hv, hb⟩
  · rintro ⟨h, rfl⟩
    exact header_roundtrip h tail

theorem schema_field {xs : List Nat} (hx : xs ∈ formats) {c : Nat} (hc : c ∈ xs)
    (tail : List Nat) :
    (∀ b ∈ header c, b < 256) ∧ 1 ≤ (header c).length ∧ (header c).length ≤ 3 ∧
    readHeader (header c ++ tail) = some (c, tail) := by
  have h := (schema_safety.2 xs hx).2 c hc
  refine ⟨field_bytes _ _ (valid_parts h), ?_, ?_, header_roundtrip h tail⟩
  all_goals unfold header field; (repeat' split) <;> simp

theorem cross_schema_prefix {xs ys : List Nat} (hx : xs ∈ formats) (hy : ys ∈ formats)
    {a b : Nat} (ha : a ∈ xs) (hb : b ∈ ys) {s t : List Nat}
    (e : header a ++ s = header b ++ t) : a = b ∧ s = t := by
  have h := congrArg readHeader e
  rw [(schema_field hx ha s).2.2.2, (schema_field hy hb t).2.2.2] at h
  exact Prod.mk.inj (Option.some.inj h)

theorem distinct_headers {xs : List Nat} (hn : xs.Nodup)
    (hv : ∀ c ∈ xs, encodable c = true) : (xs.map header).Nodup := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_, ih tail (fun d hd => hv d (.tail _ hd))⟩
    intro he
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp he
    have h := header_roundtrip (hv d (.tail _ hd)) []
    rw [eq, header_roundtrip (hv c (.head _))] at h
    have same := (Prod.mk.inj (Option.some.inj h)).1
    exact no (same.symm ▸ hd)

theorem schema_distinct {xs : List Nat} (hx : xs ∈ formats) : (xs.map header).Nodup :=
  distinct_headers (schema_safety.2 xs hx).1 (schema_safety.2 xs hx).2

theorem selected_distinct {xs picked : List Nat} (hx : xs ∈ formats)
    (hp : picked.Sublist xs) : (picked.map header).Nodup :=
  (hp.map header).nodup (schema_distinct hx)

def headers : List Nat → List Nat
  | [] => []
  | c :: cs => header c ++ headers cs

def readHeaders : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bytes => some ([], bytes)
  | n+1, bytes => do
    let (c, rest) ← readHeader bytes
    let (cs, tail) ← readHeaders n rest
    return (c :: cs, tail)

theorem headers_roundtrip {xs : List Nat} (hv : ∀ c ∈ xs, encodable c = true)
    (tail : List Nat) : readHeaders xs.length (headers xs ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have h := hv c (.head _)
    have h' := ih (fun d hd => hv d (.tail _ hd))
    simp [headers, readHeaders, List.append_assoc, header_roundtrip h, h']

theorem selected_roundtrip {xs picked : List Nat} (hx : xs ∈ formats)
    (hp : picked.Sublist xs) (tail : List Nat) :
    readHeaders picked.length (headers picked ++ tail) = some (picked, tail) :=
  headers_roundtrip (fun c hc => (schema_safety.2 xs hx).2 c (hp.subset hc)) tail

theorem selected_prefix {xs ys left right : List Nat}
    (hx : xs ∈ formats) (hy : ys ∈ formats)
    (hl : left.Sublist xs) (hr : right.Sublist ys) (count : left.length = right.length)
    {s t : List Nat} (e : headers left ++ s = headers right ++ t) :
    left = right ∧ s = t := by
  have h := selected_roundtrip hx hl s
  rw [count, e, selected_roundtrip hy hr t] at h
  exact Prod.mk.inj (Option.some.inj h.symm)


theorem headers_injective {xs ys : List Nat} (hx : ∀ c ∈ xs, encodable c = true)
    (hy : ∀ c ∈ ys, encodable c = true) (h : headers xs = headers ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have he := header_roundtrip (hy y (.head _)) (headers ys)
      change [] = header y ++ headers ys at h
      rw [← h] at he
      contradiction
  | cons x xs ih =>
    have he := header_roundtrip (hx x (.head _)) (headers xs)
    change readHeader (headers (x :: xs)) = _ at he
    rw [h] at he
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [headers, header_roundtrip (hy y (.head _))] at he
      obtain ⟨e, h'⟩ := Prod.mk.inj (Option.some.inj he)
      rw [e, ih (fun d hd => hx d (.tail _ hd)) (fun d hd => hy d (.tail _ hd)) h'.symm]

theorem selected_injective {xs ys left right : List Nat}
    (hx : xs ∈ formats) (hy : ys ∈ formats)
    (hl : left.Sublist xs) (hr : right.Sublist ys)
    (e : headers left = headers right) : left = right :=
  headers_injective (fun c hc => (schema_safety.2 xs hx).2 c (hl.subset hc))
    (fun c hc => (schema_safety.2 ys hy).2 c (hr.subset hc)) e

theorem registry_distinct :
    ((codes.filter encodable).map header).length = 364 ∧
    ((codes.filter encodable).map header).Nodup := by
  refine ⟨?_, distinct_headers (List.filter_sublist.nodup codes_unique) ?_⟩
  · rw [List.length_map]
    exact catalog_bounds.2.2.2.2.2
  · intro c hc
    exact (List.mem_filter.mp hc).2

#print axioms header_iff
#print axioms schema_field
#print axioms cross_schema_prefix
#print axioms schema_distinct
#print axioms selected_distinct
#print axioms selected_roundtrip
#print axioms selected_prefix
#print axioms selected_injective
#print axioms registry_distinct

end XRPL.Wire
