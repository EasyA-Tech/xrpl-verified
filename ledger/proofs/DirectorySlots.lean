import CredRecord

/-! Finite groups of optional fixed-width fields. The proof keeps absent
    fields separate from present zero words and checks the next marker. -/
namespace XRPL.DirectorySlots
open OracleWire (Bytes)
open PaymentPacket (Reader bindR)
open CredRecord (maybeWord readMaybe maybe_read maybe_bytes)

abbrev Tag := Bytes × Nat
abbrev Cell := Tag × Option Nat

def format (xs : List Cell) := xs.map Prod.fst
def values (xs : List Cell) := xs.map Prod.snd
abbrev Fits (xs : List Cell) := ∀ c ∈ xs, c.2.getD 0 < 256 ^ c.1.2
abbrev Separated (a b : Bytes) := a.take b.length ≠ b.take a.length
abbrev Good (ts : List Tag) (endTag : Bytes) :=
  ts.Pairwise (fun x y => Separated x.1 y.1) ∧ ∀ t ∈ ts, if endTag = [] then t.1 ≠ [] else Separated t.1 endTag

def pack : List Cell → Bytes
  | [] => []
  | c::xs => maybeWord c.1.1 c.1.2 c.2 ++ pack xs

def parse : List Tag → Reader (List (Option Nat))
  | [] => fun bs => some ([],bs)
  | t::ts => bindR (readMaybe t.1 t.2) fun v =>
    bindR (parse ts) fun vs tail => some (v::vs,tail)

theorem later {a b : Bytes} (h : Separated a b) (t : Bytes) :
    (b ++ t).take a.length ≠ a := by
  intro bad
  apply h
  have x := congrArg (List.take b.length) bad
  rw [List.take_take,Nat.min_comm,← List.take_take,List.take_left] at x
  exact x.symm

theorem skip {a : Bytes} {xs : List Cell} (apart : ∀ c ∈ xs, Separated a c.1.1)
    {t : Bytes} (last : t.take a.length ≠ a) : (pack xs ++ t).take a.length ≠ a := by
  induction xs with
  | nil => exact last
  | cons c xs ih =>
    obtain ⟨hc,hx⟩ := List.forall_mem_cons.mp apart
    rw [pack,List.append_assoc]
    cases h : c.2 with
    | none => exact ih hx
    | some v =>
      rw [maybeWord,OracleWire.word,List.append_assoc]
      exact later hc _

theorem parse_ok {xs : List Cell} {marker : Bytes} (v : Fits xs)
    (tags : Good (format xs) marker) (t : Bytes) (done : marker = [] → t = []) :
    parse (format xs) (pack xs ++ (marker ++ t)) = some (values xs,marker ++ t) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨hc,hx⟩ := List.forall_mem_cons.mp v
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp tags.1
    obtain ⟨last,tail⟩ := List.forall_mem_cons.mp tags.2
    have apart : ∀ d ∈ xs, Separated c.1.1 d.1.1 :=
      fun d mem => head d.1 (List.mem_map.mpr ⟨d,mem,rfl⟩)
    have miss : (marker ++ t).take c.1.1.length ≠ c.1.1 := by
      by_cases h : marker = []
      · rw [if_pos h] at last
        rw [done h,h]
        simpa using Ne.symm last
      · rw [if_neg h] at last
        exact later last t
    have opt := maybe_read hc _ (skip apart miss)
    have read := ih hx ⟨rest,tail⟩
    change parse (c.1 :: format xs) (pack (c :: xs) ++ _) = some (c.2::values xs,_)
    simp only [pack,List.append_assoc,parse,bindR,opt,read]

theorem parse_end {xs : List Cell} (v : Fits xs) (tags : Good (format xs) []) :
    parse (format xs) (pack xs) = some (values xs,[]) := by
  simpa using parse_ok v tags [] (by simp)

theorem bytes {xs : List Cell} (h : ∀ t ∈ format xs, ∀ b ∈ t.1, b < 256) :
    ∀ b ∈ pack xs, b < 256 := by
  induction xs with
  | nil => simp [pack]
  | cons c xs ih =>
    obtain ⟨hc,hx⟩ := List.forall_mem_cons.mp h
    rw [pack,List.forall_mem_append]
    exact ⟨maybe_bytes hc _ _,ih hx⟩

end XRPL.DirectorySlots
