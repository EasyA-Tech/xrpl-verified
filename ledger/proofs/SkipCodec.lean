import SkipEntry
import TreeUpdate

/-! Executable canonical LedgerHashes reader. Every successful field parse
    fixes the consumed bytes. The final vector must exhaust the input. -/
namespace XRPL.SkipCodec
open SHAMap
open SkipEntry (Row Valid vector)

def peel (hdr bs : Blob) : Option Blob :=
  if bs.take hdr.length = hdr then some (bs.drop hdr.length) else none

def readLast (bs : Blob) : Option (Nat × Blob) :=
  (NativeWire.getBE 4 (bs.map Fin.val)).map (fun p => (p.1,TxMap.bytes p.2))

def unframe (bs : Blob) : Option Blob := do
  let (n,data) ← Codec.readVL (bs.map Fin.val)
  if data.length = n then some (TxMap.bytes data) else none

def chunk (bs : Blob) : Digest := fun i => bs[i.val]?.getD 0

def chunks : Nat → Blob → List Digest
  | 0,_ => []
  | n+1,bs => chunk bs :: chunks n (bs.drop 32)

def hashes (bs : Blob) : Option (List Digest) := do
  let data ← unframe bs
  if data.length % 32 = 0 ∧ 0 < data.length ∧ data.length ≤ 8192 then
    some (chunks (data.length/32) data)
  else none

def header : Blob := [0x11,0,0x68,0x22,0,0,0,0,0x20,0x1b]

def decode (bs : Blob) : Option Row := do
  let rest ← peel header bs
  let (n,suffix) ← readLast rest
  let body ← peel [0x02,0x13] suffix
  let hs ← hashes body
  some ⟨n,hs⟩

def fetch (t : Tree) (k : Key) : Option (Option Row) :=
  match TreeUpdate.get t k with
  | none => some none
  | some bs => (decode bs).map some

variable {bs hdr tail data : Blob} {n : Nat} {xs : List Digest}
  {t : Tree} {k : Key} {r : Row} {old : Option Row}

theorem peel_iff : peel hdr bs = some tail ↔ bs = hdr ++ tail := by
  constructor
  · unfold peel
    split
    · rename_i eq
      intro ok
      have complete := List.take_append_drop hdr.length bs
      rw [eq,Option.some.inj ok] at complete
      exact complete.symm
    · simp
  rintro rfl
  simp [peel]

theorem be_bytes (width value : Nat) :
    TxMap.bytes (NativeWire.putBE width value) = Finality.be width value := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    rw [NativeWire.putBE,Finality.be]
    have append (xs ys : List Nat) :
        TxMap.bytes (xs ++ ys) = TxMap.bytes xs ++ TxMap.bytes ys := List.map_append
    rw [append,ih]
    congr 1
    simp [TxMap.bytes]

theorem readLast_iff : readLast bs = some (n,tail) ↔ n < 2^32 ∧
    bs = Finality.be 4 n ++ tail := by
  constructor
  · intro ok
    obtain ⟨⟨m,rest⟩,read,eq⟩ := Option.map_eq_some.mp ok
    cases eq
    obtain ⟨bound,layout⟩ := (NativeWire.getBE_iff ..).mp read
    have same := congrArg TxMap.bytes layout
    rw [Metadata.bytes_values] at same
    refine ⟨bound,?_⟩
    rw [same,← be_bytes]
    exact List.map_append
  rintro ⟨bound,rfl⟩
  have fit : n < 256^4 := bound
  simp only [readLast,← be_bytes,List.map_append,
    TxMap.bytes_exact (NativeWire.putBE_bytes _ _),NativeWire.getBE_roundtrip _ _ fit,
    Option.map_some,Metadata.bytes_values]
  change some (n,TxMap.bytes (tail.map Fin.val)) = some (n,tail)
  rw [Metadata.bytes_values]

theorem unframe_iff : unframe bs = some data ↔
    data.length ≤ 918744 ∧ bs = TxMap.frame data := by
  constructor
  · intro ok
    simp only [unframe,Option.bind_eq_bind,Option.bind_eq_some] at ok
    obtain ⟨⟨size,body⟩,parse,eq⟩ := ok
    split at eq
    · rename_i len
      obtain rfl := Option.some.inj eq
      obtain ⟨bound,layout⟩ := Codec.vl_canonical parse
      have same := congrArg TxMap.bytes layout
      rw [Metadata.bytes_values] at same
      have width : (TxMap.bytes body).length = size := by simpa [TxMap.bytes] using len
      rw [width]
      refine ⟨bound,?_⟩
      rw [same,TxMap.frame,width]
      exact List.map_append
    · contradiction
  rintro ⟨bound,rfl⟩
  simp [unframe,TxMap.frame,TxMap.bytes_exact (Codec.vl_wellformed _ bound).1,
    Codec.vl_roundtrip _ bound,Metadata.bytes_values]

theorem chunks_count (n : Nat) (bs : Blob) : (chunks n bs).length = n := by
  induction n generalizing bs <;> simp [chunks, *]

theorem chunk_exact (size : 32 ≤ bs.length) : List.ofFn (chunk bs) = bs.take 32 := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left size]
  intro i left right
  have h : i < bs.length := by simp at right; omega
  rw [List.getElem_ofFn,List.getElem_take]
  simp [chunk,List.getElem?_eq_getElem h]

theorem vector_chunks (size : bs.length = n * 32) : vector (chunks n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have empty : bs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty]
    rfl
  | succ n ih =>
    have tail := ih (bs := bs.drop 32) (by rw [List.length_drop]; omega)
    rw [chunks]
    change List.ofFn (chunk bs) ++ vector (chunks n (bs.drop 32)) = bs
    rw [tail,chunk_exact (by omega),List.take_append_drop]

theorem chunks_vector (xs : List Digest) : chunks xs.length (vector xs) = xs := by
  apply SkipEntry.vector_injective
  exact vector_chunks (SkipEntry.vector_length _)

theorem hashes_iff : hashes bs = some xs ↔
    0 < xs.length ∧ xs.length ≤ 256 ∧ bs = TxMap.frame (vector xs) := by
  constructor
  · intro ok
    simp only [hashes,Option.bind_eq_bind,Option.bind_eq_some,unframe_iff] at ok
    obtain ⟨body,⟨_,rfl⟩,eq⟩ := ok
    split at eq
    · rename_i bounds
      obtain rfl := Option.some.inj eq
      have full : body.length = body.length/32*32 := by omega
      rw [chunks_count,vector_chunks full]
      exact ⟨by omega,by omega,rfl⟩
    · contradiction
  rintro ⟨pos,limit,rfl⟩
  have size := SkipEntry.vector_length xs
  have fits : (vector xs).length ≤ 918744 := by omega
  have framed : unframe (TxMap.frame (vector xs)) = some (vector xs) := unframe_iff.mpr ⟨fits,rfl⟩
  have valid : (vector xs).length % 32 = 0 ∧ 0 < (vector xs).length ∧
      (vector xs).length ≤ 8192 := by omega
  simp only [hashes,framed,Option.bind_eq_bind,Option.some_bind,if_pos valid,
    show (vector xs).length/32 = xs.length by omega,chunks_vector]

theorem decode_iff : decode bs = some r ↔ Valid r ∧ bs = SkipEntry.encode r := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some,peel_iff]
  constructor
  · rintro ⟨rest,rfl,⟨last,tail⟩,read,body,head,values,vec,eq⟩
    cases eq
    obtain ⟨width,rfl⟩ := readLast_iff.mp read
    obtain ⟨lo,hi,rfl⟩ := hashes_iff.mp vec
    change tail = _ at head
    subst tail
    exact ⟨⟨width,lo,hi⟩,rfl⟩
  rintro ⟨v,rfl⟩
  let body := TxMap.frame (vector r.hashes)
  let tail := [0x02,0x13] ++ body
  exact ⟨_,rfl,(r.last,tail),readLast_iff.mpr ⟨v.1,rfl⟩,body,rfl,r.hashes,
    hashes_iff.mpr ⟨v.2.1,v.2.2,rfl⟩,rfl⟩

theorem decode_encode (v : Valid r) : decode (SkipEntry.encode r) = some r :=
  decode_iff.mpr ⟨v,rfl⟩

theorem fetch_iff : fetch t k = some old ↔
    (∀ r, old = some r → Valid r) ∧ lookup k 0 t = old.map SkipEntry.encode := by
  rw [fetch,TreeUpdate.get_eq]
  cases hit : lookup k 0 t with
  | none => cases old <;> simp
  | some data =>
    cases old with
    | none => simp [Option.map_eq_some]
    | some value => simp [Option.map_eq_some,decode_iff]

theorem fetch_absent : fetch t k = some none ↔ lookup k 0 t = none := by simp [fetch_iff]

theorem fetch_present : fetch t k = some (some r) ↔
    Valid r ∧ lookup k 0 t = some (SkipEntry.encode r) := by simp [fetch_iff]

theorem fetch_malformed : fetch t k = none ↔
    ∃ data, lookup k 0 t = some data ∧ decode data = none := by
  rw [fetch,TreeUpdate.get_eq]
  cases hit : lookup k 0 t <;> simp

theorem suffix_unframe (bound : data.length ≤ 918744) (more : tail ≠ []) :
    unframe (TxMap.frame data ++ tail) = none := by
  have mismatch : (data.map Fin.val ++ tail.map Fin.val).length ≠ data.length := by
    have len : tail.length ≠ 0 := fun eq => more (List.length_eq_zero_iff.mp eq)
    simp only [List.length_append,List.length_map]
    omega
  simp only [unframe,TxMap.frame,List.map_append,List.append_assoc,
    TxMap.bytes_exact (Codec.vl_wellformed _ bound).1,Codec.vl_roundtrip _ bound,
    Option.bind_eq_bind,Option.some_bind,if_neg mismatch]

theorem reject_suffix (v : Valid r) (more : tail ≠ []) :
    decode (SkipEntry.encode r ++ tail) = none := by
  have bound : (vector r.hashes).length ≤ 918744 := by
    rw [SkipEntry.vector_length]
    have size := v.2.2
    omega
  have no : hashes (TxMap.frame (vector r.hashes) ++ tail) = none := by
    simp [hashes,suffix_unframe bound more]
  let data := TxMap.frame (vector r.hashes) ++ tail
  let suffix : Blob := [0x02,0x13] ++ data
  let rest := Finality.be 4 r.last ++ suffix
  have a : peel header (SkipEntry.encode r ++ tail) = some rest := by
    apply peel_iff.mpr
    simp only [SkipEntry.encode,header,rest,suffix,data,List.append_assoc]
  have b : readLast rest = some (r.last,suffix) := readLast_iff.mpr ⟨v.1,rfl⟩
  have c : peel [0x02,0x13] suffix = some data := peel_iff.mpr rfl
  change hashes data = none at no
  simp only [decode,a,b,c,no,Option.bind_eq_bind,Option.some_bind,Option.none_bind]

theorem ready {h : Hash} {height : Nat} {hist : Option Row} (parent : Digest)
    (recent : fetch t (SkipEntry.recentKey h) = some old)
    (sample : (height-1)%256 = 0 →
      fetch t (SkipEntry.historyKey h (height-1)) = some hist ∧
      SkipEntry.historyKey h (height-1) ≠ SkipEntry.recentKey h) :
    Mutation.ready t (SkipEntry.edits h height parent old hist) := by
  refine SkipEntry.ready _ _ _ _ _ _ (fetch_iff.mp recent).2 ?_
  intro sampled
  obtain ⟨got,apart⟩ := sample sampled
  exact ⟨(fetch_iff.mp got).2,apart⟩

#print axioms vector_chunks
#print axioms unframe_iff
#print axioms decode_iff
#print axioms reject_suffix
#print axioms fetch_iff
#print axioms ready

end XRPL.SkipCodec
