import TxMap
import Ancestry

/-! Release-created LedgerHashes records. Height is the new ledger sequence.
    prev is the number corresponding to its parent hash. -/
namespace XRPL.SkipEntry
open SHAMap

structure Row where
  last : Nat
  hashes : List Digest

def Valid (r : Row) : Prop :=
  r.last < 2^32 ∧ 0 < r.hashes.length ∧ r.hashes.length ≤ 256

def vector (xs : List Digest) : Blob := (xs.map List.ofFn).flatten

def encode (r : Row) : Blob :=
  [0x11,0,0x68,0x22,0,0,0,0,0x20,0x1b] ++
    (Finality.be 4 r.last ++ ([0x02,0x13] ++ TxMap.frame (vector r.hashes)))

def recentInput : Blob := [0,0x73]
def historyInput (prev : Nat) : Blob := recentInput ++ Finality.be 4 (prev / 65536)
def recentKey (h : Hash) : Key := h recentInput
def historyKey (h : Hash) (prev : Nat) : Key := h (historyInput prev)

def prior (old : Option Row) : List Digest := (old.map Row.hashes).getD []

def recent (prev : Nat) (parent : Digest) (old : Option Row) : Row :=
  let xs := prior old
  ⟨prev,(if xs.length = 256 then xs.drop 1 else xs) ++ [parent]⟩

def history (prev : Nat) (parent : Digest) (old : Option Row) : Row :=
  ⟨prev,prior old ++ [parent]⟩

def write (k : Key) (old : Option Row) (next : Row) : Mutation.Edit :=
  match old with
  | none => .insert k (encode next)
  | some _ => .update k (encode next)

def edits (h : Hash) (height : Nat) (parent : Digest) (old hist : Option Row) :
    List Mutation.Edit :=
  if height = 0 then [] else
  let prev := height - 1
  let r := write (recentKey h) old (recent prev parent old)
  if prev % 256 = 0 then
    [write (historyKey h prev) hist (history prev parent hist),r]
  else [r]

theorem write_key (k : Key) (old : Option Row) (next : Row) :
    (write k old next).key = k := by cases old <;> rfl

theorem write_value (k : Key) (old : Option Row) (next : Row) :
    (write k old next).value = some (encode next) := by cases old <;> rfl

theorem enabled (k : Key) (old : Option Row) (next : Row) :
    (write k old next).enabled (old.map encode) = true := by cases old <;> rfl

theorem ready (h : Hash) (height : Nat) (parent : Digest) (old hist : Option Row) (t : Tree)
    (rr : lookup (recentKey h) 0 t = old.map encode)
    (hh : (height-1)%256 = 0 → lookup (historyKey h (height-1)) 0 t = hist.map encode ∧
      historyKey h (height-1) ≠ recentKey h) :
    Mutation.ready t (edits h height parent old hist) := by
  by_cases z : height = 0
  · simp [edits,z,Mutation.ready]
  by_cases hit : (height-1)%256 = 0
  · obtain ⟨correct,apart⟩ := hh hit
    simp [edits,z,hit,Mutation.ready,write_key,rr,correct,apart,enabled]
  simp [edits,z,hit,Mutation.ready,write_key,rr,enabled]

theorem headers :
    Codec.field 1 1 = [0x11] ∧ Codec.field 2 2 = [0x22] ∧
    Codec.field 2 27 = [0x20,0x1b] ∧ Codec.field 19 2 = [0x02,0x13] := by decide

theorem vector_length (xs : List Digest) : (vector xs).length = xs.length * 32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold vector at *
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_ofFn,
      List.length_cons,ih]
    omega

theorem vector_injective {xs ys : List Digest} (e : vector xs = vector ys) : xs = ys := by
  have width (zs : List Digest) : ∀ x ∈ zs.map List.ofFn, x.length = 32 := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    simp
  have parts := chunks_unique (width xs) (width ys) e
  clear e
  induction xs generalizing ys with
  | nil => simpa using parts.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at parts
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at parts
      rw [ofFn_unique parts.1,ih parts.2]

theorem encoded_length {r : Row} (v : Valid r) :
    (encode r).length = 16 + (if r.hashes.length ≤ 6 then 1 else 2) +
      r.hashes.length * 32 := by
  have bound := v.2.2
  simp only [encode,TxMap.frame,TxMap.bytes,List.length_append,List.length_map,
    Finality.be_len,vector_length,List.length_cons,List.length_nil,Codec.vl]
  (repeat' split) <;> simp <;> omega

theorem max_length {r : Row} (v : Valid r) : (encode r).length ≤ 8210 := by
  rw [encoded_length v]
  have bound := v.2.2
  split <;> omega

theorem encode_injective {x y : Row} (a : Valid x) (b : Valid y)
    (e : encode x = encode y) : x = y := by
  simp only [encode,List.append_cancel_left_eq] at e
  obtain ⟨seq,rest⟩ := List.append_inj e (by simp)
  have last := Finality.be_unique (x := x.last) (y := y.last) (n := 4) a.1 b.1 seq
  rw [List.append_cancel_left_eq] at rest
  have bound (r : Row) (v : Valid r) : (vector r.hashes).length ≤ 918744 := by
    rw [vector_length]
    have := v.2.2
    omega
  have data := TxMap.unframe (a := []) (b := []) (bound x a) (bound y b) (by simp [rest])
  have hashes := vector_injective data.1
  cases x; cases y
  simp_all only [Row.mk.injEq,and_self]

theorem apart_inputs (prev : Nat) : historyInput prev ≠ recentInput := by
  intro e
  have x := congrArg List.length e
  simp [historyInput,recentInput] at x

theorem same_page {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    historyInput a = historyInput b ↔ a/65536 = b/65536 := by
  simp only [historyInput,List.append_cancel_left_eq]
  constructor
  · exact Finality.be_unique (by omega) (by omega)
  · exact congrArg (Finality.be 4)

theorem schedule (h : Hash) (prev : Nat) (parent : Digest) (old hist : Option Row) :
    (edits h (prev+1) parent old hist).map Mutation.Edit.key =
      if prev%256 = 0 then [historyKey h prev,recentKey h] else [recentKey h] := by
  by_cases step : prev%256 = 0 <;> simp [edits,step,write_key]

theorem trigger (height : Nat) :
    height ≠ 0 ∧ (height-1)%256 = 0 ↔ height%256 = 1 := by omega

theorem recent_length (prev : Nat) (parent : Digest) (old : Option Row)
    (bound : (prior old).length ≤ 256) :
    (recent prev parent old).hashes.length = min 256 ((prior old).length + 1) := by
  simp only [recent,List.length_append,List.length_singleton]
  split
  · rw [List.length_drop]
    omega
  omega

theorem recent_valid {prev : Nat} (parent : Digest) (old : Option Row)
    (width : prev < 2^32) (bound : (prior old).length ≤ 256) :
    Valid (recent prev parent old) := by
  refine ⟨width,?_⟩
  rw [recent_length _ _ _ bound]
  omega

theorem history_valid {prev : Nat} (parent : Digest) (old : Option Row)
    (width : prev < 2^32) (space : (prior old).length < 256) :
    Valid (history prev parent old) := by
  refine ⟨width,?_⟩
  simp only [history,List.length_append,List.length_singleton]
  omega

theorem full_history_length (prev : Nat) (parent : Digest) (old : Option Row)
    (full : (prior old).length = 256) :
    (history prev parent old).hashes.length = 257 := by simp [history,full]

theorem recent_model (chain : Nat → Digest) {prev : Nat} (pos : prev > 0) {old : Option Row}
    (aligned : prior old = Ancestry.recent chain (prev-1)) :
    (recent prev (chain prev) old).hashes = Ancestry.recent chain prev := by
  cases prev with
  | zero => omega
  | succ n =>
    rw [show n+1-1 = n by omega] at aligned
    simp only [recent,aligned,Ancestry.recent,Ancestry.pushHash]

theorem recent_at (chain : Nat → Digest) {prev target : Nat} {old : Option Row}
    (aligned : prior old = Ancestry.recent chain (prev-1))
    (pos : 0 < target) (earlier : target < prev + 1) (near : prev + 1 - target ≤ 256) :
    Ancestry.hashAt (recent prev (chain prev) old).hashes (prev + 1 - target - 1) =
      some (chain target) := by
  rw [recent_model chain (by omega) aligned,Ancestry.recent_correct chain prev _ (by omega)
       (by omega),show prev - (prev+1-target-1) = target by omega]

/-- A page contains up to 256 sampled heights, one every 256 ledgers.
    The invariant allows starting part way through the page. -/
def slot (prev : Nat) := (prev / 256) % 256

def Before (chain : Nat → Digest) (prev : Nat) (old : Option Row) : Prop :=
  (prior old).length ≤ slot prev ∧
  (∀ r, old = some r → r.last + 256 = prev) ∧
  ∀ i < (prior old).length,
    Ancestry.hashAt (prior old) i = some (chain (prev - (i+1)*256))

theorem start_page (chain : Nat → Digest) (prev : Nat) : Before chain prev none := by
  simp [Before,prior]

theorem page_capacity {chain : Nat → Digest} {prev : Nat} {old : Option Row}
    (init : Before chain prev old) : (prior old).length < 256 :=
  Nat.lt_of_le_of_lt init.1 (Nat.mod_lt _ (by decide))

theorem page_decomposition {prev : Nat} (aligned : prev % 256 = 0) :
    prev = prev / 65536 * 65536 + slot prev * 256 := by unfold slot; omega

theorem page_rollover {prev : Nat} (aligned : prev % 256 = 0) :
    ((prev+256)/65536 ≠ prev/65536 ↔ slot prev = 255) ∧
    ((prev+256)/65536 ≠ prev/65536 → slot (prev+256) = 0) := by
  unfold slot
  omega

theorem page_update {chain : Nat → Digest} {prev : Nat} {old : Option Row}
    (init : Before chain prev old) {i : Nat}
    (present : i < (history prev (chain prev) old).hashes.length) :
    Ancestry.hashAt (history prev (chain prev) old).hashes i =
      some (chain (prev - i*256)) := by
  rw [Ancestry.offset_from_end]
  simp only [history,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append] at *
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem?_cons_succ,← Ancestry.offset_from_end]
    apply init.2.2
    simpa using present

theorem history_at {chain : Nat → Digest} {prev target : Nat} {old : Option Row}
    (init : Before chain prev old)
    (align : prev%256 = 0) (sampled : target%256 = 0) (earlier : target ≤ prev)
    (present : (prev-target)/256 < (history prev (chain prev) old).hashes.length) :
    historyInput target = historyInput prev ∧
    Ancestry.hashAt (history prev (chain prev) old).hashes ((prev-target)/256) =
      some (chain target) := by
  have room := init.1
  unfold slot at room
  constructor
  · have space := present
    simp only [history,List.length_append,List.length_singleton] at space
    have eq : target/65536 = prev/65536 := by omega
    simp only [historyInput,eq]
  rw [page_update init present,show prev - (prev-target)/256*256 = target by omega]

theorem history_next {chain : Nat → Digest} {prev : Nat} {old : Option Row}
    (init : Before chain prev old) (align : prev%256 = 0) :
    Before chain (prev+256)
      (if (prev+256)/65536 = prev/65536 then some (history prev (chain prev) old) else none) := by
  split
  · next same =>
      have eqPrior (r : Row) : prior (some r) = r.hashes := rfl
      simp only [Before,eqPrior]
      refine ⟨?_,?_,?_⟩
      · have eq : slot (prev+256) = slot prev + 1 := by unfold slot; omega
        have room := init.1
        simp only [history,List.length_append,List.length_singleton,eq]
        omega
      · rintro r ag
        cases ag
        rfl
      · intro i bound
        rw [page_update init bound,show prev+256-(i+1)*256 = prev - i*256 by omega]
  · exact start_page _ _

theorem no_prior_at_boundary {chain : Nat → Digest} {prev : Nat} {old : Option Row}
    (init : Before chain prev old) (aligned : prev%65536 = 0) :
    prior old = [] := by
  have bound := init.1
  unfold slot at bound
  exact List.length_eq_zero_iff.mp (by omega)

theorem sound_edits {chain : Nat → Digest} (h : Hash) {prev : Nat} {old hist : Option Row}
    (width : prev + 1 < 2^32) (bound : (prior old).length ≤ 256)
    (init : prev%256 = 0 → Before chain prev hist)
    (e : Mutation.Edit) (mem : e ∈ edits h (prev+1) (chain prev) old hist) :
    ∃ r : Row, Valid r ∧ r.last = prev ∧
      Ancestry.hashAt r.hashes 0 = some (chain prev) ∧
      e.value = some (encode r) ∧ (encode r).length ≤ 8210 := by
  have short := recent_valid (prev := prev) (chain prev) old (by omega) bound
  have newest : Ancestry.hashAt (recent prev (chain prev) old).hashes 0 = some (chain prev) := by
    rw [Ancestry.offset_from_end]
    simp [recent]
  have rcase : ∀ k, ∃ r : Row, Valid r ∧ r.last = prev ∧
      Ancestry.hashAt r.hashes 0 = some (chain prev) ∧
      (write k old (recent prev (chain prev) old)).value = some (encode r) ∧
      (encode r).length ≤ 8210 :=
    fun k => ⟨_,short,rfl,newest,write_value k _ _,max_length short⟩
  by_cases step : prev%256 = 0
  · simp [edits,step] at mem
    rcases mem with rfl|rfl
    · have long := history_valid (prev := prev) (chain prev) hist (by omega) (page_capacity (init step))
      refine ⟨_,long,rfl,?_,write_value _ _ _,max_length long⟩
      rw [Ancestry.offset_from_end]
      simp [history]
    · exact rcase _
  simp [edits,step] at mem
  subst e
  exact rcase _

/-- When ledger 1 is the starting ledger there is no sampled ledger 0. -/
def occupancy (prev : Nat) : Nat :=
  if prev < 65536 then slot prev - 1 else slot prev

def Complete (chain : Nat → Digest) (prev : Nat) (old : Option Row) : Prop :=
  Before chain prev old ∧ (prior old).length = occupancy prev ∧
    (old = none ↔ occupancy prev = 0)

theorem initial (chain : Nat → Digest) : Complete chain 256 none :=
  ⟨start_page _ _,rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem advance {chain : Nat → Digest} {prev : Nat} {old : Option Row}
    (pos : 0 < prev) (align : prev%256 = 0) (complete : Complete chain prev old) :
    Complete chain (prev+256)
      (if (prev+256)/65536 = prev/65536 then some (history prev (chain prev) old) else none) := by
  refine ⟨history_next complete.1 align,?_⟩
  split
  · next same =>
      have inc : occupancy (prev+256) = occupancy prev + 1 := by
        unfold occupancy slot
        (repeat' split) <;> omega
      rw [inc]
      constructor
      · change ((prior old) ++ [chain prev]).length = _
        simp [complete.2.1]
      · simp
  · next crossed =>
      have empty : occupancy (prev+256) = 0 := by
        unfold occupancy slot
        split <;> omega
      rw [empty]
      exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem all_samples {chain : Nat → Digest} {prev target : Nat} {old : Option Row}
    (complete : Complete chain prev old) (align : prev%256 = 0) (sampled : target%256 = 0)
    (pos : 0 < target) (earlier : target ≤ prev) (page : target/65536 = prev/65536) :
    historyInput target = historyInput prev ∧
    Ancestry.hashAt (history prev (chain prev) old).hashes ((prev-target)/256) =
      some (chain target) := by
  apply history_at complete.1 align sampled earlier
  simp only [history,List.length_append,List.length_singleton,complete.2.1,occupancy,slot]
  split <;> omega

theorem first_and_later_pages :
    occupancy 256 = 0 ∧ occupancy 65280 + 1 = 255 ∧ occupancy 65536 = 0 ∧
    occupancy 130816 + 1 = 256 ∧ occupancy 131072 = 0 := by decide

theorem recent_roll {chain : Nat → Digest} {prev : Nat} {old : Option Row}
    (pos : 0 < prev) (aligned : prior old = Ancestry.recent chain (prev-1)) :
    prior (some (recent prev (chain prev) old)) = Ancestry.recent chain ((prev+1)-1) ∧
    (recent prev (chain prev) old).hashes.length = min prev 256 := by
  have eq := recent_model chain pos aligned
  exact ⟨eq,by rw [eq,Ancestry.recent_length]⟩

/-- Prior state of the page about to be written for sample n+1.
    Crossing to a new page starts with an absent entry. -/
def pageState (chain : Nat → Digest) : Nat → Option Row
  | 0 => none
  | n+1 =>
    let p := (n+1)*256
    if (p+256)/65536 = p/65536 then some (history p (chain p) (pageState chain n))
    else none

theorem pageState_complete (chain : Nat → Digest) (n : Nat) :
    Complete chain ((n+1)*256) (pageState chain n) := by
  induction n with
  | zero => exact initial chain
  | succ n ih =>
    rw [show (n+1+1)*256 = (n+1)*256 + 256 by omega]
    exact advance (by omega) (by omega) ih

theorem sampled_chain (chain : Nat → Digest) {n target : Nat} (sampled : target%256 = 0)
    (pos : 0 < target) (earlier : target ≤ (n+1)*256)
    (page : target/65536 = (n+1)*256/65536) :
    let prev := (n+1)*256
    historyInput target = historyInput prev ∧
    Ancestry.hashAt (history prev (chain prev) (pageState chain n)).hashes ((prev-target)/256) =
      some (chain target) :=
  all_samples (pageState_complete chain n) (by omega) sampled pos earlier page

theorem account_inputs (prev : Nat) (tail : Blob) :
    historyInput prev ≠ [0,0x61] ++ tail ∧ recentInput ≠ [0,0x61] ++ tail := by
  simp [historyInput,recentInput]

#print axioms ready
#print axioms encode_injective
#print axioms recent_at
#print axioms sound_edits
#print axioms advance
#print axioms all_samples
#print axioms sampled_chain

end XRPL.SkipEntry
