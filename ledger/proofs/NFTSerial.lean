import NFTCounts

/-! Issuer counter arithmetic and the token identifier format.
    These results are conditional on the specified field writes. -/
namespace XRPL.NFTSerial
open NFTLayout (Word slot)
open NFTPage (Row Counters)
open NFTCounts
open InvariantCleanup (source target)

structure Root where
  sequence : U32
  first : Option U32
  counts : Counters

structure Mint where
  offset : U32
  serial : U32
  minted : U32

def offset (issuerField ticket : Bool) (root : Root) : U32 :=
  root.first.getD (if issuerField || ticket then root.sequence else root.sequence - 1)

def issued (root : Root) : U32 := root.counts.minted.getD 0

def next (start n : U32) : Option Mint :=
  let count := n + 1
  if count == 0 then none
  else
    let serial := start + n
    if serial + 1 == 0 || decide (serial < start) then none
    else some ⟨start,serial,count⟩

/-- Return code for the local sequence allocation step only. -/
def allocate (issuerField ticket : Bool) : Option Root → Except Int Mint
  | none => .error 133
  | some root =>
    match next (offset issuerField ticket root) (issued root) with
    | none => .error 154
    | some out => .ok out

variable {start n : U32} {result : Mint} {issuerField ticket : Bool} {root : Root}

theorem existing_first (h : root.first = some start) :
    offset issuerField ticket root = start := by simp [offset,h]

theorem first_mint (h : root.first = none) :
    offset issuerField ticket root =
      (if issuerField || ticket then root.sequence else root.sequence - 1) := by simp [offset,h]

theorem first_sequence (h : root.first = none) (pos : 0 < root.sequence.toNat) :
    (offset false false root).toNat + 1 = root.sequence.toNat := by
  rw [first_mint h]
  change (root.sequence - 1#32).toNat + 1 = _
  rw [BitVec.toNat_sub,show (1#32).toNat = 1 by decide]
  have := root.sequence.isLt
  omega

theorem next_iff :
    next start n = some result ↔ start.toNat + n.toNat + 1 < modulus ∧
      result = ⟨start,start + n,n + 1⟩ := by
  have first : (n + 1 == 0) = true ↔ n.toNat + 1 = 2^32 := by
    rw [beq_iff_eq,to_nat,BitVec.toNat_add]
    change (n.toNat + 1) % 2^32 = 0 ↔ _
    have := n.isLt
    omega
  have full : (start + n + 1 == 0) = true ↔ (start + n).toNat + 1 = 2^32 := by
    rw [beq_iff_eq,to_nat,BitVec.toNat_add]
    change ((start + n).toNat + 1) % 2^32 = 0 ↔ _
    have := (start + n).isLt
    omega
  simp only [next,first,Bool.or_eq_true,full,decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_add]
  have := n.isLt
  have := start.isLt
  unfold modulus
  split
  · simp only [reduceCtorEq,false_iff]
    omega
  split
  · simp only [reduceCtorEq,false_iff]
    omega
  · rw [Option.some.injEq,eq_comm]
    have ok : start.toNat + n.toNat + 1 < 2^32 := by omega
    simp [ok]

theorem allocate_iff :
    allocate issuerField ticket (some root) = .ok result ↔
      (offset issuerField ticket root).toNat + (issued root).toNat + 1 < modulus ∧
      result = ⟨offset issuerField ticket root,offset issuerField ticket root + issued root,
        issued root + 1⟩ := by
  rw [← next_iff]
  unfold allocate
  cases hx : next (offset issuerField ticket root) (issued root) <;> simp [hx]

theorem no_wrap (ok : next start n = some result) :
    result.serial.toNat = start.toNat + n.toNat ∧
      result.minted.toNat = n.toNat + 1 ∧ result.serial.toNat + 1 < modulus := by
  obtain ⟨bound,rfl⟩ := next_iff.mp ok
  change (start+n).toNat = _ ∧ (n+1#32).toNat = _ ∧ (start+n).toNat + 1 < _
  rw [BitVec.toNat_add,BitVec.toNat_add,show (1#32).toNat = 1 by decide]
  unfold modulus at *
  omega

theorem successive {later : Mint} (first : next start n = some result)
    (second : next result.offset result.minted = some later) :
    later.serial.toNat = result.serial.toNat + 1 := by
  have a := no_wrap first
  have b := no_wrap second
  obtain ⟨_,rfl⟩ := next_iff.mp first
  change later.serial.toNat = start.toNat + (n+1).toNat ∧ _ at b
  simp only at a ⊢
  omega

structure Parts where
  flags : BitVec 16
  fee : BitVec 16
  issuer : BitVec 160
  taxon : U32
  serial : U32

def scramble (serial taxon : U32) := taxon ^^^ (384160001 * serial + 2459)

theorem invert (serial taxon : U32) : scramble serial (scramble serial taxon) = taxon := by
  rw [scramble,scramble,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

def value (p : Parts) : Nat :=
  (((p.flags.toNat * 2^16 + p.fee.toNat) * 2^160 + p.issuer.toNat) * 2^32 +
      (scramble p.serial p.taxon).toNat) * 2^32 + p.serial.toNat

def pack (p : Parts) : Word := BitVec.ofNat 256 (value p)

def getSerial (w : Word) := BitVec.ofNat 32 w.toNat

def unpack (w : Word) : Parts :=
  ⟨BitVec.ofNat 16 (w.toNat / 2^240), BitVec.ofNat 16 (w.toNat / 2^224),
    BitVec.ofNat 160 (w.toNat / 2^64),
    scramble (getSerial w) (BitVec.ofNat 32 (w.toNat / 2^32)), getSerial w⟩

theorem fits (p : Parts) : value p < 2^256 := by
  have := p.flags.isLt
  have := p.fee.isLt
  have := p.issuer.isLt
  have := (scramble p.serial p.taxon).isLt
  have := p.serial.isLt
  unfold value
  omega

theorem pack_value (p : Parts) : (pack p).toNat = value p := by
  rw [pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fits p)]

theorem serial_preserved (p : Parts) : getSerial (pack p) = p.serial := by
  apply BitVec.eq_of_toNat_eq
  rw [getSerial,BitVec.toNat_ofNat,pack_value,value]
  have := p.serial.isLt
  omega

theorem roundtrip (p : Parts) : unpack (pack p) = p := by
  have f : BitVec.ofNat 16 (value p / 2^240) = p.flags := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,value]
    have := p.flags.isLt
    have := p.fee.isLt
    have := p.issuer.isLt
    have := (scramble p.serial p.taxon).isLt
    have := p.serial.isLt
    omega
  have fee : BitVec.ofNat 16 (value p / 2^224) = p.fee := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,value]
    have := p.fee.isLt
    have := p.issuer.isLt
    have := (scramble p.serial p.taxon).isLt
    have := p.serial.isLt
    omega
  have who : BitVec.ofNat 160 (value p / 2^64) = p.issuer := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,value]
    have := p.issuer.isLt
    have := (scramble p.serial p.taxon).isLt
    have := p.serial.isLt
    omega
  have mix : BitVec.ofNat 32 (value p / 2^32) = scramble p.serial p.taxon := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,value]
    have := (scramble p.serial p.taxon).isLt
    have := p.serial.isLt
    omega
  rw [unpack,serial_preserved,pack_value,f,fee,who,mix,invert]

theorem injective {p q : Parts} (eq : pack p = pack q) : p = q := by
  rw [← roundtrip p,← roundtrip q,eq]

theorem slot_determines_serial {p q : Parts} (eq : slot (pack p) = slot (pack q)) :
    p.serial = q.serial := by
  rw [← serial_preserved p,← serial_preserved q]
  apply BitVec.eq_of_toNat_eq
  rw [getSerial,getSerial,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  unfold slot at eq
  omega

theorem successive_slots {later : Mint} {p q : Parts}
    (first : next start n = some result) (second : next result.offset result.minted = some later)
    (pseq : p.serial = result.serial) (qseq : q.serial = later.serial) :
    slot (pack p) ≠ slot (pack q) := by
  intro eq
  have serial := slot_determines_serial eq
  rw [pseq,qseq] at serial
  have := successive first second
  rw [serial] at this
  omega

/-- A single issuer's observed terminal counter write, with the other
    metric unchanged. The change is modular just as in the source field. -/
def Step (m : Metric) (x : Row) : Prop :=
  cell x .terminal m = cell x .prior m + 1 ∧
    ∀ j, j ≠ m → cell x .terminal j = cell x .prior j

def Neutral (rows : List Row) : Prop :=
  ∀ y ∈ rows, ∀ j, cell y .prior j = cell y .terminal j

variable {m : Metric} {x : Row} {xs ys : List Row}

theorem mint_step (prior : source x.2.1 = some 97) (post : target x.2.1 = 97)
    (ok : next start (field x.2.2.oldCounts .mint) = some result)
    (write : x.2.2.newCounts = {x.2.2.oldCounts with minted := some result.minted}) :
    Step .mint x := by
  obtain ⟨_,rfl⟩ := next_iff.mp ok
  constructor
  · rw [read_terminal post,read_before prior,write]; rfl
  · intro j ne
    cases j with
    | mint => contradiction
    | burn => rw [read_terminal post,read_before prior,write]; rfl

theorem burn_step (prior : source x.2.1 = some 97) (post : target x.2.1 = 97)
    (write : x.2.2.newCounts =
      {x.2.2.oldCounts with burned := some (field x.2.2.oldCounts .burn + 1)}) :
    Step .burn x := by
  constructor
  · rw [read_terminal post,read_before prior,write]; rfl
  · intro j ne
    cases j with
    | burn => contradiction
    | mint => rw [read_terminal post,read_before prior,write]; rfl

theorem one_increment (left : Neutral xs) (right : Neutral ys) (step : Step m x) :
    total .terminal m (xs ++ x :: ys) =
      (total .prior m (xs ++ x :: ys) + 1) % modulus := by
  have hl := raw_equal (m := m) (fun y h => left y h m)
  have hr := raw_equal (m := m) (fun y h => right y h m)
  rw [total,total,raw_append,raw_append,raw,raw,hl,hr,step.1,BitVec.toNat_add]
  have one : (1#32).toNat = 1 := rfl
  change (_ + (((cell x .prior m).toNat + (1#32).toNat) % 2^32 + _)) % _ = _
  rw [one,Nat.mod_add_mod]
  unfold modulus
  rw [Nat.add_comm (_ % 2^32) (raw .terminal m ys),← Nat.add_assoc,Nat.add_mod_mod]
  congr 1
  omega

theorem other_metric (left : Neutral xs) (right : Neutral ys) (step : Step m x)
    {j : Metric} (ne : j ≠ m) :
    total .prior j (xs ++ x :: ys) = total .terminal j (xs ++ x :: ys) := by
  unfold total
  rw [raw_equal]
  intro y mem
  rcases List.mem_append.mp mem with ma|mb
  · exact left _ ma _
  rcases List.mem_cons.mp mb with rfl|tail
  · exact (step.2 j ne).symm
  · exact right _ tail _

theorem counted_step (left : Neutral xs) (right : Neutral ys) (step : Step m x) :
    check (code m) 0 (xs ++ x :: ys) = true ↔
      total .prior m (xs ++ x :: ys) + 1 < modulus := by
  have change := one_increment left right step
  have lt : total .prior m (xs ++ x :: ys) < modulus := Nat.mod_lt _ (by decide)
  cases m with
  | mint =>
    have same := other_metric left right step (j := .burn) (by decide)
    rw [code,mint_iff,change,same]
    unfold modulus at *
    omega
  | burn =>
    have same := other_metric left right step (j := .mint) (by decide)
    rw [code,burn_iff,change,same]
    unfold modulus at *
    omega

theorem mint_count (left : Neutral xs) (right : Neutral ys)
    (prior : source x.2.1 = some 97) (post : target x.2.1 = 97)
    (ok : next start (field x.2.2.oldCounts .mint) = some result)
    (write : x.2.2.newCounts = {x.2.2.oldCounts with minted := some result.minted})
    (space : raw .prior .mint (xs ++ x :: ys) + 1 < modulus) :
    check 25 0 (xs ++ x :: ys) = true := by
  apply (counted_step left right (mint_step prior post ok write)).mpr
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le _ _) 1) space

end XRPL.NFTSerial
