import StoredPolicy
import TreeUpdate
import RootUndo

/-! Canonical DepositPreauth entries for the unsponsored account branch,
    with exact keyed reads, payment-policy correspondence and frame proofs. -/
namespace XRPL.DepositEntry
open SHAMap
open RootCodec (word readWord word_bytes read_word skip)
open StoredPolicy (preauthKey)
open PaymentPacket (Packet)

structure Row where
  owner : Nat
  authorize : Nat
  flags : Nat
  ownerNode : Nat
  previousLedger : Nat
  previousID : Digest

structure Valid (r : Row) : Prop where
  owner : 0 < r.owner ∧ r.owner < 2^160
  authorize : 0 < r.authorize ∧ r.authorize < 2^160
  distinct : r.owner ≠ r.authorize
  flags : r.flags < 2^32
  ownerNode : r.ownerNode < 2^64
  previousLedger : r.previousLedger < 2^32

def encode (r : Row) : Blob :=
  [0x11,0,0x70,0x22] ++ (word 4 r.flags).toList ++
  [0x25] ++ (word 4 r.previousLedger).toList ++
  [0x34] ++ (word 8 r.ownerNode).toList ++
  [0x55] ++ List.ofFn r.previousID ++
  [0x81,20] ++ (word 20 r.owner).toList ++
  [0x85,20] ++ (word 20 r.authorize).toList

def candidate (bs : Blob) : Row :=
  ⟨readWord 20 (bs.drop 57),readWord 20 (bs.drop 79),readWord 4 (bs.drop 4),
    readWord 8 (bs.drop 14),readWord 4 (bs.drop 9),fun i => bs[23+i.val]?.getD 0⟩

def bounds (r : Row) : Bool :=
  decide ((0 < r.owner ∧ r.owner < 2^160) ∧ (0 < r.authorize ∧ r.authorize < 2^160) ∧
    r.owner ≠ r.authorize ∧ r.flags < 2^32 ∧ r.ownerNode < 2^64 ∧ r.previousLedger < 2^32)

def decode (bs : Blob) : Option Row :=
  let r := candidate bs
  if bounds r && encode r == bs then some r else none

theorem length_encode (r : Row) : (encode r).length = 99 := by simp [encode]

theorem release_fields (r : Row) :
    (encode r).map Fin.val =
      Codec.field 1 1 ++ NativeWire.putBE 2 0x0070 ++
      Codec.field 2 2 ++ NativeWire.putBE 4 r.flags ++
      Codec.field 2 5 ++ NativeWire.putBE 4 r.previousLedger ++
      Codec.field 3 4 ++ NativeWire.putBE 8 r.ownerNode ++
      Codec.field 5 5 ++ (List.ofFn r.previousID).map Fin.val ++
      Codec.field 8 1 ++ NativeWire.account (some r.owner) ++
      Codec.field 8 5 ++ NativeWire.account (some r.authorize) := by
  simp only [encode,word_bytes,List.map_append,TxMap.bytes_exact (NativeWire.putBE_bytes _ _),
    List.map_cons,List.map_nil,List.append_assoc,NativeWire.account]
  rfl

theorem read_digest (r : Row) :
    (fun i : Fin 32 => (encode r)[23+i.val]?.getD 0) = r.previousID := by
  funext i
  rw [← List.getElem?_drop]
  simp (disch := simp) only [encode,List.append_assoc,skip,List.length_cons,List.length_nil,
    Vector.length_toList,List.length_ofFn,Nat.reduceSub,Nat.reduceAdd,List.drop_zero]
  rw [List.getElem?_append_left (by simp [i.isLt]),List.getElem?_ofFn,dif_pos i.isLt]
  rfl

theorem candidate_encode {r : Row} (v : Valid r) : candidate (encode r) = r := by
  have owner : r.owner < 256^20 := v.owner.2
  have target : r.authorize < 256^20 := v.authorize.2
  have flags : r.flags < 256^4 := v.flags
  have page : r.ownerNode < 256^8 := v.ownerNode
  have prev : r.previousLedger < 256^4 := v.previousLedger
  have last := read_word _ _ target []
  rw [List.append_nil] at last
  unfold candidate
  rw [read_digest]
  simp (disch := simp) only [encode,List.append_assoc,skip,List.length_cons,List.length_nil,
    Vector.length_toList,List.length_ofFn,Nat.reduceSub,Nat.reduceAdd,List.drop_zero,
    read_word _ _ owner,last,read_word _ _ flags,read_word _ _ page,read_word _ _ prev]

theorem bounds_iff (r : Row) : bounds r = true ↔ Valid r := by
  simp only [bounds,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun v => ⟨v.owner,v.authorize,v.distinct,v.flags,v.ownerNode,v.previousLedger⟩⟩

theorem decode_encode {r : Row} (v : Valid r) : decode (encode r) = some r := by
  simp [decode,candidate_encode v,(bounds_iff _).mpr v]

theorem decode_iff {bs : Blob} {r : Row} : decode bs = some r ↔ Valid r ∧ bs = encode r := by
  refine ⟨?_,by rintro ⟨v,rfl⟩; exact decode_encode v⟩
  intro hit
  simp only [decode] at hit
  split at hit
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,bounds_iff] at ok
    obtain rfl := Option.some.inj hit
    exact ⟨ok.1,ok.2.symm⟩
  · contradiction

theorem injective {a b : Row} (ha : Valid a) (hb : Valid b) (same : encode a = encode b) :
    a = b := by
  have eq := congrArg decode same
  rwa [decode_encode ha,decode_encode hb,Option.some.injEq] at eq

theorem wrong_length {bs : Blob} (ne : bs.length ≠ 99) : decode bs = none := by
  cases hit : decode bs with
  | none => rfl
  | some r => exact False.elim (ne (by rw [(decode_iff.mp hit).2,length_encode]))

def decodeFor (src dst : Nat) (bs : Blob) : Option Row := do
  let r ← decode bs
  if r.owner = dst ∧ r.authorize = src then some r else none

def read (h : Hash) (t : Tree) (src dst : Nat) : Option Row :=
  (TreeUpdate.get t (preauthKey h src dst)).bind (decodeFor src dst)

def consistent (h : Hash) (t : Tree) (src dst : Nat) : Bool :=
  match TreeUpdate.get t (preauthKey h src dst) with
  | none => true
  | some bs => (decodeFor src dst bs).isSome

/-- A condition on one pair at one snapshot. Absence is admissible. -/
def WellTyped (h : Hash) (t : Tree) (src dst : Nat) : Prop :=
  ∀ bs, lookup (preauthKey h src dst) 0 t = some bs →
    ∃ r, Valid r ∧ r.owner = dst ∧ r.authorize = src ∧ bs = encode r

variable {h : Hash} {t v : Tree} {src dst : Nat} {r : Row} {bs : Blob}
  {f : StoredPolicy.Fees} {p : Packet} {x y : RootCodec.Row}
  {e : Pipeline.Policy} {s : Pipeline.State}

theorem decodeFor_iff : decodeFor src dst bs = some r ↔
    Valid r ∧ r.owner = dst ∧ r.authorize = src ∧ bs = encode r := by
  simp only [decodeFor,Option.bind_eq_bind,Option.bind_eq_some,decode_iff]
  constructor
  · rintro ⟨a,⟨ok,shape⟩,hit⟩
    split at hit
    · rename_i yes
      obtain rfl := Option.some.inj hit
      exact ⟨ok,yes.1,yes.2,shape⟩
    · contradiction
  rintro ⟨ok,o,a,shape⟩
  exact ⟨r,⟨ok,shape⟩,if_pos ⟨o,a⟩⟩

theorem read_iff : read h t src dst = some r ↔
    Valid r ∧ r.owner = dst ∧ r.authorize = src ∧
      lookup (preauthKey h src dst) 0 t = some (encode r) := by
  rw [read,TreeUpdate.get_eq]
  cases lookup (preauthKey h src dst) 0 t with
  | none => simp
  | some data => simp only [Option.some_bind,decodeFor_iff,Option.some.injEq]

theorem wellTyped_iff : WellTyped h t src dst ↔
    (StoredPolicy.approved h t src dst = true ↔ ∃ a, read h t src dst = some a) := by
  rw [StoredPolicy.approved,Option.isSome_iff_exists]
  constructor
  · intro wt
    constructor
    · rintro ⟨data,hit⟩
      obtain ⟨a,ok,o,u,rfl⟩ := wt data hit
      exact ⟨a,read_iff.mpr ⟨ok,o,u,hit⟩⟩
    · rintro ⟨a,hit⟩
      exact ⟨_,(read_iff.mp hit).2.2.2⟩
  intro same data hit
  obtain ⟨a,yes⟩ := same.mp ⟨data,hit⟩
  obtain ⟨ok,o,u,found⟩ := read_iff.mp yes
  exact ⟨a,ok,o,u,Option.some.inj (hit.symm.trans found)⟩

theorem consistent_iff : consistent h t src dst = true ↔ WellTyped h t src dst := by
  rw [wellTyped_iff,StoredPolicy.approved,read,consistent,TreeUpdate.get_eq]
  cases lookup (preauthKey h src dst) 0 t <;> simp [Option.isSome_iff_exists]

theorem absent (missing : lookup (preauthKey h src dst) 0 t = none) :
    WellTyped h t src dst ∧ read h t src dst = none := by
  simp [WellTyped,read,TreeUpdate.get_eq,missing]

theorem present (hit : read h t src dst = some r) : WellTyped h t src dst := by
  obtain ⟨ok,o,a,here⟩ := read_iff.mp hit
  exact fun _ eq => ⟨r,ok,o,a,Option.some.inj (eq.symm.trans here)⟩

theorem read_none_iff (wt : WellTyped h t src dst) :
    read h t src dst = none ↔ lookup (preauthKey h src dst) 0 t = none := by
  refine ⟨?_,fun no => (absent no).2⟩
  intro no
  cases found : lookup (preauthKey h src dst) 0 t with
  | none => rfl
  | some data =>
    obtain ⟨a,ok,o,u,rfl⟩ := wt data found
    have hit := read_iff.mpr ⟨ok,o,u,found⟩
    rw [no] at hit
    contradiction

theorem pair_unique {src' dst' : Nat} {a : Row}
    (left : read h t src dst = some r) (right : read h t src' dst' = some a)
    (alias : preauthKey h src dst = preauthKey h src' dst') :
    r = a ∧ src = src' ∧ dst = dst' := by
  obtain ⟨valid,o,u,k⟩ := read_iff.mp left
  obtain ⟨valid',o',u',k'⟩ := read_iff.mp right
  rw [alias] at k
  obtain rfl := injective valid valid' (Option.some.inj (k.symm.trans k'))
  exact ⟨rfl,u.symm.trans u',o.symm.trans o'⟩

theorem deposit_iff (wt : WellTyped h t p.src p.dst) :
    StoredPolicy.deposit f h t p y ↔
      (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) ∨
      StoredPolicy.restricted y = false ∨ ∃ a, read h t p.src p.dst = some a := by
  rw [← wellTyped_iff.mp wt,StoredPolicy.approved,Option.isSome_iff_exists]
  rfl

def NeedsApproval (f : StoredPolicy.Fees) (p : Packet) (y : RootCodec.Row) : Prop :=
  StoredPolicy.restricted y = true ∧
    ((f.baseReserve : Int) < p.amount ∨ (f.baseReserve : Int) < y.balance)

def accept (f : StoredPolicy.Fees) (h : Hash) (t : Tree) (p : Packet) (y : RootCodec.Row) : Bool :=
  (decide (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int))) ||
    !(StoredPolicy.restricted y) || (read h t p.src p.dst).isSome

theorem accept_iff : accept f h t p y = true ↔
    (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) ∨
      StoredPolicy.restricted y = false ∨ ∃ a, read h t p.src p.dst = some a := by
  simp [accept,Option.isSome_iff_exists,or_assoc]

theorem approval_matters (need : NeedsApproval f p y) :
    (StoredPolicy.deposit f h t p y ↔ StoredPolicy.approved h t p.src p.dst = true) ∧
    (accept f h t p y = true ↔ ∃ a, read h t p.src p.dst = some a) := by
  have large := need.2
  have bound : ¬ (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) := by
    omega
  simp [StoredPolicy.deposit,StoredPolicy.approved,Option.isSome_iff_exists,accept_iff,need.1,bound]

/-- The precise condition for agreement on this payment, including both bypasses. -/
theorem agreement_iff :
    (StoredPolicy.deposit f h t p y ↔ accept f h t p y = true) ↔
    (NeedsApproval f p y → WellTyped h t p.src p.dst) := by
  by_cases need : NeedsApproval f p y
  · obtain ⟨raw,typed⟩ := approval_matters (h := h) (t := t) need
    rw [raw,typed,wellTyped_iff]
    simp [need]
  have skipCheck : (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) ∨
      StoredPolicy.restricted y = false := by
    cases bit : StoredPolicy.restricted y with
    | false => exact Or.inr rfl
    | true =>
      have small : ¬ ((f.baseReserve : Int) < p.amount ∨ (f.baseReserve : Int) < y.balance) :=
        fun large => need ⟨bit,large⟩
      exact Or.inl (by omega)
  rcases skipCheck with small|free <;> simp [accept_iff,StoredPolicy.deposit,need, *]

theorem step_iff (codec : Pipeline.CodecOK e) (ok : Mutation.canonical s.tree)
    (valid : PaymentPacket.Valid p) (snap : StoredPolicy.Snapshot e s t p x y)
    (pre : StoredPolicy.Pre e p x y)
    (wt : NeedsApproval f p y → WellTyped h t p.src p.dst) :
    (∃ u, Pipeline.step (StoredPolicy.policy e f h t) s (PaymentPacket.encode p) = some (p,u)) ↔
      (p.amount + StoredPolicy.reserve f x ≤ x.balance ∧ p.amount + p.fee ≤ x.balance) ∧
        accept f h t p y = true := by
  rw [StoredPolicy.step_iff codec ok valid snap,StoredPolicy.admission_split valid snap,
    StoredPolicy.local_success snap,agreement_iff.mpr wt]
  exact and_iff_right pre

theorem required_step_iff (codec : Pipeline.CodecOK e) (ok : Mutation.canonical s.tree)
    (valid : PaymentPacket.Valid p) (snap : StoredPolicy.Snapshot e s t p x y)
    (pre : StoredPolicy.Pre e p x y) (need : NeedsApproval f p y)
    (wt : WellTyped h t p.src p.dst) :
    (∃ u, Pipeline.step (StoredPolicy.policy e f h t) s (PaymentPacket.encode p) = some (p,u)) ↔
      (p.amount + StoredPolicy.reserve f x ≤ x.balance ∧ p.amount + p.fee ≤ x.balance) ∧
        ∃ a, read h t p.src p.dst = some a := by
  rw [step_iff codec ok valid snap pre (fun _ => wt),(approval_matters need).2]

/-- A base-ledger read has an additional zero-key guard. -/
def ledgerRead (h : Hash) (t : Tree) (src dst : Nat) : Option Row :=
  if TreeUpdate.sameKey (preauthKey h src dst) zeroDigest then none else read h t src dst

theorem ledgerRead_iff :
    ledgerRead h t src dst = some r ↔
      preauthKey h src dst ≠ zeroDigest ∧ read h t src dst = some r := by
  rw [ledgerRead]
  split
  · rename_i yes
    simp [(TreeUpdate.sameKey_iff _ _).mp yes]
  · rename_i no
    simp [mt (TreeUpdate.sameKey_iff _ _).mpr no]

theorem ledger_agreement_iff :
    (StoredPolicy.approved h t src dst = true ↔ ∃ a, ledgerRead h t src dst = some a) ↔
      WellTyped h t src dst ∧
        (StoredPolicy.approved h t src dst = true → preauthKey h src dst ≠ zeroDigest) := by
  constructor
  · intro eq
    refine ⟨wellTyped_iff.mpr ⟨?_,?_⟩,?_⟩
    · intro yes
      obtain ⟨a,hit⟩ := eq.mp yes
      exact ⟨a,(ledgerRead_iff.mp hit).2⟩
    · rintro ⟨a,hit⟩
      exact (wellTyped_iff.mp (present hit)).mpr ⟨a,hit⟩
    · intro yes
      obtain ⟨_,hit⟩ := eq.mp yes
      exact (ledgerRead_iff.mp hit).1
  rintro ⟨wt,safe⟩
  constructor
  · intro yes
    obtain ⟨a,hit⟩ := (wellTyped_iff.mp wt).mp yes
    exact ⟨a,ledgerRead_iff.mpr ⟨safe yes,hit⟩⟩
  rintro ⟨a,hit⟩
  exact (wellTyped_iff.mp wt).mpr ⟨a,(ledgerRead_iff.mp hit).2⟩

theorem required_ledger_iff (need : NeedsApproval f p y) (wt : WellTyped h t p.src p.dst)
    (nonzero : preauthKey h p.src p.dst ≠ zeroDigest) :
    StoredPolicy.deposit f h t p y ↔ ∃ a, ledgerRead h t p.src p.dst = some a := by
  exact (approval_matters need).1.trans
    (ledger_agreement_iff.mpr ⟨wt,fun _ => nonzero⟩)

/-- Positive proof paths contain decoded SHAMap nodes. -/
noncomputable def check (h : Hash) (src dst : Nat) (expected : Digest) (path : List Node) :
    Option Row :=
  (verifyProofPath h (preauthKey h src dst) expected path).bind (decodeFor src dst)

theorem opening (h : Hash) (t : Tree) (src dst : Nat) :
    check h src dst (root h t) (walk h (preauthKey h src dst) 0 t).reverse =
      read h t src dst := by
  rw [check,complete,read,TreeUpdate.get_eq]

theorem check_binding {path : List Node} (got : check h src dst (root h t) path = some r) :
    Valid r ∧ r.owner = dst ∧ r.authorize = src ∧
      (read h t src dst = some r ∨
        ∃ a ∈ walk h (preauthKey h src dst) 0 t, ∃ b ∈ path, HashException h a b) := by
  obtain ⟨data,verified,decoded⟩ := Option.bind_eq_some.mp got
  obtain ⟨ok,o,a,rfl⟩ := decodeFor_iff.mp decoded
  refine ⟨ok,o,a,?_⟩
  by_cases same : lookup (preauthKey h src dst) 0 t = some (encode r)
  · exact Or.inl (read_iff.mpr ⟨ok,o,a,same⟩)
  exact Or.inr (false_proof_reduction verified same)

theorem check_deposit {path : List Node}
    (got : check h p.src p.dst (root h t) path = some r) (f : StoredPolicy.Fees)
    (y : RootCodec.Row) :
    StoredPolicy.deposit f h t p y ∨
      ∃ a ∈ walk h (preauthKey h p.src p.dst) 0 t, ∃ b ∈ path, HashException h a b := by
  rcases (check_binding got).2.2.2 with hit|ex
  · exact Or.inl ((deposit_iff (present hit)).mpr (Or.inr (Or.inr ⟨_,hit⟩)))
  exact Or.inr ex

theorem distinct_from_account (wt : WellTyped h t src dst) {k : Key}
    (account : RootView.read t k = some x) : k ≠ preauthKey h src dst := by
  intro alias
  subst k
  obtain ⟨a,_,_,_,shape⟩ := wt _ (RootView.read_iff.mp account).2
  have size := congrArg List.length shape
  rw [RootCodec.length_encode,length_encode] at size
  contradiction

theorem frame (wt : WellTyped h t src dst)
    (same : lookup (preauthKey h src dst) 0 v = lookup (preauthKey h src dst) 0 t) :
    WellTyped h v src dst ∧ read h v src dst = read h t src dst ∧
      StoredPolicy.approved h v src dst = StoredPolicy.approved h t src dst := by
  refine ⟨fun data hit => wt data (same.symm.trans hit),?_,?_⟩
  · simp only [read,TreeUpdate.get_eq,same]
  · rw [StoredPolicy.approved,same,StoredPolicy.approved]

variable {rs : List Settlement.Receipt} {old : List Mutation.Edit}
  {height : Nat} {code : Settlement.Receipt → Nat} {ms : List Record.Mark}

theorem stack_lookup (wt : WellTyped h t src dst) (stack : RootUndo.Stack e t rs v old) :
    lookup (preauthKey h src dst) 0 v = lookup (preauthKey h src dst) 0 t := by
  induction stack with
  | nil => rfl
  | @cons t receipt w xs rs v ys first _ ih =>
    have eq : lookup (preauthKey h src dst) 0 t = lookup (preauthKey h src dst) 0 w := by
      apply Mutation.untouched first.valid.1 first.back
      intro op mem
      obtain ⟨a,_,_,account⟩ := first.values op mem
      exact distinct_from_account wt account
    exact (ih (frame wt eq.symm).1).trans eq.symm

/-- No separate key separation premise is needed. Every overwritten entry
    was an 87-byte AccountRoot immediately before the overwrite. -/
theorem replay_frame {g : Hash} (wt : WellTyped h t src dst) (ok : Mutation.canonical t)
    (run : RootReplay.replay e g height code t rs = some (ms,v)) :
    WellTyped h v src dst ∧ read h v src dst = read h t src dst ∧
      StoredPolicy.approved h v src dst = StoredPolicy.approved h t src dst := by
  obtain ⟨_,stack,_⟩ := RootUndo.capture ok run
  exact frame wt (stack_lookup wt stack)

theorem replay_deposit {g : Hash} (wt : WellTyped h t p.src p.dst)
    (ok : Mutation.canonical t) (run : RootReplay.replay e g height code t rs = some (ms,v)) :
    StoredPolicy.deposit f h v p y ↔ StoredPolicy.deposit f h t p y := by
  obtain ⟨after,same,_⟩ := replay_frame wt ok run
  rw [deposit_iff after,deposit_iff wt,same]


/-- Construct a canonical tree witnessing a positive typed read, for any hash. -/
def singleton (h : Hash) (r : Row) : Tree :=
  TreeUpdate.singleton (preauthKey h r.authorize r.owner) (encode r)

theorem singleton_read (h : Hash) (ok : Valid r) :
    Mutation.canonical (singleton h r) ∧
      read h (singleton h r) r.authorize r.owner = some r := by
  refine ⟨Mutation.commit_canonical Mutation.empty_canonical
    (TreeUpdate.singleton_eq _ _).symm,read_iff.mpr ⟨ok,rfl,rfl,?_⟩⟩
  simp [singleton,← TreeUpdate.get_eq,TreeUpdate.singleton_get,TreeUpdate.sameKey_iff]

theorem singleton_reverse (h : Hash) (ok : Valid r) :
    read h (singleton h r) r.owner r.authorize = none := by
  have found := (singleton_read h ok).2
  cases hit : read h (singleton h r) r.owner r.authorize with
  | none => rfl
  | some a =>
    have data := (read_iff.mp hit).2.2.2
    rw [← TreeUpdate.get_eq,singleton,TreeUpdate.singleton_get] at data
    split at data
    · rename_i yes
      have alias := (TreeUpdate.sameKey_iff _ _).mp yes
      exact False.elim (ok.distinct (pair_unique found hit alias).2.2)
    · contradiction

/-- A canonical SHAMap alone does not imply the required type at a key. -/
theorem typing_independent (h : Hash) (src dst : Nat) (x : RootCodec.Row) :
    ∃ t, Mutation.canonical t ∧ StoredPolicy.approved h t src dst = true ∧
      read h t src dst = none ∧ ¬WellTyped h t src dst := by
  let k := preauthKey h src dst
  let t := TreeUpdate.singleton k (RootCodec.encode x)
  have raw : TreeUpdate.get t (preauthKey h src dst) = some (RootCodec.encode x) := by
    simp [t,k,TreeUpdate.singleton_get,TreeUpdate.sameKey_iff]
  have no : decode (RootCodec.encode x) = none := wrong_length (by rw [RootCodec.length_encode]; decide)
  have missing : read h t src dst = none := by simp [read,raw,decodeFor,no]
  have yes : StoredPolicy.approved h t src dst = true := by
    rw [StoredPolicy.approved,← TreeUpdate.get_eq,raw]
    rfl
  refine ⟨t,Mutation.commit_canonical Mutation.empty_canonical
    (TreeUpdate.singleton_eq _ _).symm,yes,missing,?_⟩
  simp [wellTyped_iff,yes,missing]

/-- The two fixture accounts, a 64-bit page and a recognizable prior digest. -/
def fixture : Row :=
  ⟨0x22EFB14FF23993D7D96139A3A3507F974C12D034,0x0886437A99177B57D912BB3DE5510C3B47E21921,
    0,0xABCDEF0123456789,0xF1234567,fun i => ⟨i.val,by omega⟩⟩

def fixtureBytes : Blob :=
  [0x11,0,0x70,0x22,0,0,0,0,0x25,0xF1,0x23,0x45,0x67,0x34,0xAB,0xCD,0xEF,
   1,0x23,0x45,0x67,0x89,0x55,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
   16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0x81,20,0x22,0xEF,0xB1,
   0x4F,0xF2,0x39,0x93,0xD7,0xD9,0x61,0x39,0xA3,0xA3,0x50,0x7F,0x97,0x4C,0x12,
   0xD0,0x34,0x85,20,8,0x86,0x43,0x7A,0x99,0x17,0x7B,0x57,0xD9,0x12,0xBB,
   0x3D,0xE5,0x51,0x0C,0x3B,0x47,0xE2,0x19,0x21]

theorem fixture_valid : Valid fixture := by constructor <;> decide

theorem fixture_wire : encode fixture = fixtureBytes := by decide

theorem fixture_decode :
    decodeFor fixture.authorize fixture.owner fixtureBytes = some fixture :=
  decodeFor_iff.mpr ⟨fixture_valid,rfl,rfl,fixture_wire.symm⟩


/-- Assemble a test snapshot with a previously absent row. Owner counts,
    directory links and fees are external to this snapshot operation. -/
theorem extend_snapshot (ok : Mutation.canonical t) (snap : StoredPolicy.Snapshot e s t p x y)
    (miss : lookup (preauthKey h p.src p.dst) 0 t = none)
    (valid : Valid r) (owner : r.owner = p.dst) (target : r.authorize = p.src) :
    ∃ v, Mutation.commit t [.insert (preauthKey h p.src p.dst) (encode r)] = some v ∧
      Mutation.canonical v ∧ StoredPolicy.Snapshot e s v p x y ∧
      read h v p.src p.dst = some r := by
  obtain ⟨u,added⟩ := (Mutation.insert_iff _ _ (encode r)).mpr miss
  have done : Mutation.commit t [.insert (preauthKey h p.src p.dst) (encode r)] = some u := by
    simp [Mutation.commit,added]
  obtain ⟨_,hit,other⟩ := Mutation.edit_correct ok.1 added
  have same {k : Key} {z : RootCodec.Row} (seen : RootView.read t k = some z) :
      RootView.read u k = some z := by
    have eq := other k (distinct_from_account (absent miss).1 seen)
    rw [RootView.read,eq]
    exact seen
  exact ⟨u,done,Mutation.commit_canonical ok done,
    ⟨same snap.src,same snap.dst,snap.srcName,snap.dstName,snap.left,snap.right,
      snap.total,snap.cap⟩,read_iff.mpr ⟨valid,owner,target,hit⟩⟩

theorem local_outcomes (ok : Mutation.canonical t) (snap : StoredPolicy.Snapshot e s t p x y)
    (miss : lookup (preauthKey h p.src p.dst) 0 t = none)
    (valid : Valid r) (owner : r.owner = p.dst) (target : r.authorize = p.src)
    (need : NeedsApproval f p y)
    (budget : p.amount + max (StoredPolicy.reserve f x) p.fee ≤ x.balance) :
    (Routing.localResult (StoredPolicy.policy e f h t) s p
      (RootCodec.project x) (RootCodec.project y)).code = 139 ∧
    ∃ v, Mutation.canonical v ∧ StoredPolicy.Snapshot e s v p x y ∧
      read h v p.src p.dst = some r ∧
      (Routing.localResult (StoredPolicy.policy e f h v) s p
        (RootCodec.project x) (RootCodec.project y)).code = 0 := by
  obtain ⟨u,_,shape,after,hit⟩ := extend_snapshot ok snap miss valid owner target
  have deny : ¬StoredPolicy.deposit f h t p y := by
    rw [(approval_matters need).1,StoredPolicy.approved,miss]
    decide
  have allow : StoredPolicy.deposit f h u p y :=
    (deposit_iff (present hit)).mpr (Or.inr (Or.inr ⟨_,hit⟩))
  refine ⟨?_,u,shape,after,hit,?_⟩
  · rw [StoredPolicy.local_code snap,if_neg (Int.not_lt.mpr budget),if_neg deny]
  rw [StoredPolicy.local_code after,if_neg (Int.not_lt.mpr budget),if_pos allow]

#print axioms release_fields
#print axioms decode_iff
#print axioms consistent_iff
#print axioms agreement_iff
#print axioms required_step_iff
#print axioms check_binding
#print axioms replay_frame
#print axioms fixture_decode
#print axioms local_outcomes

end XRPL.DepositEntry
