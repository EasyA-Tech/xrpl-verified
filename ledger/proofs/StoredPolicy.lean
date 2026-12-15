import RootView
import RootEffects
import Finality

/-! A closed-ledger direct-payment policy read from a fixed stored snapshot.
    Only existing, ordinary, required-field AccountRoots are in this profile. -/
namespace XRPL.StoredPolicy
open Pipeline SHAMap
open RootCodec (Row project)
open PaymentPacket (Packet)

structure Fees where
  baseReserve : Nat
  ownerIncrement : Nat

def disabled (a : Row) : Bool := a.flags.testBit 20
def tagRequired (a : Row) : Bool := a.flags.testBit 17
def restricted (a : Row) : Bool := a.flags.testBit 24
def reserve (f : Fees) (a : Row) : Int := ↑(f.baseReserve + f.ownerIncrement * a.owners)

def preauthInput (src dst : Nat) : Blob :=
  [0,0x70] ++ Finality.be 20 dst ++ Finality.be 20 src

def preauthKey (h : Hash) (src dst : Nat) := h (preauthInput src dst)

theorem preauth_width (src dst : Nat) : (preauthInput src dst).length = 42 := by
  simp [preauthInput]

theorem preauth_injective {a b c d : Nat}
    (ha : a < 2^160) (hb : b < 2^160) (hc : c < 2^160) (hd : d < 2^160)
    (eq : preauthInput a b = preauthInput c d) : a = c ∧ b = d := by
  simp only [preauthInput,List.append_assoc,List.append_cancel_left_eq] at eq
  obtain ⟨dst,src⟩ := List.append_inj eq (by simp)
  exact ⟨Finality.be_unique ha hc src,Finality.be_unique hb hd dst⟩

theorem masks (x : Row) :
    disabled x = decide (x.flags &&& 0x00100000 ≠ 0) ∧
    tagRequired x = decide (x.flags &&& 0x00020000 ≠ 0) ∧
    restricted x = decide (x.flags &&& 0x01000000 ≠ 0) := by
  have flag (i : Nat) : x.flags.testBit i = decide (x.flags &&& 2^i ≠ 0) := by
    cases bit : x.flags.testBit i with
    | false =>
      have eq : x.flags &&& 2^i = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases same : i = j
        · subst j
          simp [Nat.testBit_and,bit]
        simp [Nat.testBit_and,Nat.testBit_two_pow,same,Ne.symm same]
      simp [eq]
    | true =>
      have ne : x.flags &&& 2^i ≠ 0 := by
        intro eq
        have e := congrArg (fun n : Nat => n.testBit i) eq
        simp [Nat.testBit_and,Nat.testBit_two_pow,bit] at e
      simp [ne]
  exact ⟨flag 20,flag 17,flag 24⟩

theorem reserve_formula (f : Fees) (x : Row) :
    reserve f x = (f.baseReserve : Int) * 1 + (f.ownerIncrement : Int) * (x.owners : Int) := by
  simp [reserve]

theorem reserve_mono {a b : Row} (f : Fees) (count : a.owners ≤ b.owners) :
    reserve f a ≤ reserve f b := by
  unfold reserve
  exact Int.ofNat_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)

theorem funded (f : Fees) (x : Row) (p : Packet) :
    p.amount + max (reserve f x) p.fee ≤ x.balance ↔
    p.amount + reserve f x ≤ x.balance ∧ p.amount + p.fee ≤ x.balance := by omega

theorem fits_arithmetic (f : Fees) (x : Row) (p : Packet) (valid : PaymentPacket.Valid p)
    (safe : p.amount + reserve f x < 2^63) :
    (f.ownerIncrement : Int) * x.owners < 2^63 ∧ reserve f x < 2^63 ∧
    p.amount + max (reserve f x) p.fee < 2^63 := by
  have am := valid.amount
  have fee := valid.fee
  simp [NativeWire.legal] at am fee
  rw [reserve_formula] at safe ⊢
  omega

def stable (a b : Row) : Prop :=
  disabled a = disabled b ∧ tagRequired a = tagRequired b ∧ restricted a = restricted b ∧
    ∀ f, reserve f a = reserve f b

theorem effects_stable (x : Row) (p : Packet) (id : Digest) (height : Nat) (fee : Int) :
    stable (RootEffects.sent x p id height) x ∧
    stable (RootEffects.received x p id height) x ∧
    stable (RootEffects.charged x p fee id height) x := by
  have credit (i : Nat) (hi : i < 32) (ne : i ≠ 16) :
      (RootEffects.clearPassword x.flags).testBit i = x.flags.testBit i := by
    rw [RootEffects.clear_bits _ _ hi,if_neg ne]
  exact ⟨⟨rfl,rfl,rfl,fun _ => rfl⟩,
    ⟨credit 20 (by decide) (by decide),credit 17 (by decide) (by decide),
      credit 24 (by decide) (by decide),fun _ => rfl⟩,
    ⟨rfl,rfl,rfl,fun _ => rfl⟩⟩

open scoped Classical
noncomputable section

/-- The approval test assumes a well-typed ledger at this exact key.
    No credential IDs can occur in this packet grammar. -/
def approved (h : Hash) (t : Tree) (src dst : Nat) : Bool :=
  (lookup (preauthKey h src dst) 0 t).isSome

/-- e supplies account keys, projection codec, signer derivation and verifier.
    The projected tree is separate from t, the source of the static facts. -/
def policy (e : Policy) (f : Fees) (h : Hash) (t : Tree) : Policy :=
  let row := fun n => RootView.read t (e.key n)
  {e with
    root := fun _ n => ⟨((row n).map disabled).getD true,none⟩
    reserve := fun _ n => ((row n).map (reserve f)).getD 0
    base := fun _ => f.baseReserve
    needsTag := fun _ n => ((row n).map tagRequired).getD true
    pseudo := fun _ n => (row n).isNone
    restricted := fun _ n => ((row n).map restricted).getD true
    approved := fun _ => approved h t}

def deposit (f : Fees) (h : Hash) (t : Tree) (p : Packet) (y : Row) : Prop :=
  (p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int)) ∨
  restricted y = false ∨ ∃ data, lookup (preauthKey h p.src p.dst) 0 t = some data

def admitted (e : Policy) (f : Fees) (h : Hash) (t : Tree) (p : Packet) (x y : Row) : Prop :=
  e.verify p.key p.sig (PaymentPacket.signingBytes p) = true ∧
  disabled x = false ∧ p.src = e.signer p.key ∧
  p.seq = x.sequence ∧ p.seq + 1 < 2^32 ∧
  tagRequired y = false ∧ deposit f h t p y ∧
  p.amount + reserve f x ≤ x.balance ∧ p.amount + p.fee ≤ x.balance

/-- Decoded payloads, at both addressed keys, are named and mirrored by
    the projected read path. The two-account coverage premise is explicit. -/
structure Snapshot (e : Policy) (s : State) (t : Tree) (p : Packet) (x y : Row) : Prop where
  src : RootView.read t (e.key p.src) = some x
  dst : RootView.read t (e.key p.dst) = some y
  srcName : x.address = p.src
  dstName : y.address = p.dst
  left : readAt e s (e.key p.src) = some (project x)
  right : readAt e s (e.key p.dst) = some (project y)
  total : x.balance + y.balance ≤ s.supply
  cap : s.supply ≤ Accounting.cap

variable {e : Policy} {f : Fees} {h : Hash} {t : Tree} {s : State} {p : Packet} {x y : Row}

theorem from_mirror {height : Nat} {rs : List Settlement.Receipt}
    (m : RootView.Mirror e h height rs s t) (mem : Settlement.Receipt.paid p ∈ rs)
    (a : RootView.read t (e.key p.src) = some x)
    (b : RootView.read t (e.key p.dst) = some y)
    (total : x.balance + y.balance ≤ s.supply) (cap : s.supply ≤ Accounting.cap) :
    Snapshot e s t p x y := by
  have src : RootView.watched rs p.src := ⟨_,mem,Or.inl rfl⟩
  have dst : RootView.watched rs p.dst := ⟨_,mem,Or.inr rfl⟩
  exact ⟨a,b,m.name _ src _ a,m.name _ dst _ b,
    by rw [m.agree _ src,a]; rfl,by rw [m.agree _ dst,b]; rfl,total,cap⟩

theorem apart (snap : Snapshot e s t p x y) (v : PaymentPacket.Valid p) :
    e.key p.src ≠ e.key p.dst := by
  intro alias
  have q := snap.src
  rw [alias,snap.dst] at q
  have same := Option.some.inj q
  exact v.distinct (snap.srcName.symm.trans ((congrArg Row.address same.symm).trans snap.dstName))

theorem master (src : RootView.read t (e.key p.src) = some x) :
    Authorization.single p.src ((policy e f h t).signer p.key) ((policy e f h t).root s.tree p.src) = true ↔
    disabled x = false ∧ p.src = e.signer p.key := by
  rw [Authorization.single_iff]
  simp [policy,src]

theorem access (dst : RootView.read t (e.key p.dst) = some y) :
    allowed (policy e f h t) s p (project y) = true ↔ deposit f h t p y := by
  rw [allowed_iff]
  simp [deposit,policy,dst,project,approved,Option.isSome_iff_exists]

theorem local_success (snap : Snapshot e s t p x y) :
    Routing.localResult (policy e f h t) s p (project x) (project y) = .success ↔
    (p.amount + reserve f x ≤ x.balance ∧ p.amount + p.fee ≤ x.balance) ∧
    deposit f h t p y := by
  rw [Routing.local_success,access snap.dst,← funded]
  simp [policy,snap.src,snap.dst,project]

theorem local_code (snap : Snapshot e s t p x y) :
    (Routing.localResult (policy e f h t) s p (project x) (project y)).code =
      if x.balance < p.amount + max (reserve f x) p.fee then 104
      else if deposit f h t p y then 0 else 139 := by
  have reserveEq : (policy e f h t).reserve s.tree p.src = reserve f x := by
    simp [policy,snap.src]
  have ordinary : (policy e f h t).pseudo s.tree p.dst = false := by simp [policy,snap.dst]
  have bal : (project x).balance = x.balance := rfl
  rw [Routing.localResult,reserveEq,ordinary,bal]
  split
  · rfl
  by_cases allow : deposit f h t p y
  · have yes : allowed (policy e f h t) s p (project y) = true := (access snap.dst).mpr allow
    simp [yes,allow,Routing.Local.code]
  have no : allowed (policy e f h t) s p (project y) = false :=
    Bool.eq_false_iff.mpr (fun yes => allow ((access snap.dst).mp yes))
  simp [no,allow,Routing.Local.code]

theorem gate_iff (v : PaymentPacket.Valid p) (snap : Snapshot e s t p x y) :
    gate (policy e f h t) s p (project x) (project y) ↔ admitted e f h t p x y := by
  have lo := (RootView.read_iff.mp snap.dst).1.balance.1
  rw [gate,master snap.src,access snap.dst,admitted,← funded]
  simp [policy,snap.src,snap.dst,project,apart snap v,lo,snap.total,snap.cap,and_assoc]

theorem step_iff (codec : CodecOK e) (ok : Mutation.canonical s.tree) (v : PaymentPacket.Valid p)
    (snap : Snapshot e s t p x y) :
    (∃ u, step (policy e f h t) s (PaymentPacket.encode p) = some (p,u)) ↔
      admitted e f h t p x y := by
  rw [← gate_iff v snap]
  constructor
  · rintro ⟨u,run⟩
    obtain ⟨a,b,ap⟩ := (Pipeline.step_iff ..).mp run
    have same : project x = a := Option.some.inj (snap.left.symm.trans ap.source)
    have same' : project y = b := Option.some.inj (snap.right.symm.trans ap.dest)
    rw [same,same']
    exact ap.checks
  intro pass
  exact Pipeline.can_apply ⟨codec.inverse,codec.canonical⟩ ok v snap.left snap.right pass

theorem deposit_without_approval (none :
    lookup (preauthKey h p.src p.dst) 0 t = Option.none) (protectedDst : restricted y = true) :
    deposit f h t p y ↔ p.amount ≤ (f.baseReserve : Int) ∧ y.balance ≤ (f.baseReserve : Int) := by
  simp [deposit,none,protectedDst]

theorem fee_covered (v : PaymentPacket.Valid p) (snap : Snapshot e s t p x y)
    (pass : admitted e f h t p x y) :
    p.fee < x.balance ∧ p.fee < Accounting.cap := by
  have amount := (show 0 < p.amount from v.amount.1)
  have budget := pass.2.2.2.2.2.2.2.2
  have lo := (RootView.read_iff.mp snap.dst).1.balance.1
  have total := snap.total
  have cap := snap.cap
  omega

/-- Common sufficient inputs to the three-way local decision. In particular
    preclaim has not already rejected this sender for insufficient fee funds. -/
structure Pre (e : Policy) (p : Packet) (x y : Row) : Prop where
  signature : e.verify p.key p.sig (PaymentPacket.signingBytes p) = true
  masterEnabled : disabled x = false
  derived : p.src = e.signer p.key
  seq : p.seq = x.sequence
  fits : p.seq + 1 < 2^32
  untagged : tagRequired y = false
  feeFunds : p.fee ≤ x.balance
  feeCap : p.fee < Accounting.cap

theorem pre_of_admit (v : PaymentPacket.Valid p) (snap : Snapshot e s t p x y)
    (pass : admitted e f h t p x y) : Pre e p x y := by
  obtain ⟨funds,cap⟩ := fee_covered v snap pass
  obtain ⟨sig,enabled,key,seq,fit,tag,_⟩ := pass
  exact ⟨sig,enabled,key,seq,fit,tag,Int.le_of_lt funds,cap⟩

theorem routing_inputs (f : Fees) (h : Hash) (v : PaymentPacket.Valid p)
    (snap : Snapshot e s t p x y) (pre : Pre e p x y) :
    Routing.Inputs (policy e f h t) s (PaymentPacket.encode p) p (project x) (project y) := by
  have src := (RootView.read_iff.mp snap.src).1.balance.1
  have dst := (RootView.read_iff.mp snap.dst).1.balance.1
  have total := snap.total
  have funds := pre.feeFunds
  have nonneg := (show 0 ≤ p.fee from v.fee.1)
  refine ⟨⟨v,rfl,snap.left,?_⟩,apart (e := e) snap v,snap.right,?_,dst,total⟩
  · refine ⟨pre.signature,(master snap.src).mpr ⟨pre.masterEnabled,pre.derived⟩,
      pre.seq,pre.fits,src,?_,?_,snap.cap,?_⟩
    · change p.fee = 0 ∨ 0 < x.balance
      omega
    · change x.balance ≤ s.supply
      omega
    rw [FeeOnly.charge_min,Int.min_eq_left (show p.fee ≤ (project x).balance from funds)]
    exact pre.feeCap
  simp [policy,snap.dst,pre.untagged]

theorem admission_split (v : PaymentPacket.Valid p) (snap : Snapshot e s t p x y) :
    admitted e f h t p x y ↔ Pre e p x y ∧
      Routing.localResult (policy e f h t) s p (project x) (project y) = .success := by
  rw [local_success snap]
  constructor
  · intro pass
    have pre := pre_of_admit v snap pass
    obtain ⟨_,_,_,_,_,_,access,funds⟩ := pass
    exact ⟨pre,funds,access⟩
  rintro ⟨pre,budget,access⟩
  exact ⟨pre.signature,pre.masterEnabled,pre.derived,pre.seq,pre.fits,pre.untagged,
    access,budget⟩

end

/-- The abstract projection alone cannot recover these static facts. -/
def exampleRow (flags owners : Nat) : Row :=
  ⟨1,flags,1,owners,4000000,99,zeroDigest⟩

theorem lost_information :
    let a := exampleRow 0 0
    let b := exampleRow 0x1120000 1
    RootCodec.Valid a ∧ RootCodec.Valid b ∧ project a = project b ∧
    disabled a ≠ disabled b ∧ tagRequired a ≠ tagRequired b ∧ restricted a ≠ restricted b ∧
    reserve ⟨1000000,200000⟩ a ≠ reserve ⟨1000000,200000⟩ b := by
  dsimp only
  refine ⟨?_,?_,rfl,by decide,by decide,by decide,by decide⟩ <;> constructor <;> decide

#print axioms masks
#print axioms effects_stable
#print axioms from_mirror
#print axioms local_code
#print axioms step_iff
#print axioms routing_inputs
#print axioms admission_split
#print axioms lost_information

end XRPL.StoredPolicy
