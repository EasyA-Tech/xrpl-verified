import SignedFields

/-! Native XRP statements signed by bridge witnesses. Only a populated
    STAccount appears in ordinary AccountID fields. Encoded bridge doors
    retain the additional empty-value distinction. -/
namespace XRPL.BridgeMessage
open NativeWire (putBE getBE getBE_roundtrip amount fitsXRP readAmount account
  readAccount fitsAccount)
open Shapes (Piece pack project)
open SignedFields (emit select eligible Strict)

inductive Kind where
  | claim (dst : Option Nat)
  | create (reward : Int) (dst : Nat)
  deriving DecidableEq, Repr

structure Tail where
  source : Nat
  rewardAccount : Nat
  locking : Bool
  lockDoor : Option Nat
  issueDoor : Option Nat
  deriving DecidableEq, Repr

structure Message where
  nonce : Nat
  value : Int
  kind : Kind
  shared : Tail
  deriving DecidableEq, Repr

def Fits (t : Tail) : Prop :=
  t.source < 2^160 ∧ t.rewardAccount < 2^160 ∧
    fitsAccount t.lockDoor ∧ fitsAccount t.issueDoor

def InRange : Kind → Prop
  | .claim dst => fitsAccount dst
  | .create r dst => fitsXRP r ∧ dst < 2^160

def Valid (m : Message) : Prop :=
  m.nonce < 2^64 ∧ fitsXRP m.value ∧ InRange m.kind ∧ Fits m.shared

def tag : Kind → Nat
  | .claim _ => 20
  | .create _ _ => 21

def extra : Kind → List Piece
  | .claim none => []
  | .claim (some dst) => [⟨8,3,account (some dst)⟩]
  | .create r dst => [⟨6,29,amount r⟩,⟨8,3,account (some dst)⟩]

def bridge (t : Tail) :=
  account t.lockDoor ++ putBE 20 0 ++ account t.issueDoor ++ putBE 20 0

def last (t : Tail) : List Piece :=
  [⟨8,18,account (some t.source)⟩,⟨8,21,account (some t.rewardAccount)⟩,
   ⟨16,19,[t.locking.toNat]⟩,⟨25,1,bridge t⟩]

def parts (m : Message) : List Piece :=
  [⟨3,tag m.kind,putBE 8 m.nonce⟩,⟨6,1,amount m.value⟩] ++ extra m.kind ++ last m.shared

def wire (m : Message) := pack (parts m)

def fields (m : Message) (d : Piece → Bool) (v : Piece → Nat) :=
  (parts m).map (project d v)

theorem ordered (m : Message) (d : Piece → Bool) (v : Piece → Nat) :
    Strict (fields m d v) := by
  suffices ((fields m d v).map Template.Field.code).Pairwise (fun a b => a < b) from
    List.pairwise_map.mp this
  obtain ⟨n,x,(_|⟨r,k⟩),t⟩ := m
  · rename_i dest
    cases dest <;> simp only [fields,parts,extra,last,List.append_nil,List.cons_append,
      List.nil_append,List.map_cons,List.map_nil,project,tag] <;> decide
  simp only [fields,parts,extra,last,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,project,tag]
  decide

theorem serialized (m : Message) (d : Piece → Bool) (v : Piece → Nat) :
    emit (parts m) (select true (fields m d v)) = wire m := by
  rw [SignedFields.preserve_order (ordered m d v)]
  obtain ⟨n,x,kind,t⟩ := m
  rcases kind with ⟨(_|⟨dst⟩)⟩|⟨r,k⟩
  all_goals simp [parts,extra,tag,last,wire,fields,pack,emit,eligible,project,
    SignedFields.payload,SignedFields.shouldInclude] <;> rfl

def suffix (t : Tail) :=
  [128,18] ++ account (some t.source) ++ [128,21] ++ account (some t.rewardAccount) ++
  [0,16,19,t.locking.toNat,1,25] ++ bridge t

def body (k : Kind) := pack (extra k)

theorem layout (m : Message) : wire m =
    [48,tag m.kind] ++ putBE 8 m.nonce ++ [97] ++ amount m.value ++ body m.kind ++ suffix m.shared := by
  obtain ⟨n,x,k,t⟩ := m
  cases k with
  | claim dst =>
    cases dst <;> simp [wire,pack,parts,extra,last,tag,suffix,body,List.append_assoc] <;> rfl
  | create =>
    simp [wire,pack,parts,extra,last,tag,suffix,body,List.append_assoc]; rfl

variable {x y : Nat} {a b : Int} {l r : List Nat} {c d : Option Nat}

theorem be_prefix (hx : x < 2^64) (hy : y < 2^64)
    (eq : putBE 8 x ++ l = putBE 8 y ++ r) : x = y ∧ l = r := by
  have h := congrArg (getBE 8) eq
  rw [getBE_roundtrip _ _ hx,getBE_roundtrip _ _ hy] at h
  exact Prod.mk.inj (Option.some.inj h)

theorem amount_prefix (ha : fitsXRP a) (hb : fitsXRP b)
    (eq : amount a ++ l = amount b ++ r) : a = b ∧ l = r := by
  have h := congrArg readAmount eq
  rw [(NativeWire.readAmount_iff ..).mpr ⟨ha,rfl⟩,
      (NativeWire.readAmount_iff ..).mpr ⟨hb,rfl⟩] at h
  exact Prod.mk.inj (Option.some.inj h)

theorem account_prefix (hc : fitsAccount c) (hd : fitsAccount d)
    (eq : account c ++ l = account d ++ r) : c = d ∧ l = r := by
  have h := congrArg readAccount eq
  rw [(NativeWire.readAccount_iff ..).mpr ⟨hc,rfl⟩,
      (NativeWire.readAccount_iff ..).mpr ⟨hd,rfl⟩] at h
  exact Prod.mk.inj (Option.some.inj h)

theorem person_prefix (hx : x < 2^160) (hy : y < 2^160)
    (eq : account (some x) ++ l = account (some y) ++ r) : x = y ∧ l = r := by
  obtain ⟨e,t⟩ := account_prefix (c := some x) (d := some y) hx hy eq
  exact ⟨Option.some.inj e,t⟩

variable {t u : Tail} {j k : Kind} {m n : Message}

theorem bridge_prefix (h : Fits t) (g : Fits u)
    (eq : bridge t ++ l = bridge u ++ r) :
    t.lockDoor = u.lockDoor ∧ t.issueDoor = u.issueDoor ∧ l = r := by
  simp only [bridge,List.append_assoc] at eq
  obtain ⟨one,eq⟩ := account_prefix h.2.2.1 g.2.2.1 eq
  obtain ⟨two,eq⟩ := account_prefix h.2.2.2 g.2.2.2 (List.append_cancel_left eq)
  exact ⟨one,two,List.append_cancel_left eq⟩

theorem suffix_prefix (h : Fits t) (g : Fits u)
    (eq : suffix t ++ l = suffix u ++ r) : t = u ∧ l = r := by
  simp only [suffix,List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,
    true_and] at eq
  obtain ⟨src,eq⟩ := person_prefix h.1 g.1 eq
  simp only [List.cons.injEq,true_and] at eq
  obtain ⟨award,eq⟩ := person_prefix h.2.1 g.2.1 eq
  simp only [List.cons.injEq,true_and] at eq
  have dir : t.locking = u.locking := by
    have same := eq.1
    cases a : t.locking <;> cases b : u.locking <;> simp_all
  obtain ⟨lock,issue,rest⟩ := bridge_prefix h g eq.2
  exact ⟨by cases t; cases u; simp_all,rest⟩

theorem body_prefix (h : InRange j) (g : InRange k) (same : tag j = tag k)
    (eq : body j ++ (suffix t ++ l) = body k ++ (suffix u ++ r)) :
    j = k ∧ suffix t ++ l = suffix u ++ r := by
  cases j with
  | claim a =>
    cases k with
    | create => simp [tag] at same
    | claim b =>
      cases a <;> cases b
      · exact ⟨rfl,eq⟩
      · cases eq
      · cases eq
      simp only [body,extra,pack,List.map_cons,List.map_nil,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.append_assoc] at eq
      obtain ⟨e,tail⟩ := person_prefix h g (List.append_cancel_left eq)
      exact ⟨by rw [e],tail⟩
  | create a dst =>
    cases k with
    | claim => simp [tag] at same
    | create b who =>
      simp only [body,extra,pack,List.map_cons,List.map_nil,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.append_assoc] at eq
      obtain ⟨first,eq⟩ := amount_prefix h.1 g.1 (List.append_cancel_left eq)
      obtain ⟨second,tail⟩ := person_prefix h.2 g.2 (List.append_cancel_left eq)
      exact ⟨by rw [first,second],tail⟩

theorem prefix_free (h : Valid m) (g : Valid n) (eq : wire m ++ l = wire n ++ r) :
    m = n ∧ l = r := by
  simp only [layout,List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,
    true_and] at eq
  obtain ⟨num,after⟩ := be_prefix h.1 g.1 eq.2
  obtain ⟨amt,after⟩ := amount_prefix h.2.1 g.2.1 (List.cons.inj after).2
  obtain ⟨kind,after⟩ := body_prefix h.2.2.1 g.2.2.1 eq.1 after
  obtain ⟨shared,rest⟩ := suffix_prefix h.2.2.2 g.2.2.2 after
  exact ⟨by cases m; cases n; simp_all,rest⟩

theorem binding (h : Valid m) (g : Valid n) : wire m = wire n ↔ m = n := by
  refine ⟨?_,congrArg wire⟩
  intro eq
  exact (prefix_free h g (l := []) (r := []) (by rw [eq])).1

theorem lengths (h : m.shared.lockDoor.isSome = true)
    (g : m.shared.issueDoor.isSome = true) :
    (wire m).length = match m.kind with
    | .claim none => 153
    | .claim (some _) => 175
    | .create _ _ => 185 := by
  obtain ⟨left,lock⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨right,issue⟩ := Option.isSome_iff_exists.mp g
  rw [layout]
  rcases eq : m.kind with ⟨(_|⟨dst⟩)⟩|⟨fee,addr⟩ <;>
    simp [body,pack,extra,tag,suffix,bridge,lock,issue,amount,account,Codec.vl,Codec.field]

def Bytes (bs : List Nat) := ∀ b ∈ bs, b < 256

theorem cat {a b : List Nat} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) :=
  fun _ hi => (List.mem_append.mp hi).elim (ha _) (hb _)

theorem account_bytes (a : Option Nat) : Bytes (account a) := by
  cases a with
  | none => simp [Bytes,account,Codec.vl]
  | some n => exact cat (by simp [Bytes,Codec.vl]) (NativeWire.putBE_bytes _ _)

theorem suffix_bytes (t : Tail) : Bytes (suffix t) := by
  have h : Bytes [0,16,19,t.locking.toNat,1,25] := by cases t.locking <;> simp [Bytes]
  have b : Bytes (bridge t) := cat (cat (cat (account_bytes _) (NativeWire.putBE_bytes _ _))
    (account_bytes _)) (NativeWire.putBE_bytes _ _)
  exact cat (cat (cat (cat (cat (by simp [Bytes]) (account_bytes _))
    (by simp [Bytes])) (account_bytes _)) h) b

theorem cons_bytes (n : Nat) (h : n < 256) (rest : Bytes l) : Bytes (n :: l) :=
  fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq.symm ▸ h) (rest b)

theorem body_bytes (k : Kind) : Bytes (body k) := by
  rcases k with ⟨(_|⟨dst⟩)⟩|⟨fee,addr⟩
  all_goals simp only [body,extra,pack,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil]
  · simp [Bytes]
  · exact cat (Codec.field_bytes _ _ (by unfold Codec.valid; decide)) (account_bytes _)
  exact cat (cat (Codec.field_bytes _ _ (by unfold Codec.valid; decide)) (NativeWire.putBE_bytes _ _))
    (cat (Codec.field_bytes _ _ (by unfold Codec.valid; decide)) (account_bytes _))

theorem wire_bytes (m : Message) : Bytes (wire m) := by
  have h : Bytes [48,tag m.kind] := by cases m.kind <;> simp [Bytes,tag]
  rw [layout]
  exact cat (cat (cat (cat (cat h (NativeWire.putBE_bytes _ _))
    (by simp [Bytes])) (NativeWire.putBE_bytes _ _)) (body_bytes _)) (suffix_bytes _)

end XRPL.BridgeMessage
