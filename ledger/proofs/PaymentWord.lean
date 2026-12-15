import LedgerPayment
import PaymentTerms

/-! Interpret the adapter input words from payment data. The source ABI
    and formula generation remain external to the Lean kernel. -/
namespace XRPL.PaymentWord
open PaymentTerms SHAMap AmendmentTable
open PaymentPacket (Packet)
open RootCodec (Row)
open StoredPolicy (Fees tagRequired disabled restricted)
open SHAHalf (hash)

def pack (fn : Nat → Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fn)).cast (by simp)

@[simp] theorem readPack (fn : Nat → Bool) (i : Nat) :
    (pack fn).getLsbD i = (decide (i < 64) && fn i) := by
  by_cases hi : i < 64
  · simp [-BitVec.getLsbD_eq_getElem,pack,List.getD,hi,List.getElem?_eq_getElem]
  simp [-BitVec.getLsbD_eq_getElem,pack,List.getD,hi,List.getElem?_eq_none,Nat.le_of_not_lt hi]

def bits (r : Activation.Rules) (p : Packet) (f : Fees) (dest : Option Row) : Nat → Bool
  | 0 => Activation.enabled r featureCredentials.id
  | 1 => Activation.enabled r featurePermissionedDEX.id
  | 2 => Activation.enabled r featureSponsor.id
  | 3 => Activation.enabled r featureMPTokensV1.id
  | 4 => Activation.enabled r featureMPTokensV2.id
  | 5 => Activation.enabled r fixCleanup3_2_0.id
  | 6 => Activation.enabled r fixCleanup3_5_0.id
  | 7 => Activation.enabled r fixCleanup3_4_0.id
  | 8 => Activation.enabled r featureBatchV1_1.id
  | 9 | 10 | 17 => true
  | 20 | 21 => decide (p.amount ≤ 0)
  | 24 => decide (p.amount < (f.baseReserve : Int))
  | 25 | 26 => decide (-100000000000000000 ≤ p.amount ∧ p.amount ≤ 100000000000000000)
  | 34 => p.dst == 0
  | 35 => p.dst == p.src
  | 38 => dest.isSome
  | 40 => (dest.map tagRequired).getD false
  | _ => false

def observe (r : Activation.Rules) (p : Packet) (f : Fees) (dest : Option Row) :=
  pack (bits r p f dest)

variable {p : Packet} {x y : Row} {r : Activation.Rules} {t : Tree} {f : Fees}
  {d : Option Row} {c : StoredPayment.Crypto}

theorem extras (r : Activation.Rules) (p : Packet) (f : Fees) (d : Option Row) :
    features (observe r p f d) = 1 ∧ flag_mask (observe r p f d) = 0x3ff0ffff := by
  simp [-BitVec.getLsbD_eq_getElem,features,flag_mask,observe,bits]

theorem flight_result (v : PaymentPacket.Valid p) (r : Activation.Rules)
    (f : Fees) (d : Option Row) : flight (observe r p f d) 0 0 = 0 := by
  have amt : 0 < p.amount ∧ p.amount ≤ 100000000000000000 := v.amount
  have lo : -100000000000000000 ≤ p.amount := by omega
  have dst : p.dst ≠ 0 := Nat.ne_of_gt v.dst.1
  simp [-BitVec.getLsbD_eq_getElem,flight,observe,bits,amt.2,lo,dst,Ne.symm v.distinct,Int.not_le.mpr amt.1]

theorem claim_result (r : Activation.Rules) (p : Packet) (f : Fees) (d : Option Row) :
    claim (observe r p f d) 0 0 0 0 0 0 =
      match d with
      | none => if p.amount < (f.baseReserve : Int) then 125 else 0
      | some dest => if tagRequired dest then 143 else 0 := by
  cases d <;> simp [-BitVec.getLsbD_eq_getElem,claim,observe,bits]

def signing (c : StoredPayment.Crypto) (p : Packet) (x : Row) :=
  pack fun i => match i with
    | 5 => c.signer p.key == p.src
    | 20 => disabled x
    | _ => false

theorem single_success : single (signing c p x) = 0 ↔
    disabled x = false ∧ p.src = c.signer p.key := by
  rw [single_iff]
  simp [-BitVec.getLsbD_eq_getElem,signing,and_comm,show c.signer p.key = p.src ↔ p.src = c.signer p.key from eq_comm]

def access (t : Tree) (p : Packet) (y : Row) :=
  pack fun i => match i with
    | 1 => (TreeUpdate.get t (StoredPolicy.preauthKey hash p.src p.dst)).isSome
    | 5 => p.src == p.dst
    | 6 => true
    | 24 => restricted y
    | _ => false

theorem authorization (v : PaymentPacket.Valid p) :
    deposit (access t p y) 0 0 = 0 ↔
    restricted y = false ∨ ∃ data, lookup (StoredPolicy.preauthKey hash p.src p.dst) 0 t = some data := by
  simp [-BitVec.getLsbD_eq_getElem,deposit,access,TreeUpdate.get_eq,v.distinct]
  cases restricted y <;> cases lookup (StoredPolicy.preauthKey hash p.src p.dst) 0 t <;> simp

end XRPL.PaymentWord
