import RootBuilder
import RootExample

/-! Public, reproducible offline test material. The byte and layout proofs do
    not establish the Ed25519 signature checks or hash inequalities. -/
namespace XRPL.RootVector
open SHAMap Settlement RootCodec RootEffects DigestBridge
open SHAHalf (accountKey hash firstHalf)
open PaymentPacket (Packet)

def pub : List Nat := [237,134,108,155,231,110,1,240,10,40,73,29,144,195,35,98,180,153,102,210,147,20,68,107,17,116,252,236,6,132,191,241,123]
def sig1 : List Nat := [247,206,167,155,207,140,195,6,162,235,88,3,112,105,249,205,89,251,140,208,16,254,43,42,131,218,244,164,137,228,160,125,94,235,153,94,162,150,124,203,229,177,68,78,21,118,126,215,36,4,248,237,173,108,178,174,99,1,237,80,10,208,139,0]
def sig2 : List Nat := [131,166,233,170,38,105,25,203,125,92,151,79,35,92,51,124,211,184,35,50,119,7,40,135,178,207,149,229,76,81,148,228,37,86,133,228,44,240,89,177,255,115,132,152,104,109,128,250,113,62,56,77,134,222,81,167,18,125,49,226,42,132,147,7]
def src : Nat := 0x0886437A99177B57D912BB3DE5510C3B47E21921
def dst : Nat := 0x22EFB14FF23993D7D96139A3A3507F974C12D034

def first : Packet := ⟨1,1000000,12,pub,sig1,src,dst⟩
def second : Packet := ⟨2,50000,12,pub,sig2,src,dst⟩
def priorID (n : Nat) : Digest := firstHalf (Finality.be 32 n)
def sender : Row := ⟨src,0,1,0,4000000,99,priorID 101⟩
def receiver : Row := ⟨dst,65536,3,0,2000000,99,priorID 102⟩

def start : Tree := RootExample.stored accountKey first sender receiver
def base : Finality.Header :=
  ⟨99,6000000,zeroDigest,zeroDigest,firstHalf (stateRootBytes start),990,1000,10,0⟩
def clock : Seal.Timing := ⟨1010,10,true⟩
def code : Receipt → Nat
  | .paid _ => 0
  | .charged _ _ => 147

set_option maxRecDepth 8192 in
theorem packets : PaymentPacket.Valid first ∧ PaymentPacket.Valid second := by
  constructor <;> constructor
  all_goals first
    | (unfold NativeWire.goodID; decide)
    | (unfold NativeWire.legal; decide)
    | (constructor <;> decide)
    | decide

theorem rows : Valid sender ∧ Valid receiver := by
  constructor <;> constructor <;> decide

theorem imported (p : Packet) (v : PaymentPacket.Valid p) (f : Int) :
    RootMachine.importReceipt (PaymentPacket.encode p) none = some (.paid p) ∧
    RootMachine.importReceipt (PaymentPacket.encode p) (some f) = some (.charged p f) := by
  have dec := (PaymentPacket.decode_iff ..).mpr ⟨v,rfl⟩
  simp only [RootMachine.importReceipt,dec,Option.bind_eq_bind,Option.some_bind,and_self]

theorem parent : base = RootExample.parent hash start := by
  rw [base,restore_state]
  rfl

theorem profile (apart : accountKey src ≠ accountKey dst)
    (a : priorID 101 ≠ id (.paid first)) (b : priorID 102 ≠ id (.paid first)) :
    RootExample.Profile accountKey hash first sender receiver :=
  ⟨packets.1,rfl,rfl,rfl,apart,rows.1,rows.2,rfl,rfl,rfl,rfl,
    fun eq => (a eq).elim,fun eq => (b eq).elim⟩

theorem policy_key (key : Nat → Key) (p : Packet) : (RootExample.policy key p).key = key := rfl

theorem generated_code (k : Nat → Key) (h : Hash) (p : Packet) (x y : Row) :
    ∀ z ∈ [RootExample.mark k h p x y], code z.receipt = z.code := by
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  rfl

theorem successful_child (apart : accountKey src ≠ accountKey dst)
    (a : priorID 101 ≠ id (.paid first)) (b : priorID 102 ≠ id (.paid first)) :
    ∃ u block, RootExample.Success accountKey hash first sender receiver u block ∧
      RootBuilder.build base clock start [.paid first] code =
        some ([RootExample.mark accountKey hash first sender receiver],block) ∧
      block.header = RootExample.child accountKey hash first sender receiver ∧
      (Record.labels [RootExample.mark accountKey hash first sender receiver] (.paid first)).length = 291 := by
  have data := profile apart a b
  obtain ⟨u,block,ok⟩ := RootExample.success data
  refine ⟨u,block,ok,?_,RootExample.child_exact ok,?_⟩
  · rw [parent]
    have replay := RootBuilder.replay_codes ok.closed (policy_key accountKey first) code (generated_code _ _ _ _ _)
    exact replay
  · have len := RootExample.metadata_length data
    have x : sender.previousID ≠ zeroDigest := by intro eq; have bad := congrArg Fin.val (congrFun eq 31); exact (by decide : (101 : Nat) ≠ 0) bad
    have y : receiver.previousID ≠ zeroDigest := by intro eq; have bad := congrArg Fin.val (congrFun eq 31); exact (by decide : (102 : Nat) ≠ 0) bad
    have xa : sender.previousID ≠ TxMap.txID hash (.paid first) := a
    have yb : receiver.previousID ≠ TxMap.txID hash (.paid first) := b
    simpa [linkBytes,xa,yb,x,y] using len

end XRPL.RootVector
